/*  Title:      Pure/Admin/build_website.scala
    Author:     Fabian Huch

Build the Isabelle website from source archive and (external) website content.
*/

package isabelle


object Build_Website {
  private def os_name(family: Platform_Family): String =
    family match {
      case Platform_Family.linux | Platform_Family.linux_arm => "linux"
      case Platform_Family.macos | Platform_Family.macos_arm => "darwin"
      case Platform_Family.windows => "windows"
  }

  def build_website(
    website_repo: Path,
    context: Build_Release.Release_Context,
    target_dir: Option[Path] = None,
    devel: Boolean = false,
    progress: Progress = new Progress
  ): Unit = {
    Isabelle_System.with_tmp_dir("website") { dir =>
      def read(rel_path: Path): String = {
        val archive_path = (Path.basic(context.release_name) + rel_path).implode
        val cmd = 
          "-xzf " + File.bash_path(context.isabelle_archive) + " -O " + Bash.string(archive_path)
        Isabelle_System.gnutar(cmd).check.out
      }

      val project = Hugo.project(dir + Path.basic("hugo"))
      project.init(Path.explode("$ISABELLE_HOME/Admin/website"), symlinks = devel)
      project.init(website_repo, symlinks = devel)


      /* website data */

      val bundles = Build_Release.default_platform_families.map(context.bundle_info)
      val changes =
        Library.trim_split_lines(read(Path.basic("ANNOUNCE"))).flatMap(Library.try_unprefix("*", _))

      val doc = Path.basic("doc")
      val manuals =
        Doc.main_contents(
          for (line <- Library.trim_split_lines(read(doc + Path.basic("Contents"))))
          yield (doc, line))

      val libraries =
        read(Path.explode("lib/html/library_index_content.template")).replacing(
          "a href=\"(?!https?:)".r -> "a href=\"/dist/library/")

      val json =
        JSON.Object(
          "name" -> context.release_name,
          "bundles" -> bundles.map(bundle =>
            JSON.Object(
              "name" -> bundle.name,
              "os_name" -> os_name(bundle.platform),
              "platform_description" -> bundle.platform_description)),
          "changes" -> changes,
          "manuals" -> manuals.sections.map(section =>
            JSON.Object(
              "title" -> section.title,
              "entries" -> section.entries.map(entry =>
                JSON.Object(
                  "entry" -> entry.print(GUI.Style_HTML),
                  "path" -> entry.path.implode)))),
          "libraries" -> libraries)

      project.write_data(Path.basic("release").json, JSON.Format(json))


      /* fonts and logo */

      HTML.init_fonts(project.static_dir)
      project.write_static(Path.explode("css/fonts.css"), HTML.fonts_css("../fonts/" + _))

      val icon = Path.explode("$ISABELLE_HOME/lib/logo/isabelle_transparent.ico")
      val logo = Path.explode("$ISABELLE_HOME/lib/logo/isabelle_transparent.svg")
      Isabelle_System.copy_file(icon, project.static_dir + Path.basic("favicon.ico"))
      Isabelle_System.copy_file(logo, project.static_dir + Path.basic("isabelle.svg"))


      /* build */

      val out_dir = target_dir.getOrElse(dir + Path.basic("out"))
      project.build(out_dir, server = devel, progress = progress)
    }
  }


  /* Isabelle tool wrapper */

  val isabelle_tool =
    Isabelle_Tool("build_website", "build Isabelle website from source archive and website repo",
      Scala_Project.here,
      { args =>
          var release_name = ""
          var target_dir: Option[Path] = None
          var devel = false
          var verbose = false

          val getopts = Getopts("""
Usage: isabelle build_website [OPTIONS] ARCHIVE DIR

  Options are:
    -R RELEASE  explicit release name
    -D DIR      output website in target directory
    -d          devel mode
    -v          verbose

  Build Isabelle website from source archive (file or URL) and website 
  repository from given directory.
""",
        "R:" -> (arg => release_name = arg),
        "D:" -> (arg => target_dir = Some(Path.explode(arg))),
        "d" -> (_ => devel = true),
        "v" -> (_ => verbose = true))

          val more_args = getopts(args)
          val (source_archive, website_repo) =
            more_args match {
              case archive :: dir :: Nil => (archive, Path.explode(dir))
              case _ => getopts.usage()
            }

          val progress = new Console_Progress(verbose = verbose || devel)

          val archive =
            Build_Release.Release_Archive.get(source_archive, rename = release_name,
              progress = progress)

          Isabelle_System.with_tmp_dir("release") { dir =>
            val context = Build_Release.Release_Context(dir, release_name = archive.identifier)
            Isabelle_System.make_directory(context.dist_dir)
            Build_Release.use_release_archive(context, archive)
            build_website(website_repo, context, target_dir = target_dir, devel = devel,
              progress = progress)
          }
      })
}
