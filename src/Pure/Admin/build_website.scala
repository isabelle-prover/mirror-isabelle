/*  Title:      Pure/Admin/build_website.scala
    Author:     Fabian Huch

Build the Isabelle website from source archive and (external) website content.
*/

package isabelle

import java.nio.file.Files


object Build_Website {
  private def os_name(family: Platform_Family): String =
    family match {
      case Platform_Family.linux | Platform_Family.linux_arm => "linux"
      case Platform_Family.macos | Platform_Family.macos_arm => "darwin"
      case Platform_Family.windows => "windows"
  }

  private def make_index(dist_dir: Path): String = {
    val archives = 
      for (name <- File.read_dir(dist_dir) if name.endsWith(".tar.gz") || name.endsWith(".exe"))
      yield Path.basic(name)
    val components =
      for (file <- File.find_files(dist_dir + Path.basic("contrib"), pred = _.is_file))
      yield File.the_relative_path(dist_dir, file)

    val entries =
      for (file <- archives.sortBy(_.implode) ::: components.sortBy(_.implode))
      yield {
        val digest = XML.Text(SHA256.digest(dist_dir + file).rep + " ")
        val link = HTML.link(file, HTML.text(file.implode))
        val file_size = File.space(dist_dir + file)
        val size = XML.Text(" (" + file_size.print + " / " + file_size.bytes + " bytes)")

        List(HTML.bold(HTML.text("SHA256:")), XML.Text(" "), HTML.code(List(digest, link, size)))
      }

    val title = "Isabelle distribution archives"
    HTML.output_document(
      List(HTML.title(title)), List(HTML.chapter(title), HTML.itemize(entries)), css = "")
  }


  /* website */

  case class Rel_Link(dir: Path, name: String, target: Path) {
    def path: Path = dir + Path.basic(name)
    def make(): Unit = {
      if (Files.isSymbolicLink(path.java_path)) Files.delete(path.java_path)
      Isabelle_System.symlink(File.the_relative_path(dir, target), path)
    }
  }

  case class Website(parent: Path, dist_name: String) {
    val dir: Path = parent + Path.basic("website-" + dist_name)
    def dist_dir: Path = dir + Path.explode("dist-" + dist_name)
    def doc_dir: Path = dist_dir + Path.basic(dist_name) + Path.basic("doc")
    def browser_info_dir: Path = dist_dir + Path.basic(dist_name) + Path.basic("browser_info")

    def link: Rel_Link = Rel_Link(dir.dir, "website", dir)

    def dist_link: Rel_Link = Rel_Link(dir, "dist", dist_dir)
    def doc_link: Rel_Link = Rel_Link(dist_dir, "doc", doc_dir)
    def library_link: Rel_Link = Rel_Link(dist_dir, "library", browser_info_dir)

    def index_file: Path = dist_dir + Path.basic("index").html
  }


  /* build website */

  def build_website(
    options: Options,
    website_repo: Path,
    context: Build_Release.Release_Context,
    target_dir: Option[Path] = None,
    publish_dist: Boolean = false,
    maintenance_update: Boolean = false,
    devel: Boolean = false,
    progress: Progress = new Progress
  ): Unit = {
    if (devel && (publish_dist || maintenance_update)) error("Attempting to publish devel build")

    Isabelle_System.with_tmp_dir("website") { dir =>
      def read(rel_path: Path): String = {
        val archive_path = (context.isabelle + rel_path).implode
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
      Isabelle_System.copy_file(icon, project.assets_dir + Path.basic("favicon.ico"))
      Isabelle_System.copy_file(logo, project.assets_dir + Path.basic("isabelle.svg"))


      /* build */

      val website = Website(target_dir.getOrElse(dir).absolute, context.dist_name)
      if (website.dir.is_dir) error("Website directory already exists: " + website.dir)

      project.build(
        Isabelle_System.make_directory(website.dir), server = devel, progress = progress)
      if (!devel) (website.dir + Path.index_html).check_file

      if (target_dir.nonEmpty || (publish_dist && !maintenance_update)) {
        website.link.make()

        Isabelle_System.make_directory(website.doc_dir)
        List(website.dist_link, website.doc_link).foreach(_.make())

        if (!website.browser_info_dir.is_dir && context.isabelle_library_archive.is_file) {
          Isabelle_System.gnutar("-xzf " + File.bash_path(context.isabelle_library_archive),
            dir = website.dist_dir).check
          website.library_link.make()
        }

        File.write(website.index_file, make_index(context.dist_dir))
      }


      /* publish */

      def publish(ssh: SSH.System): Unit = {
        val websites_dir = Path.explode(options.string("isabelle_website_dir")).dir
        if (!ssh.is_dir(websites_dir)) error("Bad website directory: " + websites_dir)

        val public_website = Website(websites_dir, context.dist_name)
        if (maintenance_update && !ssh.is_dir(public_website.dir)) {
          error("Missing website to update")
        }

        val rsync_context = Rsync.Context(ssh = ssh, progress = progress)

        def sync(
          src: Path,
          target: Path,
          clean: Boolean = false,
          direct: Boolean = true,
          filter: List[String] = Nil
        ): Unit = {
          val source = Url.dir_path(File.standard_path(src), direct = direct)
          val args = if (clean) List("--delete") else Nil
          rsync_context.exec(chmod = "g+rw,Dg+s", chown = ":isabelle", filter = filter,
            args = args ::: List("--", source, rsync_context.target(target))).check
        }

        if (!maintenance_update) {
          bundles.foreach(bundle => (context.dist_dir + bundle.path).check_file)
          sync(website.dir, public_website.dir)
          sync(context.dist_dir, public_website.dist_dir)
          sync(website.link.path, public_website.parent, direct = false)
        }
        else {
          val exclude = List(website.dist_link.name, website.dist_dir.file_name + "/")
          sync(website.dir, public_website.dir, clean = true, filter = exclude.map("exclude /" + _))
        }
      }

      if (publish_dist || maintenance_update) {
        val server = options.string("isabelle_website_server")
        if (server.isEmpty) publish(SSH.Local)
        else using(SSH.open_session(options, server))(publish)
      }

      if (target_dir.nonEmpty) {
        Isabelle_System.copy_dir(context.dist_dir, website.dist_dir, direct = true)
      }
    }
  }


  /* Isabelle tool wrapper */

  private val relevant_options = List("isabelle_website_server", "isabelle_website_dir")

  val isabelle_tool =
    Isabelle_Tool("build_website", "build Isabelle website with content from website repository",
      Scala_Project.here,
      { args =>
          var target_dir: Option[Path] = None
          var release_directory = ""
          var source_archive = ""
          var publish_dist = false
          var devel = false
          var maintenance_update = false
          var options = Options.init()
          var verbose = false

          def show_options: String =
            cat_lines(relevant_options.flatMap(options.get).map(_.print))

          val getopts = Getopts("""
Usage: isabelle build_website [OPTIONS] DIR

  Options are:
    -D DIR      output website in target directory
    -P          publish website with distribution
    -R DIR      use release directory
    -S ARCHIVE  use source archive (file or URL)
    -d          devel mode
    -m          maintenance update (do not update distribution)
    -o OPTION   override Isabelle system OPTION (via NAME=VAL or NAME)
    -v          verbose

  Build and publish Isabelle website with content from repository in given
  directory, using either source archive (file or URL) or release directory.
  Publish depends on system options:

""" + Library.indent_lines(2, show_options) + "\n",
        "D:" -> (arg => target_dir = Some(Path.explode(arg))),
        "P" -> (_ => publish_dist = true),
        "R:" -> (arg => release_directory = arg),
        "S:" -> (arg => source_archive = arg),
        "d" -> (_ => devel = true),
        "m" -> (_ => maintenance_update = true),
        "o:" -> (arg => options = options + arg),
        "v" -> (_ => verbose = true))

          val more_args = getopts(args)
          val website_repo =
            more_args match {
              case dir :: Nil => Path.explode(dir)
              case _ => getopts.usage()
            }

          val progress = new Console_Progress(verbose = verbose || devel)

          def do_build(context: Build_Release.Release_Context): Unit =
            build_website(options, website_repo, context, target_dir = target_dir,
              publish_dist = publish_dist, devel = devel, maintenance_update = maintenance_update,
              progress = progress)

          if (release_directory.nonEmpty && source_archive.isEmpty) {
            val archive = Path.explode(release_directory)
            val release_name =
              Library.try_unprefix("dist-", archive.file_name) getOrElse
                error("Bad release directory: " + release_directory)
            val context = Build_Release.Release_Context(archive.dir, release_name = release_name)

            do_build(context)
          }
          else if (release_directory.isEmpty && source_archive.nonEmpty && !publish_dist) {
            val archive = Build_Release.Release_Archive.get(source_archive, progress = progress)
            Isabelle_System.with_tmp_dir("release") { dir =>
              val context = Build_Release.Release_Context(dir, release_name = archive.identifier)
              Isabelle_System.make_directory(context.dist_dir)
              Build_Release.use_release_archive(context, archive)
              Build_Release.build_release(options, context, platform_families = Nil)

              do_build(context)
            }
          }
          else getopts.usage()
      })
}
