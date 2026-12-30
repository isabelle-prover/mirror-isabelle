/*  Title:      Pure/Tools/hugo.scala
    Author:     Fabian Huch, TU Muenchen

Site generation via Hugo. See also: https://gohugo.io/.
*/

package isabelle


object Hugo {
  def isabelle_hugo: Path = {
    Path.explode(proper_string(Isabelle_System.getenv("ISABELLE_HUGO"))
      getOrElse error("No hugo component found"))
  }


  /* hugo content */

  case class Menu_Item(name: String, weight: Int, menu: String = "main") {
    def json: JSON.Object.T = JSON.Object(menu -> JSON.Object("name" -> name, "weight" -> weight))
  }

  case class Metadata(
    title: String = "",
    description: String = "",
    url: String = "",
    date: String = "",
    `type`: String = "",
    weight: Int = 0,
    keywords: List[String] = Nil,
    draft: Boolean = false,
    outputs: List[String] = Nil,
    menu: Option[Menu_Item] = None,
    params: JSON.Object.T = JSON.Object.empty
  ) {
    def json: JSON.Object.T = {
      JSON.Object("params" -> params) ++
      JSON.optional("title", proper_string(title)) ++
      JSON.optional("description", proper_string(description)) ++
      JSON.optional("url", proper_string(url)) ++
      JSON.optional("date", proper_string(date)) ++
      JSON.optional("type", proper_string(`type`)) ++
      JSON.optional("weight", if (weight > 0) Some(weight) else None) ++
      JSON.optional("keywords", proper_list(keywords)) ++
      JSON.optional("draft", proper_bool(draft)) ++
      JSON.optional("outputs", proper_list(outputs)) ++
      JSON.optional("menu", menu.map(_.json))
    }
  }

  case class Content(section: String, rel_path: Path, metadata: Metadata, src: String = "") {
    def file: Path = (if (section.nonEmpty) Path.basic(section) + rel_path else rel_path).ext("md")
    def print: String = JSON.Format(metadata.json) + "\n" + src
  }

  object Index {
    def apply(section: String, metadata: Metadata, src: String = ""): Content =
      Content(section, Path.basic("_index"), metadata, src)
  }


  /* hugo project */

  def project(src_dir: Path, theme: String = "default"): Project = new Project(src_dir, theme)

  class Project private[Hugo](val dir: Path, theme: String) {
    override def toString: String = "Hugo.Project(" + dir + ")"

    val theme_dir: Path = dir + Path.make(List("themes", theme))
    val data_dir: Path = dir + Path.basic("data")
    val assets_dir: Path = dir + Path.basic("assets")
    val static_dir: Path = dir + Path.basic("static")
    val content_dir: Path = dir + Path.basic("content")

    def init(site_dir: Path, symlinks: Boolean): Unit = {
      Isabelle_System.make_directory(assets_dir)
      Isabelle_System.make_directory(theme_dir.dir)

      val config_file = site_dir + Path.basic("hugo").ext("toml")
      val theme_dir1 = site_dir + Path.basic("theme")
      val content_dir1 = site_dir + Path.basic("content")

      if (symlinks) {
        if (config_file.is_file) Isabelle_System.symlink(config_file.absolute, dir)
        if (theme_dir1.is_dir) Isabelle_System.symlink(theme_dir1.absolute, theme_dir)
        if (content_dir1.is_dir) Isabelle_System.symlink(content_dir1.absolute, content_dir)
      }
      else {
        if (config_file.is_file) Isabelle_System.copy_file(config_file, dir)
        if (theme_dir1.is_dir) Isabelle_System.copy_dir(theme_dir1, theme_dir, direct = true)
        if (content_dir1.is_dir) Isabelle_System.copy_dir(content_dir1, content_dir, direct = true)
      }
    }

    private def write(file: Path, content: String): Unit = {
      Isabelle_System.make_directory(file.dir)
      File.write(file, content)
    }

    def write_data(rel_path: Path, content: String): Unit = write(data_dir + rel_path, content)
    def write_static(rel_path: Path, content: String): Unit = write(static_dir + rel_path, content)
    def write_content(content: Content): Unit = write(content_dir + content.file, content.print)

    def build(
      out_dir: Path,
      draft: Boolean = false,
      server: Boolean = false,
      progress: Progress = new Progress
    ): Unit = {
      val script =
        File.bash_path(isabelle_hugo + Path.basic("hugo")) +
          if_proper(server, " server") +
          if_proper(draft, " -D") +
          if_proper(!progress.verbose, " --logLevel error") +
          " -t " + Bash.string(theme) +
          " -s " + File.bash_platform_path(dir.absolute) +
          " -d " + File.bash_platform_path(out_dir.absolute)
      Isabelle_System.bash(script,
        progress_stdout = progress.echo(_, verbose = true),
        progress_stderr = progress.echo_error_message(_)).check
    }
  }
}
