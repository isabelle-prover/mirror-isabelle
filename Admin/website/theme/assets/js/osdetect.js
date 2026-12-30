/* OS detection via JavaScript heuristics */

function detect_os() {
  function p(n) { return navigator.platform.indexOf(n) !== -1; }
  function a(n) { return navigator.userAgent.indexOf(n) !== -1; }

  if (p("Linux") || a("Linux") || a("X11"))
    return "linux";
  else if (p("Win") || a("Win"))
    return "windows";
  else if (p("Mac") || a("Mac OS X") || a("MSIE 5.2"))
    return "darwin";
  else
    return null;
}

function update_os_select() {
  const os = detect_os();

  if (os) {
    const select = document.getElementById("os-select");
    const suggest = select.cloneNode(false);
    suggest.id = "os-suggest";

    for (const item of [...select.children]) {
      if (item.className === os) suggest.append(item);
    }

    select.before(suggest);
  }
}

update_os_select();
