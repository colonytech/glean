"""Build the editor from the exact FileWorker source supplied by Lean 4.35.0."""
from pathlib import Path
import sys

root, dst = map(Path, sys.argv[1:])
src = root / "src/lean/Lean"
body = (src / "Server/FileWorker.lean").read_text()
shell = (src / "Shell.lean").read_text()

def once(a, b):
    global body
    if body.count(a) != 1:
        raise SystemExit("incompatible worker source: " + a)
    body = body.replace(a, b)

once("module\n\nprelude", "import Lean\nimport history")
body = body.replace("public import ", "import ").replace("public section", "")
once("namespace Lean.Server.FileWorker", "namespace Lean.Server.FileWorker.GleanWorker")
once("end Lean.Server.FileWorker", "end Lean.Server.FileWorker.GleanWorker")
start = body.index("  register_builtin_option server.reportDelayMs")
end = body.index("  /--", start)
body = body[:start] + body[end:]
once("server.reportDelayMs.get ctx.cmdlineOpts", "ctx.cmdlineOpts.get `server.reportDelayMs (if (← ctx.gleanBank.get).2.isSome then 0 else 200)")
once("  processor                :", "  gleanBank : Glean.Editor.Ready\n  processor                :")
once("    let processor ← Language.mkIncrementalProcessor processor",
     """    let gleanBank ← IO.mkRef (({} : Glean.Editor.History), none)
    let traceHits := (← IO.getEnv "GLEAN_TRACE") == some "1"
    let processor ← Glean.Editor.processor gleanBank processor traceHits""")
once("      processor\n      clientHasWidgets", "      processor\n      gleanBank\n      clientHasWidgets")
once("      -- callback at the end of reporting",
     """      unless st.hasFatal do
        Glean.Editor.complete ctx.gleanBank doc.initSnap
      -- callback at the end of reporting""")
opts = shell[shell.index("def setConfigOption "):shell.index("/--\nProcess a command-line option")]
body += "\nnamespace Glean.Editor\nopen Lean\n" + opts + """
def run (args : List String) : IO UInt32 := do
  let mut opts := ({} : Options)
  for arg in args do
    if let some flag := arg.dropPrefix? "-D" then
      opts ← setConfigOption opts flag.copy
  unsafe enableInitializersExecution
  Lean.Server.FileWorker.GleanWorker.workerMain opts

end Glean.Editor
"""
dst.write_text(body)
