import Lean.Elab.ParseImportsFast
import Lean.Elab.Import

/-!
What Lean's two header parsers make of files, for comparison with `etc/lean_header.py` (run by
`etc/lean-header-compare.py`, by hand: after a Lean bump, or a change to that file).

Standard input: texts separated by NUL (`--texts`), or file paths, one a line. Output: a line per text,
Lake's reading (`parseImports'`), a tab, the compiler's (`Parser.parseHeader`).
-/

open Lean

def showHeader (isModule : Bool) (imports : Array Import) : String :=
  let imports := imports.filter (·.module != `Init)
  (if isModule then "module" else "plain") ++ String.join (imports.toList.map fun i =>
    " " ++ (if i.isExported && isModule then "public:" else "") ++ (if i.isMeta then "meta:" else "")
      ++ (if i.importAll then "all:" else "") ++ ".".intercalate (i.module.components.map fun
        | .str _ s => (s.replace "\n" "\x01").replace "\t" "\x02"
        | n => toString n))

def lake (t : String) : IO String := do
  try
    let h ← parseImports' t "x"
    return showHeader h.isModule h.imports
  catch _ => return "error"

def compiler (t : String) : IO String := do
  let (h, _, msgs) ← Parser.parseHeader (Parser.mkInputContext t "x")
  if msgs.hasErrors then return "error"
  return showHeader (Elab.HeaderSyntax.isModule h) (Elab.headerToImports h)

def main (args : List String) : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let out ← IO.getStdout
  if args == ["--texts"] then
    for t in input.splitOn "\x00" do
      out.putStrLn s!"{← lake t}\t{← compiler t}"
  else
    for f in input.splitOn "\n" do
      if f != "" then
        let t ← IO.FS.readFile f
        out.putStrLn s!"{← lake t}\t{← compiler t}"
