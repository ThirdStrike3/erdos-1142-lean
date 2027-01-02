import CutPages
namespace ModularCovers.Six

open Lean Elab Command in
elab "cut_layer " name:ident prev:ident first:num count:num : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / "cuts.txt"
  let src ← IO.FS.readFile path
  let rows := ((src.splitOn "\n").drop first.getNat).take count.getNat
  let mut names := #[]
  for page in rows.toChunks 32 do
    let raw := Syntax.mkStrLit (String.intercalate "\n" page)
    let label := mkIdent (name.getId.appendAfter ("Part" ++ toString names.size))
    elabCommand (← `(cert_page $label $prev $raw))
    names := names.push label
  elabCommand (← `(noncomputable def $name : Archive := extend $prev [$[$names],*]))

end ModularCovers.Six
