/-
The definitions zerolog's `New(nil)` gives (`log.go`), out of `NewNil.lean` (which proves `New(nil)` and
`Nop()` over them) so that the vocabulary of zerolog's axioms (`Spec.lean`, `EventTok.lean`) imports no
proof (rabia's challenge, etc/challenges/rabia.toml).
-/
module

public import Rabia.Proof.github_com.rs.zerolog.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.rs.zerolog

section def_
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The writer `New(w)` gives its logger for a non-`nil` writer `w` (`log.go`): `w` itself if it is a
`LevelWriter`, else `w` wrapped in a `levelWriterAdapter`. -/
def newLevelWriter (w : GoInterface) : GoInterface :=
  match w with
  | GoInterface.ok ii =>
    if go.typeSetContains ii.ty LevelWriter.ty = true then w
    else interface.mkOk levelWriterAdapter.ty #({ Writer' := w } : levelWriterAdapter)
  | GoInterface.nil => interface.mkOk levelWriterAdapter.ty #({ Writer' := w } : levelWriterAdapter)

/-- The logger `New` returns for the writer `w` (`New(nil)`: `w` is `ioutil.Discard`'s value). -/
def newLogger (w : GoInterface) : Logger :=
  { w' := newLevelWriter w, level' := W8 (-1), sampler' := GoInterface.nil, context' := slice.nil,
    hooks' := slice.nil, stack' := false }

end def_

end github_com.rs.zerolog
end Perennial
