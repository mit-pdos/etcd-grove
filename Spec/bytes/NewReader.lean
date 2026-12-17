/-
`bytes.NewReader(b)`: a reader of `b`'s bytes. Perennial translates `NewReader` with its body
(`Perennial/Code/bytes.lean`, since #94 pinP); the proof is `Proof/bytes/NewReader.lean`. T5(b), 2026-12-05
(coordinator-E #89 7441270222; ledger "`bytes.NewReader`'s one canonical spec"). Lean-first.
-/
module

public import Proof.bytes.Reader
public import Perennial.Proof.bytes.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

/-- **`bytes.NewReader(b)`**: a fresh `*bytes.Reader` reading `b`'s bytes `bs` (`bytes.readerAt`), which
takes the caller's share `dq` of `b`. Go (go1.27.3 `bytes/reader.go`): `return &Reader{b, 0, -1}`, a fresh
allocation aliasing `b`, with no other effect; the `Reader`'s methods never write `s`. -/
abbrev bytes.NewReader.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ b ↦*{dq} bs }}
    (App (Val (@! _root_.Perennial.bytes.NewReader)) (Val #b))
  {{ (l : Loc), RET #l; bytes.readerAt l bs }}

end spec

end EtcdGrove
end Perennial
