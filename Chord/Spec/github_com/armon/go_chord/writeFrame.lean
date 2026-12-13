/- Lean-first (no Rocq counterpart).

`writeFrame(c, body)`: writes `body`'s frame on the end `s` of `cn`, for a writer that has written
`W0` and may write the frame after it (`sendTok`, the protocol `P` of `W0 ++ frame bd` for a body
that fits a frame; a longer one is refused, nothing written). `nil` only with
the whole frame written; whatever it returns, the writer has written a prefix of it.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Chord.Proof.github_com.armon.go_chord.Defs
public import Net.Proof.net.Base
public import Perennial.Proof.io.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev writeFrame.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (W0 : List w8)
    (body : GoSlice) (bd : List w8) (dq : DFrac) (ed : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ net.isConn (GF := GF) c cn s a ∗ body ↦*{dq} bd ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      sendTok (Gg := hG.goose_globalGS) cn s P W0 ∗
      □ (⌜bd.length ≤ frameMax⌝ -∗ P cn (W0 ++ frame bd)) }}
    (App (App (Val (@! github_com.armon.go_chord.writeFrame)) (Val #c)) (Val #body))
  {{ (err : GoInterface), RET #err; ∃ w, body ↦*{dq} bd ∗
      sendTok (Gg := hG.goose_globalGS) cn s P (W0 ++ w) ∗ errOk err ∗
      ⌜w <+: frame bd ∧ (err = interface.nil → w = frame bd ∧ bd.length ≤ frameMax)⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
