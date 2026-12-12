/- Lean-first (no Rocq counterpart).

`readFrame(c)` on the end `s` of `cn` (`recvTokL`, as `readFull`): the next frame's body, at most
`frameMax` bytes, or an error; whatever it returns, the reader has read `got` more.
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
abbrev readFrame.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (R : List w8)
    (eof ed : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ net.isConn (GF := GF) c cn s a ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      recvTokL (Gg := hG.goose_globalGS) cn s P R }}
    (App (Val (@! github_com.armon.go_chord.readFrame)) (Val #c))
  {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err); ∃ got,
      recvTokL (Gg := hG.goose_globalGS) cn s P (R ++ got) ∗ errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨
        ∃ bd, ⌜err = interface.nil ∧ got = frame bd ∧ bd.length ≤ frameMax⌝ ∗ b ↦* bd) }}

end spec

end github_com.armon.go_chord

end Perennial
