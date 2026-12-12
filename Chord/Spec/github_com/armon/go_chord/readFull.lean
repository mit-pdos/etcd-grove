/- Lean-first (no Rocq counterpart).

`readFull(c, buf)` on the end `s` of the connection `cn`, whose reader has read `R` with protocol `P`
(`recvTokL`): it reads into `buf` until it is full or a read fails. Whatever it returns, the reader has
read `got` after `R` and `buf` starts with `got`; `nil` only with `buf` full of what was read.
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
abbrev readFull.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (R : List w8)
    (buf : GoSlice) (bs0 : List w8) (eof ed : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ net.isConn (GF := GF) c cn s a ∗ buf ↦* bs0 ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      recvTokL (Gg := hG.goose_globalGS) cn s P R }}
    (App (App (Val (@! github_com.armon.go_chord.readFull)) (Val #c)) (Val #buf))
  {{ (err : GoInterface), RET #err; ∃ (got bs' : List w8),
      recvTokL (Gg := hG.goose_globalGS) cn s P (R ++ got) ∗ buf ↦* bs' ∗ errOk err ∗
      ⌜bs'.length = bs0.length ∧ got <+: bs' ∧ (err = interface.nil → got = bs')⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
