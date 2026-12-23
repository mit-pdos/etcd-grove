/-
`raft.(*raftState).advanceLastSnapshot`'s spec (#68, Antithesis's patch R4 (f): the snapshot goroutine's `takeSnapshot`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.core.Laws

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- `(*raftState).advanceLastSnapshot(si, st)`: On the `raftState` that the `*Raft` `r` embeds. Under `lastLock`,
stores `(si, st)` as the last snapshot if `si` is above the stored index (else nothing), given
`lastLockInv`'s facts for it (as `setLastSnapshot`). -/
abbrev github_com.hashicorp.raft.raftState.advanceLastSnapshot.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (si st : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
     (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat st⌝ ∗
       applLb rc (uint.nat si) ∗
       (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat st))) }}
    (App (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"advanceLastSnapshot")) (Val #si)) (Val #st))
  {{ RET #(); True }}

end spec

end Perennial
