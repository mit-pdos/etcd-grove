/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/raftState__setCommitIndex.lean (241f27e).
-/
/-
`raft.(*raftState).setCommitIndex`'s spec (raft-internal interface, notes/raft-iface.md). On the `raftState` that the `*Raft` `r` embeds. The protocol step at the store (`setCidx_upd`) is the caller's ghost update.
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

/-- `(*raftState).setCommitIndex`: On the `raftState` that the `*Raft` `r` embeds. The protocol step at the store (`setCidx_upd`) is the caller's ghost update. (#68 R4) The new value comes with its provenance (`cidxProv`), which the cell keeps; (#68 H2b, helper rx) the update makes it (a leader commit's `durLb` is the step's); (#68 H2b, helper ci) the update shows the commit index does not decrease (`c0 ≤ c`), and the call gives a lower bound of it (`cidxLb`). -/
abbrev github_com.hashicorp.raft.raftState.setCommitIndex.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (c : w64) (Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ cidxCell r γ rc i ∗
     (∀ c0 : Nat, cidxV rc c0 -∗ |NC={⊤ \ ↑cidxN}=> ⌜c0 ≤ uint.nat c⌝ ∗ cidxV rc (uint.nat c) ∗
       cidxProv γ rc i (uint.nat c) ∗ Q) }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"setCommitIndex")) (Val #c))
  {{ RET #(); Q ∗ cidxLb rc (uint.nat c) }}

end spec

end Perennial
