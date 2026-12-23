/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/raftState__getCommitIndex.lean (241f27e).
-/
/-
`raft.(*raftState).getCommitIndex`'s spec (raft-internal interface, notes/raft-iface.md). On the `raftState` that the `*Raft` `r` embeds. Strong form: the main goroutine reads its `cidx`; weak form (the replication goroutine of the leader of `T`, `readCidx_repl`): a commit index that may be sent in `T`, or the server already left `T`.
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

/-- `(*raftState).getCommitIndex`: On the `raftState` that the `*Raft` `r` embeds. Strong form: the main goroutine reads its `cidx`; weak form (the replication goroutine of the leader of `T`, `readCidx_repl`): a commit index that may be sent in `T`, or the server already left `T`, (#68 R4) with its provenance; any goroutine (`Raft.CommitIndex`): a commit index with its provenance (`cidxProv`), (#68 H2b, helper ci) at
least any lower bound held (`cidxLb`). -/
abbrev github_com.hashicorp.raft.raftState.getCommitIndex.spec : Prop :=
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ Inv γ ∗ cidxCell r γ rc i ∗
     srvDurInv γ rc i ∗ srvV rc s }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getCommitIndex")) (Val #()))
  {{ RET #(W64 s.cidx); srvV rc s }}) ∧
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ Inv γ ∗ cidxCell r γ rc i ∗
     srvDurInv γ rc i ∗ leaderIs γ T i ∗ termLb γ i T }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getCommitIndex")) (Val #()))
  {{ (c : w64), RET #c; (lciOk γ T (uint.nat c) ∨ termLb γ i (T + 1)) ∗ cidxProv γ rc i (uint.nat c) }}) ∧
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ cidxCell r γ rc i ∗ cidxLb rc k }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getCommitIndex")) (Val #()))
  {{ (c : w64), RET #c; cidxProv γ rc i (uint.nat c) ∗ ⌜k ≤ uint.nat c⌝ }})

end spec

end Perennial
