/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/Raft__leaderLoop.lean (241f27e).
-/
/-
`raft.(*Raft).leaderLoop`'s spec (internal to the leader part of the main goroutine, MAIN-L). The leader loop of term `s.term`: runs until the state is no longer `Leader`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.leader.Defs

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

/-- `(*Raft).leaderLoop`: The leader loop of term `s.term`: runs until the state is no longer `Leader`. -/
abbrev github_com.hashicorp.raft.Raft.leaderLoop.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (tid : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
     mainOwnAt r γ rc i s stLeader ∗ cftH rc false ∗ leaderOwnC r γ rc i s.term s.log ∗ rtok tid ∗
     (∃ n0 : Nat, len0Is γ s.term n0 ∗ ⌜n0 < s.log.length⌝) ∗ rc.hk.elect.led i s.term }}
    (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"leaderLoop")) (Val #()))
  {{ RET #(); mainOwn r γ rc i ∗ (∃ L : RLog, leaderOwnC r γ rc i s.term L) ∗ rtok tid }}

end spec

end Perennial
