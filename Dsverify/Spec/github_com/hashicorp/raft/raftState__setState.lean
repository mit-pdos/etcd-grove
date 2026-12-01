/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/raftState__setState.lean (241f27e).
-/
/-
`raft.(*raftState).setState`'s spec (raft-internal interface, notes/raft-iface.md). The raw atomic store, called as `r.raftState.setState(s)` by `(*Raft).setState` (the receiver is the embedded `raftState`); the main goroutine owns the other half of the ghost variable.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Crash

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

/-- `(*raftState).setState`: The raw atomic store, called as `r.raftState.setState(s)` by `(*Raft).setState` (the receiver is the embedded `raftState`); the main goroutine owns the other half of the ghost variable; (#68 H2b, helper rx) the client's mirror of the role is moved at the store (the caller's step, from `roleLaw`). -/
abbrev github_com.hashicorp.raft.raftState.setState.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (st : w32) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ stateCell r rc i ∗ srvDurInv γ rc i ∗
     ⌜st = stFollower ∨ st = stCandidate ∨ st = stLeader⌝ ∗
     (∀ (y : w32) (X : SrvDur), ghostVar rc.dur.role (1 : Qp).half.half y ∗ rc.hk.elect.role i y ∗ cellObs rc i y ∗
        durCore γ rc i X ={(⊤ \ ↑stateN) \ ↑durN}=∗
       ghostVar rc.dur.role (1 : Qp).half.half st ∗ rc.hk.elect.role i st ∗ cellObs rc i st ∗ durCore γ rc i X ∗ P) }}
    (App (Val ((r.[Raft, go!"raftState"]) @!! go.GoType.PointerType raftState.ty @!! go!"setState")) (Val #st))
  {{ RET #(); P }}

end spec

end Perennial
