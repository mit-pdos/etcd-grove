/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/raftState__getState.lean (241f27e).
-/
/-
`raft.(*raftState).getState`'s spec (raft-internal interface, notes/raft-iface.md). On the `raftState` that the `*Raft` `r` embeds. Strong form: with a fraction of the role ghost variable (the main goroutine's half, or a quarter it lent, #68 H2 R6), the exact value; weak form: one of the three states.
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

/-- `(*raftState).getState`: On the `raftState` that the `*Raft` `r` embeds. Strong form: with a fraction of the role ghost variable (the main goroutine's half, or a quarter it lent, #68 H2 R6), the exact value; weak form: one of the three states; (#68 H2b, helper rx) peek form: the client's step `Q` at the read, with its mirror of the role (`rc.hk.elect.role i`) and (#68 H2b, helper rp) the cell's half of the role ghost at the value read. -/
abbrev github_com.hashicorp.raft.raftState.getState.spec : Prop :=
  (∀ (r : Loc) (rc : RCtx GF) (i : SID) (st : w32) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ stateCell r rc i ∗ ghostVar rc.dur.role q st }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getState")) (Val #()))
  {{ RET #st; ghostVar rc.dur.role q st }}) ∧
  (∀ (r : Loc) (rc : RCtx GF) (i : SID),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ stateCell r rc i }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getState")) (Val #()))
  {{ (st : w32), RET #st; ⌜st = stFollower ∨ st = stCandidate ∨ st = stLeader⌝ }}) ∧
  (∀ (r : Loc) (rc : RCtx GF) (i : SID) (Q : w32 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ stateCell r rc i ∗
     (∀ st : w32, rc.hk.elect.role i st ∗ ghostVar rc.dur.role (1 : Qp).half.half st ={⊤ \ ↑stateN}=∗
       rc.hk.elect.role i st ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗ Q st) }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getState")) (Val #()))
  {{ (st : w32), RET #st; Q st }})

end spec

end Perennial
