/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/Raft__State.lean (241f27e).
-/
/-
`raft.(*Raft).State`'s spec (raft-internal interface, notes/raft-iface.md). The role, exactly with a quarter of it (#68 H2 R6); some state otherwise.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws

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

/-- `(*Raft).State`: (#68 H2 R6) with a quarter of the role (`roleW`: lent by the main goroutine to a write
window or to an observer of a role change), the role itself; without, some state; (#68 H2b, helper rx) on
any goroutine, the client's step `Q` at the read, given its mirror of the role (`rc.hk.elect.role i`, which
`roleLaw` keeps at the `state` cell's value) at the value read: the value returned was the role then; (#68 H2b,
helper rp) the step is also lent the cell's half of the role ghost (`rc.dur.role`) at that value, so a client
holding a quarter (a write window's `roleW`) learns that the role read is the window's. -/
abbrev github_com.hashicorp.raft.Raft.State.spec : Prop :=
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (st : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗ roleW rc st }}
    (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"State")) (Val #()))
  {{ RET #st; roleW rc st }}) ∧
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i }}
    (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"State")) (Val #()))
  {{ (st : w32), RET #st; True }}) ∧
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (Q : w32 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
     (∀ st : w32, rc.hk.elect.role i st ∗ ghostVar rc.dur.role (1 : Qp).half.half st ={⊤ \ ↑stateN}=∗
       rc.hk.elect.role i st ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗ Q st) }}
    (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"State")) (Val #()))
  {{ (st : w32), RET #st; Q st }})

end spec

end Perennial
