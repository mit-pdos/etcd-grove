-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/confchange/Changer__LeaveJoint.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`Changer.LeaveJoint` leaves a joint configuration. Lean-first (no Rocq counterpart);
see `InvConfchange.lean`.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvConfchange

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `LeaveJoint()`: `leaveJointM` on the tracker's state. No `Progress` is allocated, so
no `MaxInflight` bound. -/
abbrev confchange.Changer.LeaveJoint.spec : Prop :=
  ∀ (p : Loc) (chg : confchange.Changer) (c : CfgM) (prs : GMap w64 Loc)
    (pvs : GMap w64 tracker.Progress) (dq dqc dqm dqp : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ p ↦{dq} chg ∗ ownTrackerCC chg.Tracker' dqc dqm dqp c prs pvs }}
    (App (Val (p @!! go.GoType.PointerType confchange.Changer.ty @!! go!"LeaveJoint")) (Val #()))
  {{ (cfg : tracker.Config) (trk : Loc) (err : GoInterface),
      RET (PairV (PairV #cfg #trk) #err);
      p ↦{dq} chg ∗ ownTrackerCC chg.Tracker' dqc dqm dqp c prs pvs ∗
      -- (2026-12-13, W02 `hBF` stage 3) every new `Progress` is a copy: no fresh key
      ownResult chg pvs (leaveJointM { cfg := c, prs := flagsOf pvs }) cfg trk err (fun _ => False) }}

end spec

end EtcdGrove
end Perennial
