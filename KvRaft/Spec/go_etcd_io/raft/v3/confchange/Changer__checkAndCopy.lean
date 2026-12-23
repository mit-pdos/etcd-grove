-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/confchange/Changer__checkAndCopy.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`Changer.checkAndCopy` clones the tracker's config and progress map and checks them.
Lean-first (no Rocq counterpart); see `InvConfchange.lean`.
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

/-- `checkAndCopy()`: a fresh copy of the configuration (`Config.Clone`, which does not copy
`AutoLeave`) and a fresh progress map whose `Progress` objects are fresh shallow copies of
the tracker's (the same values: `ppr := *pr`), checked by `checkAndReturn`. The tracker is
only read and comes back whole. (Generalized 2026-10-12; until then the copies took the
originals' `ownProgress`, inflight rings included.) -/
abbrev confchange.Changer.checkAndCopy.spec : Prop :=
  ∀ (chg : confchange.Changer) (c : CfgM) (prs : GMap w64 Loc)
    (pvs : GMap w64 tracker.Progress) (dqc dqm dqp : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ ownTrackerCC chg.Tracker' dqc dqm dqp c prs pvs }}
    (App (Val (chg @!! confchange.Changer.ty @!! go!"checkAndCopy")) (Val #()))
  {{ (cfg' : tracker.Config) (trk : Loc) (err : GoInterface),
      RET (PairV (PairV #cfg' #trk) #err);
      ownTrackerCC chg.Tracker' dqc dqm dqp c prs pvs ∗
      (⌜¬ CfgInv (clearAutoLeave { cfg := c, prs := flagsOf pvs }) ∧ err ≠ interface.nil⌝ ∨
       (⌜CfgInv (clearAutoLeave { cfg := c, prs := flagsOf pvs }) ∧ err = interface.nil⌝ ∗
        ownCfgCC cfg' (DFrac.own 1) { c with autoLeave := false } ∗
        ∃ (prs' : GMap w64 Loc), trk ↦$ prs' ∗ ([∗map] _k ↦ pr;pv ∈ prs';pvs, pr ↦ pv))) }}

end spec

end EtcdGrove
end Perennial
