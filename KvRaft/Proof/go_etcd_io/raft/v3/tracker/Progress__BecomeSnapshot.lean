-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/tracker/Progress__BecomeSnapshot.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_Progress__BecomeSnapshot.v. -/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.tracker.Progress__BecomeSnapshot
public import KvRaft.Spec.go_etcd_io.raft.v3.tracker.Progress__ResetState

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem tracker.Progress.BecomeSnapshot.wp_proof
    (wp_Progress_ResetState : tracker.Progress.ResetState.spec (GF := GF) (hG := hG)) :
    tracker.Progress.BecomeSnapshot.spec (GF := GF) (hG := hG) := by
  intro pr p snapshoti
  wp_start as Hpr
  wp_auto
  -- `ResetState` is specified on `ownProgress` at the exact new record;
  -- open what it returns to step the field writes that follow
  rw [show tracker.StateSnapshot = #(prstateW64 PRState.snapshot) from rfl]
  wp_apply wp_Progress_ResetState _ _ PRState.snapshot $$ [$Hpr] as Hpr
  unfold ownProgress
  iNamed Hpr
  wp_auto
  iapply HΦ
  iexists _
  simp only [progressBecomeSnapshot]
  iframe Hpv Hinfl
  ipureintro
  -- Rocq `progress_abs_from Habs`
  rw [progressAbs_Some] at Habs ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, hra⟩ := Habs
  simp only [progressResetState] at *
  exact ⟨h1, h2, h3, trivial, trivial, trivial, h8, h9, hra⟩

end proof

end EtcdGrove
end Perennial
