-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/tracker/Progress__BecomeReplicate.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_Progress__BecomeReplicate.v. -/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.tracker.Progress__BecomeReplicate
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

theorem tracker.Progress.BecomeReplicate.wp_proof
    (wp_Progress_ResetState : tracker.Progress.ResetState.spec (GF := GF) (hG := hG)) :
    tracker.Progress.BecomeReplicate.spec (GF := GF) (hG := hG) := by
  intro pr p
  wp_start as Hpr
  wp_auto
  -- `ResetState` is specified on `ownProgress` at the exact new record;
  -- open what it returns to step the field writes that follow
  rw [show tracker.StateReplicate = #(prstateW64 .replicate) from rfl]
  wp_apply wp_Progress_ResetState _ _ .replicate $$ [$Hpr] as Hpr
  unfold ownProgress
  iNamed Hpr
  wp_auto
  iapply HΦ
  iexists _
  simp only [progressBecomeReplicate]
  iframe Hpv Hinfl
  ipureintro
  -- Rocq `progress_abs_from Habs`
  rw [progressAbs_Some] at Habs ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, hra⟩ := Habs
  exact ⟨h1, h2, h3, by simp only [h3, progressResetState], h5, h6, h8, h9, hra⟩

end proof

end EtcdGrove
end Perennial
