-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/tracker/Progress__SentCommit.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_Progress__SentCommit.v.
-/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.tracker.Progress__SentCommit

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
theorem tracker.Progress.SentCommit.wp_proof :
    tracker.Progress.SentCommit.spec (GF := GF) (hG := hG) := by
  intro pr p commit
  wp_start as Hpr
  iunfold ownProgress at Hpr
  icases Hpr with ⟨%pv, Hpr⟩
  iNamed Hpr
  wp_auto
  iapply HΦ
  iapply ownProgress_intro pr _ (progressSentCommit p commit) $$ Hpv [Hinfl]
  · dsimp only [progressSentCommit]
    iexact Hinfl
  ipureintro
  have H := (progressAbs_Some _ _ _).1 Habs
  apply (progressAbs_Some _ _ _).2
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, hra⟩ := H
  exact ⟨h1, h2, h3, h4, rfl, h6, h8, h9, hra⟩

end proof

end EtcdGrove
end Perennial
