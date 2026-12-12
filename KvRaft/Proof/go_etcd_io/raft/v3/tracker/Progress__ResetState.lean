-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/tracker/Progress__ResetState.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/proof_Progress__ResetState.v`.
-/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.tracker.Progress__ResetState
public import KvRaft.Spec.go_etcd_io.raft.v3.tracker.Inflights__reset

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

theorem tracker.Progress.ResetState.wp_proof
    (wp_Inflights_reset : tracker.Inflights.reset.spec (GF := GF) (hG := hG)) :
    tracker.Progress.ResetState.spec (GF := GF) (hG := hG) := by
  intro pr p st
  wp_start as Hpr
  iNamed Hpr
  wp_auto
  wp_apply wp_Inflights_reset $$ [$Hinfl] as Hinfl
  iapply HΦ
  iapply ownProgress_intro pr _ (progressResetState p st) $$ Hpv [Hinfl]
  · dsimp only [progressResetState]
    iexact Hinfl
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, hra⟩ := (progressAbs_Some _ _ _).1 Habs
  apply (progressAbs_Some _ _ _).2
  exact ⟨h1, rfl, h3, h4, h5, rfl, rfl, rfl, hra⟩

end proof

end EtcdGrove
end Perennial
