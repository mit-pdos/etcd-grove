/- I-F, I-B. The startup writer before the server publishes its backend. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open go_etcd_io.etcd.server.v3.storage.schema

/-- I-B. Neither opening nor the idempotent creation of Meta installs
any keys. This includes the members bucket read by v3ConfStateIs. -/
theorem preCreateB_window {D : Data} (h : preCreateB D) :
    bootWin D ∧ D.lookup go!"members" = none := by
  refine ⟨⟨h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases h.2 with rfl | rfl <;> simp [dget]
  · rcases h.2 with rfl | rfl <;> simp [dget]
  · rcases h.2 with rfl | rfl <;> simp [dget]
  · intro n _
    rcases h.2 with rfl | rfl
    · exact Or.inl (by simp)
    · by_cases hn : metaName = n
      · subst n; exact Or.inr (Or.inl (by simp))
      · exact Or.inl (by rw [GMap.lookup_insert_ne _ _ hn]; simp)
  · rcases h.2 with rfl | rfl
    · left; simp
    · left; rw [GMap.lookup_insert_ne _ _ (by decide : metaName ≠ mvcc.keyName)]; simp
  · rcases h.2 with rfl | rfl <;> exact ⟨by simp [dget, encMeta], by simp [dget, encMeta]⟩
  · intro v hv; rcases h.2 with rfl | rfl <;> simp [dget] at hv
  · rcases h.2 with rfl | rfl
    · simp
    · rw [GMap.lookup_insert_ne _ _ (by decide : metaName ≠ go!"members")]; simp

end Perennial.EtcdGrove.etcd_dist.Skel
