/- I-CU. Decide C12's pending snapshot by writing the HardState. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCatchUpAppend

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walAbsOfHist walNz walReadsOf)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie bootFixOf keepTie_snoc)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. Agreement after removing nonwriting records is enough to transport the
commit bound at any snapshot threshold, including a future commit. -/
theorem c12_commit_eq {A H : WalHist} (c : Nat) (hnz : walNz A = walNz H)
    (ha : walCommitLeAt A c) : walCommitLeAt H c := by
  have hf (B : WalHist) :
      walNz ((walLive B).filter (walKeep c)) = (walLive (walNz B)).filter (walKeep c) := by
    rw [Robust.walLive_walNz, walNz, walNz, List.filter_filter, List.filter_filter]
    congr 1
    funext o
    exact Bool.and_comm _ _
  have he : walNz ((walLive H).filter (walKeep c)) = walNz ((walLive A).filter (walKeep c)) := by
    rw [hf, hf, hnz]
  let L := (walLive H).filter (walKeep c)
  let K := (walLive A).filter (walKeep c)
  intro n τ hr
  have hk : ∃ k, walNz (L.take n) = walNz (K.take k) := by
    have hm := (Robust.walNz_prefix (List.take_prefix n L)).length_le
    change walNz L = walNz K at he
    rw [he] at hm
    rw [Robust.walNz_take L n, he]
    cases hlen : (walNz (L.take n)).length with
    | zero => exact ⟨0, by simp [Robust.walNz_nil]⟩
    | succ i =>
      obtain ⟨k, -, -, hk⟩ := Robust.walNz_take_succ K i (by omega)
      exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hk
  apply ha k τ
  rw [← Robust.walFoldChkFrom_walNz, ← hk, Robust.walFoldChkFrom_walNz]
  exact hr

/-- I-CU. The snapshot now decides the base. At the new commit threshold the
old history has its successful read, followed by a snapshot. This justifies
the intermediate fold even if a silent operation followed that snapshot. -/
theorem c12_saveSnap (cl : Cluster) (S : RaftState) (md : Robust.WalMeta) (Hs0 A : WalHist)
    (σ : StorContents) (sm : SnapshotMetadataM) (al : Bool) (st : HardStateM)
    (hr : walRead A = some σ) (hd : walNoDangling A)
    (hrise : σ.commit < uint.nat sm.Index') (hst : st.Commit' = sm.Index') :
    let B := A ++ [WalOpG.snap sm al]
    let σ' : StorContents := ⟨st, some (SnapshotM.mk [] sm), entryID.mk sm.Term' sm.Index', []⟩
    bootFixOf (GF := GF) cl S σ' ⊢
    ∀ (H : WalHist) (m : Nat),
      ⌜B <+: H ∧ walNz B = walNz H ∧ walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ -∗
      keepTie cl S H m -∗ keepTie cl S (H ++ [.save st []]) m ∗
      ⌜walRestOkR Hs0 md (H ++ [.save st []]) m (walAbsOfHist md (H ++ [.save st []]) m)⌝ ∗
      ⌜walRead (H ++ [.save st []]) = some σ' ∧ walNoDangling (H ++ [.save st []]) ∧
        walReadsOf (H ++ [.save st []]) = walReadsOf B ++ [σ']⌝ := by
  intro B σ'
  iintro #Hbf %H %m %hf Ht
  obtain ⟨-, hnz, hok⟩ := hf
  have hhs : σ.hs = walLastHS A := walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hr)
  have hm : uint.nat (walLastHS A).Commit' < uint.nat sm.Index' := by rw [← hhs]; exact hrise
  have hold : walLastHS H = walLastHS A := by
    rw [← Robust.walLastHS_walNz, ← hnz, Robust.walLastHS_walNz, walLastHS_snoc_snapP]
  have hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0) := by
    rintro ⟨-, -, he⟩; rw [hst] at he; rw [he] at hm; simp at hm
  have hn (I : WalHist) : phsNext (walLastHS I) st = st := by unfold phsNext; exact ite_eq_right hne
  have hlast (I : WalHist) : walLastHS (I ++ [.save st []]) = st := by rw [walLastHS_snoc_saveP, hn]
  have hi := hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hi
  have hrB : walRead (B ++ [.save st []]) = some σ' := by
    unfold B; rw [List.append_assoc]; exact walRead_snoc_snap_save A sm al st σ hr hm hst hd
  have hdB : walNoDangling (B ++ [.save st []]) := by
    intro b a hmem
    rw [hlast, hst]
    unfold B at hmem
    rw [walLive_snoc_save, walLive_snoc_snap] at hmem
    simp at hmem
    rcases hmem with hj | ⟨rfl, rfl⟩
    · exact Nat.le_trans (hd b a hj) (Nat.le_of_lt hm)
    exact Nat.le_refl _
  have hnz' : walNz (B ++ [.save st []]) = walNz (H ++ [.save st []]) := by
    rw [Robust.walNz_append B _, Robust.walNz_append H _, hnz]
  obtain ⟨hnew, hnd, -⟩ := c12_read_eq hnz' hrB hdB
  have hclB := c12_commit_eq _ hnz.symm hi.2.1
  rw [hold] at hclB
  have hclA : walCommitLe A := by
    unfold walCommitLeAt B at hclB
    rw [walLive_snoc_snap, List.filter_append] at hclB
    have hf : [WalOpG.snap sm al].filter (walKeep (uint.nat (walLastHS A).Commit')) = ([] : WalHist) := by
      simp [walKeep, Nat.not_le.mpr hm]
    rw [hf, List.append_nil] at hclB
    exact hclB
  have hcl : walCommitLe (H ++ [.save st []]) := by
    obtain ⟨hrc, hcc⟩ := histReads_of_noDangling hr hclA hd _ (Nat.le_of_lt hm)
    rw [walRead_eq_at, hlast, hst] at hnew
    rw [walCommitLe_eq_at, hlast, hst]
    refine walCommitLeAt_snoc_save (c12_commit_eq _ hnz (walCommitLeAt_snoc_snap sm al hcc hrc)) hnew ?_
    simp [σ', StorContents.commit, StorContents.last, StorContents.b, hst]
  have hmo : walCommitMono (H ++ [.save st []]) :=
    walCommitMono_snoc_save hi.2.2.1 (by rw [hn, hold, hst]; exact Nat.le_of_lt hm)
  isplitl [Ht]
  · iapply keepTie_snoc (.save st []) σ' hnew
    iframe Ht; iright; iexact Hbf
  ipureintro
  refine ⟨walRestOkR_snoc _ hok (by rw [hnew]; rfl) hcl hmo
    (walIdxLe_append hi.2.2.2.1 (walIdxLe_save (by simp))) (SnapPos_snoc_save st [] hi.2.2.2.2),
    hnew, hnd, ?_⟩
  have hw : Robust.walWrites (.save st []) = true := by
    simp [Robust.walWrites]
    exact Or.inr (Or.inr (fun hz => by rw [hst] at hz; rw [hz] at hm; simp at hm))
  rw [Robust.walReadsOf_snoc_writes H hw, hnew]
  unfold walReadsOf
  rw [hnz]; rfl

#print axioms c12_commit_eq
#print axioms c12_saveSnap
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
