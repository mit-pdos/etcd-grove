/- I-W, I-S, I-CU. Extend the restart store's committed history and
snapshot receipts at the same update that advances its physical history. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz walReadsOf SDK walOk_of_readCmt)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie bootFixOf)
open Perennial.EtcdGrove.Skel.Model (WOk WOk_prefix WOk_write WOk_sup)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W, I-S. A writing operation adds one committed read and a certificate
for its snapshot base. The larger of the two committed log bounds suffices. -/
theorem storeCertR_write (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta)
    (H : WalHist) (m : Nat) (o : WalOp) (σ : StorContents) (hm : m ≤ H.length)
    (hr : walRead (H ++ [o]) = some σ) (hw : Robust.walWrites o = true) :
    storeCertR cl sd (walAbsOfHist md H m) ∗ walReadOk cl (fun j => SDK sd (uint.nat j)) σ ⊢
      storeCertR cl sd (walAbsOfHist md (H ++ [o]) m) := by
  iintro ⟨#Hc, #Hr⟩
  iunfold walReadOk at Hr
  icases Hr with ⟨⟨%l, #Hl, %hl⟩, #Hd⟩
  ihave #Hs : SDK sd σ.b $$ []
  · iunfold walSnapDur at Hd
    rcases walRead_snapBase hr with ⟨-, hb⟩ | ⟨sm, hs, hb⟩
    · iunfold SDK; ileft; ipureintro; simp [StorContents.b, hb]
    · icases Hd with (%hn | ⟨%sm', %hs', #Hd⟩)
      · rw [hs] at hn; cases hn
      · rw [hs] at hs'
        simp only [Option.some.injEq, SnapshotM.mk.injEq, true_and] at hs'
        subst hs'
        simp only [StorContents.b, hb]; iapply Hd
  iunfold storeCertR at Hc
  icases Hc with ⟨%C, %A, #HC, %hC, #HA⟩
  iunfold skelClb at HC
  ihave %hcmp := isCommittedLogLb_agree cl C l $$ [HC Hl]
  · iframe HC Hl
  have hstep (C' : List LogEntry) (hc : C <+: C') (hll : l <+: C') :
      WOk (P := skelP) C' (walOf (walAbsOfHist md (H ++ [o]) m)) (σ.b :: A) := by
    simp only [walAbsOfHist, walOf_made, Robust.walReadsOf_snoc_writes H hw, hr, Option.getD_some,
      List.map_append, List.map_cons, List.map_nil, List.take_append_of_le_length hm] at hC ⊢
    have hc' := WOk_sup (A' := σ.b :: A) (fun _ hj => List.mem_cons_of_mem _ hj) (WOk_prefix hc hC)
    exact WOk_write hc' (walOk_of_readCmt hl hll) (by simp [rsOf])
      (Nat.le.step (hC.1 _ _ _ rfl))
  iunfold storeCertR
  ihave #HA' : □ ∀ j, ⌜j ∈ σ.b :: A⌝ → SDK sd j $$ []
  · imodintro
    iintro %j %hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · iexact Hs
    · iapply HA $$ %j %hmem
  rcases hcmp with h | h
  · iexists l, (σ.b :: A); iunfold skelClb; iframe Hl HA'
    ipureintro; exact hstep l h (List.prefix_refl _)
  · iexists C, (σ.b :: A); iunfold skelClb; iframe HC HA'
    ipureintro; exact hstep C (List.prefix_refl _) h

/-- I-W. SaveSnapshot above the commit adds an unchanged read, so it
needs precisely the previous snapshot receipt. -/
theorem storeCertR_snap (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta)
    (H : WalHist) (m : Nat) (sm : SnapshotMetadataM) (al : Bool) (σ : StorContents)
    (hm : m ≤ H.length) (hn : walNz (H.take m) ≠ []) (hr : walRead H = some σ)
    (hrise : σ.commit < uint.nat sm.Index') :
    storeCertR cl sd (walAbsOfHist md H m) ⊢ storeCertR cl sd (walAbsOfHist md (H ++ [.snap sm al]) m) := by
  have hnz : walNz H ≠ [] := by
    have hp := Robust.walNz_prefix (List.take_prefix m H)
    have := List.length_pos_iff.mpr hn
    exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le this hp.length_le)
  have hh : σ.hs = walLastHS H := walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hr)
  have hr' := walRead_snoc_snap_above H sm al (by rw [← hh]; exact hrise)
  have h := storeCertR_dupLast cl sd md (walReadsOf H) (walNz (H.take m)).length true
  simp only [walAbsOfHist, Robust.walReadsOf_snoc_writes H (o := .snap sm al) rfl, hr', hr,
    Option.getD_some, List.take_append_of_le_length hm, Robust.walReadsOf_getLast? hnz hr,
    ↓reduceIte, Option.toList_some] at h ⊢
  exact h

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts]

/-- I-W. A pending snapshot since the last drop is live. Thus the
post-Save absence of uncommitted live snapshots makes the read clean. -/
theorem clean_of_noDangling {H : WalHist} (hd : walNoDangling H) : walNeedsDrop H = false := by
  let p : WalOp → Bool := fun o => match o with | .drop _ => false | _ => true
  let B := (H.reverse.takeWhile p).reverse
  have hb : walNoDrop B := by
    intro x h
    have h' : WalOpG.drop x ∈ H.reverse.takeWhile p := List.mem_reverse.mp h
    have hbad := List.all_eq_true.mp List.all_takeWhile _ h'
    contradiction
  have he : (H.reverse.dropWhile p).reverse ++ B = H := by
    unfold B
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  unfold walNeedsDrop walNeedsDropFrom
  rw [List.drop_zero, List.any_eq_false]
  intro o ho
  cases o with
  | snap sm al =>
    have hmem : WalOpG.snap sm al ∈ B := List.mem_reverse.mpr ho
    have hl : WalOpG.snap sm al ∈ walLive H := by
      rw [← he, walLive_append_noDrop _ hb]
      exact List.mem_append_right _ hmem
    simp [Nat.not_lt.mpr (hd sm al hl)]
  | save _ _ => simp
  | drop _ => simp

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
