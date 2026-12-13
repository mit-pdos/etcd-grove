/- I-W. Certify the newest valid snapshot after scanning an unpurged WAL with torn records.

The scan commit and all drops after the certified base respect its commit. Thus every
valid base pair survives. A selected pair already valid there must have the base
read's index, so its existing certificate suffices. A later save can also revive
a dangling record, whose certificate comes from the carry at that same base. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalPreRec
import Proof.go_etcd_io.etcd.server.v3.storage.wal.SegPre
import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashLaws

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open WalEnc WalFs
open Perennial.EtcdGrove.Robust (SDK walNz walWrites walNz_append walNz_prefix walNz_take_succ walLastHS_walNz)
variable [GooseExts]

/-- VSE ignores entries. Reinterpret the scanned prefix at the server without changing any torn records. -/
theorem scan_srv_map (H H0 : List (WalOpG WalEnt)) (os : WalHist)
    (hos : ∀ o ∈ os, tornRowPin H H0 o) :
    (H.map WalOpG.toM ++ os).map (walOpMapE walEntUnwrap) = walSrvHist H ++ os := by
  rw [List.map_append]
  congr 1
  suffices h : os.map (walOpMapE walEntUnwrap) = os.map id by simpa using h
  apply List.map_congr_left
  intro o ho
  have h := (hos o ho).1
  cases o with
  | save hs es => obtain ⟨rfl, -⟩ := h; rfl
  | snap _ _ => rfl
  | drop _ => rfl

/-- A positive newest pair names a live record in the scanned history. -/
theorem scan_live_record (X : WalHist) (s : w64 × w64) (hz : uint.nat s.1 ≠ 0)
    (hs : walNewestPair (walValidSnaps X 0) = some s) :
    ∃ m al, WalOpG.snap m al ∈ walLive X ∧ (m.Index', m.Term') = s := by
  have hp := walNewestPair_mem hs
  rw [walValidSnaps, List.mem_append] at hp
  rcases hp with hp | hp
  · simp at hp; subst s; exact absurd rfl hz
  obtain ⟨o,hm,he⟩ := List.mem_filterMap.1 hp
  cases o with
  | snap m al =>
    dsimp only at he
    split at he
    · exact ⟨m, al, by simpa using hm, Option.some.inj he⟩
    · cases he
  | save _ _ | drop _ => cases he

/-- Filtering out empty saves commutes with converting WAL operations to server records. -/
theorem scan_nz_srvHist (X : List (WalOpG WalEnt)) :
    walNz (walSrvHist X) = walSrvHist (walNzH X) := by
  induction X with
  | nil => rfl
  | cons o X ih =>
    have hw : walWrites (walOpMapE walEntUnwrap o.toM) = !walZeroB o := by
      cases o <;> simp [walWrites, walZeroB, hsEmptyP, WalOpG.toM, walOpMapE]
    unfold walNz walSrvHist walNzH at *
    simp only [List.map_cons, List.filter_cons, hw]
    split <;> simp only [List.map_cons, ih]

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

private theorem scan_nz_prefix {A B : List (WalOpG WalEnt)} (h : walNzH A <+: walNzH B) :
    walNz (walSrvHist A) <+: walNz (walSrvHist B) := by
  rw [scan_nz_srvHist, scan_nz_srvHist]
  exact (h.map WalOpG.toM).map (walOpMapE walEntUnwrap)

/-- Cancel the very same base on both sides before transferring an occurrence.
This keeps an equal record earlier in the history from serving as the witness. -/
private theorem scan_suffix_mem {I R : WalHist} {k : Nat} {o : WalOp}
    (hp : walNz (I.take k ++ R) <+: walNz I) (hm : o ∈ R) (hw : walWrites o = true) :
    o ∈ I.drop k := by
  have hsub : walNz R <+: walNz (I.drop k) := by
    obtain ⟨S,hS⟩ := hp
    refine ⟨S, List.append_cancel_left («as» := walNz (I.take k)) ?_⟩
    rw [← List.append_assoc, ← walNz_append, hS, ← walNz_append, List.take_append_drop]
  have hd : o ∈ walNz R := List.mem_filter.2 ⟨hm, hw⟩
  exact (List.mem_filter.1 (hsub.subset hd)).1

/-- A live scan snapshot at or below the pre-crash commit either survives at the base or
has an occurrence in the certified interval. Cancel the normalized base before using membership,
so an equal earlier record cannot stand in for one after the base. -/
theorem scan_snap_occ {H H0 : List (WalOpG WalEnt)} {n t k : Nat}
    (hkn : k ≤ n) (hnt : n ≤ t) (ht : t ≤ (walSrvHist H0).length)
    (hb : (walSrvHist H0).take n <+: walSrvHist H)
    (hpre : walNzH H <+: walNzH H0)
    (hsa : walSnapsAbove ((walSrvHist H0).drop t) (walLastHS (walSrvHist H0)).Commit')
    {m : SnapshotMetadataM} {al : Bool}
    (hl : WalOpG.snap m al ∈ walLive (walSrvHist H))
    (hle : uint.nat m.Index' ≤ uint.nat (walLastHS (walSrvHist H0)).Commit') :
    WalOpG.snap m al ∈ walLive ((walSrvHist H0).take k) ∨
    WalOpG.snap m al ∈ ((walSrvHist H0).take t).drop k := by
  have hp : (walSrvHist H0).take k <+: walSrvHist H := by
    apply List.IsPrefix.trans _ hb
    have h := List.take_prefix k ((walSrvHist H0).take n)
    rwa [List.take_take, Nat.min_eq_left hkn] at h
  obtain ⟨B,hB⟩ := hp
  rw [← hB] at hl
  rcases walLive_snap_append_cases hl with h | h
  · exact .inl h
  right
  have hnz := scan_nz_prefix hpre
  rw [← hB] at hnz
  have hd := scan_suffix_mem hnz h rfl
  have hkt : k ≤ ((walSrvHist H0).take t).length := by
    rw [List.length_take, Nat.min_eq_left ht]
    exact Nat.le_trans hkn hnt
  rw [← List.take_append_drop t (walSrvHist H0), List.drop_append_of_le_length hkt] at hd
  rcases List.mem_append.1 hd with hh | hh
  · exact hh
  · exact absurd hle (Nat.not_le_of_lt (hsa m al hh))


/-- I-W. Later drop records and the final scan keep every snapshot pair
    that was valid at the base's last saved commit. -/
theorem scan_base_valid {B T : WalHist}
    (hd : ∀ h, WalOpG.drop h ∈ T → uint.nat (walLastHS B).Commit' ≤ uint.nat h.Commit')
    (hc : uint.nat (walLastHS B).Commit' ≤ uint.nat (walLastHS (B ++ T)).Commit') :
    walValidSnaps B 0 ⊆ walValidSnaps (B ++ T) 0 := by
  intro p hp
  simp only [walValidSnaps, List.drop_zero] at hp ⊢
  rcases List.mem_append.1 hp with h | h
  · exact List.mem_append.2 (Or.inl h)
  apply List.mem_append.2
  right
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.1 h
  cases o with
  | save _ _ => cases he
  | drop _ => cases he
  | snap m al =>
    dsimp only at he
    split at he
    · rename_i hle
      have ht : walDropsAfter m T = false := by
        unfold walDropsAfter
        rw [List.any_eq_false]
        intro op hop
        cases op with
        | drop h => simp [Nat.not_lt_of_le (Nat.le_trans hle (hd h hop))]
        | _ => simp
      obtain ⟨j, hj, hjd⟩ := walLive_getElem?_of_mem ho
      have hjl := (List.getElem?_eq_some_iff.1 hj).1
      have hm : WalOpG.snap m al ∈ walLive (B ++ T) := by
        apply walLive_mem_of_getElem? (j := j)
        · rw [List.getElem?_append_left hjl]; exact hj
        · rw [List.drop_append_of_le_length (by omega)]
          unfold walDropsAfter at ht hjd ⊢
          rw [List.any_append, hjd, ht]
      apply List.mem_filterMap.2
      refine ⟨_, hm, ?_⟩
      dsimp only
      rw [ite_eq_left (Nat.le_trans hle hc)]
      exact he
    · cases he

/-- I-W. If the newest scan pair comes from an already valid snapshot
    at the base, its index agrees with the base's recovered index. -/
theorem scan_base_index_of_read {B T : WalHist} {σ : StorContents} {s : w64 × w64}
    {m : SnapshotMetadataM} {al : Bool}
    (hr : walRead B = some σ)
    (hd : ∀ h, WalOpG.drop h ∈ T → uint.nat (walLastHS B).Commit' ≤ uint.nat h.Commit')
    (hc : uint.nat (walLastHS B).Commit' ≤ uint.nat (walLastHS (B ++ T)).Commit')
    (hs : walNewestPair (walValidSnaps (B ++ T) 0) = some s)
    (hm : WalOpG.snap m al ∈ walLive B) (he : (m.Index', m.Term') = s)
    (hv : uint.nat m.Index' ≤ uint.nat (walLastHS B).Commit') :
    uint.nat s.1 = uint.nat σ.base.index' := by
  have hread : walReadCut B 0 = some σ := by
    rw [walReadCut_zero]
    exact hr
  have hmem : s ∈ walValidSnaps B 0 := by
    rw [← he]
    simp only [walValidSnaps, List.drop_zero]
    exact List.mem_append.2 (.inr (List.mem_filterMap.2 ⟨_, hm, by simp [hv]⟩))
  cases hb : walNewestPair (walValidSnaps B 0) with
  | none => rw [walNewestPair_none.1 hb] at hmem; cases hmem
  | some t =>
    rw [walReadCut_base hread hb.symm]
    exact Nat.le_antisymm (walNewestPair_max hb s hmem)
      (walNewestPair_max hs t (scan_base_valid hd hc (walNewestPair_mem hb)))

private theorem scan_take_eq {A B : WalHist} (h : walNz A <+: walNz B) :
    ∃ i ≤ B.length, walNz A = walNz (B.take i) := by
  have eq := List.prefix_iff_eq_take.1 h
  cases e : (walNz A).length with
  | zero => exact ⟨0, Nat.zero_le _, by rw [eq, e]; rfl⟩
  | succ n =>
    obtain ⟨i, -, hi, he⟩ := walNz_take_succ B n (by have := h.length_le; omega)
    exact ⟨i, hi, by rw [eq, e, he]⟩

private theorem scan_ge_of_nz {A B : WalHist} (hm : walCommitMono B) (hp : walNz A <+: walNz B) :
    uint.nat (walLastHS A).Commit' ≤ uint.nat (walLastHS B).Commit' := by
  obtain ⟨i,hi,e⟩ := scan_take_eq hp
  rw [← walLastHS_walNz A, e, walLastHS_walNz]
  exact walCommitMono_take_le hm hi

private theorem scan_mono_pre {A B : WalHist} (hm : walCommitMono B) (hp : A <+: B) :
    walCommitMono A := by
  have := walCommitMono_take hm A.length
  rw [← List.prefix_iff_eq_take.1 hp] at this
  exact this

private theorem scan_mono_at {A B : WalHist} {o : WalOp} (hm : walCommitMono (A ++ o :: B)) :
    match o with
    | .save h _ => hsEmptyP h ∨ uint.nat (walLastHS A).Commit' ≤ uint.nat h.Commit'
    | .drop d => d.Commit' = (walLastHS A).Commit'
    | .snap _ _ => True := by
  have h := hm A.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length] at h
  cases o <;> exact h

private theorem scan_drop_mem {I X : WalHist} {k : Nat} (hp : walNz X <+: walNz I)
    (hk : I.take k <+: X) {d : HardStateM} (hd : WalOpG.drop d ∈ X.drop k) :
    WalOpG.drop d ∈ I.drop k := by
  obtain ⟨R,rfl⟩ := hk
  have hm : WalOpG.drop d ∈ R := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_take]; omega), List.nil_append] at hd
    exact List.mem_of_mem_drop hd
  exact scan_suffix_mem hp hm rfl

private theorem scan_drop_ge {I : WalHist} (hm : walCommitMono I) (k : Nat)
    {d : HardStateM} (hd : WalOpG.drop d ∈ I.drop k) :
    uint.nat (walLastHS (I.take k)).Commit' ≤ uint.nat d.Commit' := by
  obtain ⟨A,B,h⟩ := List.mem_iff_append.1 hd
  have hm' : walCommitMono ((I.take k ++ A) ++ WalOpG.drop d :: B) := by
    rw [List.append_assoc, ← h, List.take_append_drop]; exact hm
  have he : d.Commit' = (walLastHS (I.take k ++ A)).Commit' := scan_mono_at hm'
  rw [he]
  exact scan_ge_of_nz (scan_mono_pre hm' (List.prefix_append _ _)) (walNz_prefix (List.prefix_append _ _))

/-- I-W. The pre-crash base lower bound applies to a non-empty saved state and to every drop. -/
private def scanLowerRow (c : Nat) : WalOp → Prop
  | .save h _ => hsEmptyP h ∨ c ≤ uint.nat h.Commit'
  | .drop d => c ≤ uint.nat d.Commit'
  | .snap _ _ => True

private theorem scan_fold_ge (c : Nat) : ∀ (X : WalHist) (p : HardStateM), c ≤ uint.nat p.Commit' →
    (∀ o ∈ X, scanLowerRow c (walOpVse o)) → c ≤ uint.nat (X.foldl opHS p).Commit'
  | [], _, hp, _ => hp
  | o :: X, p, hp, hX => by
    refine scan_fold_ge c X (opHS p o) ?_ (fun o ho => hX o (List.mem_cons_of_mem _ ho))
    have h := hX o List.mem_cons_self
    cases o with
    | snap _ _ | drop _ => exact hp
    | save hs es =>
      change c ≤ uint.nat (phsNext p hs).Commit'
      by_cases he : hsEmptyP hs
      · rw [phsNext_empty _ _ he]; exact hp
      · have eq : phsNext p hs = hs := by unfold phsNext; exact ite_eq_right he
        rw [eq]
        exact Or.resolve_left h he

private theorem scan_pin_ge {H H0 : List (WalOpG WalEnt)} {o : WalOp} {k : Nat}
    (hm : walCommitMono (walSrvHist H0)) (ho : tornRowPin H H0 o)
    (hk : (walSrvHist H0).take k <+: walSrvHist H) :
    scanLowerRow (uint.nat (walLastHS ((walSrvHist H0).take k)).Commit') (walOpVse o) := by
  obtain ⟨-,A,q,B,rfl,hp,he⟩ := ho
  have hm' : walCommitMono (walSrvHist A ++ walOpMapE walEntUnwrap q.toM :: walSrvHist B) := by
    simpa only [walSrvHist, List.map_append, List.map_cons] using hm
  have hrow := scan_mono_at hm'
  have hA := scan_mono_pre hm' (List.prefix_append _ _)
  have hle := scan_ge_of_nz hA ((walNz_prefix hk).trans (scan_nz_prefix hp))
  rw [he]
  cases q with
  | snap _ _ => trivial
  | drop d =>
    change d.Commit' = (walLastHS (walSrvHist A)).Commit' at hrow
    change _ ≤ uint.nat d.Commit'
    rw [hrow]; exact hle
  | save h es =>
    change hsEmptyP h ∨ uint.nat (walLastHS (walSrvHist A)).Commit' ≤ uint.nat h.Commit' at hrow
    simp only [WalOpG.toM, normOp]
    split
    · right
      unfold walSrvHist at hle
      rw [walLastHS_map] at hle
      exact hle
    · exact hrow.imp_right (Nat.le_trans hle)

/-- I-W. The scanned commit and every drop after the certified base, physical or torn,
are at least the base commit. The pinned rows need not be ordered among themselves. -/
theorem scan_commit_ge (H0 H : List (WalOpG WalEnt)) (os : WalHist) (k : Nat)
    (hm : walCommitMono (walSrvHist H0)) (hpre : walNzH H <+: walNzH H0)
    (hos : ∀ o ∈ os, tornRowPin H H0 o) (hk : (walSrvHist H0).take k <+: walSrvHist H) :
    uint.nat (walLastHS ((walSrvHist H0).take k)).Commit' ≤ uint.nat (walLastHS (H.map WalOpG.toM ++ os)).Commit' ∧
    (∀ d, WalOpG.drop d ∈ os →
      uint.nat (walLastHS ((walSrvHist H0).take k)).Commit' ≤ uint.nat d.Commit') ∧
    (∀ d, WalOpG.drop d ∈ (walSrvHist H).drop k →
      uint.nat (walLastHS ((walSrvHist H0).take k)).Commit' ≤ uint.nat d.Commit') := by
  have hp := scan_nz_prefix hpre
  have rows := fun o ho => scan_pin_ge hm (hos o ho) hk
  refine ⟨?_, fun d hd => rows _ hd, fun d hd => scan_drop_ge hm k (scan_drop_mem hp hk hd)⟩
  obtain ⟨i, -, he⟩ := scan_take_eq hp
  have hsub := walNz_prefix hk
  rw [he] at hsub
  have hle := scan_ge_of_nz (walCommitMono_take hm i) hsub
  have hw : walLastHS (walSrvHist H) = walLastHS ((walSrvHist H0).take i) := by
    rw [← walLastHS_walNz (walSrvHist H), he, walLastHS_walNz]
  have hmap : walLastHS (walSrvHist H) = walLastHS (H.map WalOpG.toM) :=
    walLastHS_map walEntUnwrap (H.map WalOpG.toM)
  rw [← hw, hmap] at hle
  rw [walLastHS_eq_foldl (H.map WalOpG.toM ++ os), List.foldl_append]
  rw [walLastHS_eq_foldl (H.map WalOpG.toM)] at hle
  exact scan_fold_ge _ os _ hle rows

/-- For a selected record already valid in the base, the index is exactly the
one certified by the base read. Later drops cannot lower this maximum. -/
theorem scan_base_bound {H H0 : List (WalOpG WalEnt)} {os : WalHist} {k : Nat}
    {m : SnapshotMetadataM} {al : Bool} {σ : StorContents}
    (hr : walRead ((walSrvHist H0).take k) = some σ)
    (hm : walCommitMono (walSrvHist H0)) (hpre : walNzH H <+: walNzH H0)
    (hos : ∀ o ∈ os, tornRowPin H H0 o)
    (hk : (walSrvHist H0).take k <+: walSrvHist H) (hklen : k ≤ (walSrvHist H0).length)
    (hs : walNewestPair (walValidSnaps (H.map WalOpG.toM ++ os) 0) = some (m.Index', m.Term'))
    (hl : WalOpG.snap m al ∈ walLive ((walSrvHist H0).take k))
    (hv : uint.nat m.Index' ≤ uint.nat (walLastHS ((walSrvHist H0).take k)).Commit') :
    uint.nat m.Index' = uint.nat σ.base.index' := by
  obtain ⟨hc, hdo, hdh⟩ := scan_commit_ge H0 H os k hm hpre hos hk
  have htake : (walSrvHist H).take k = (walSrvHist H0).take k := by
    obtain ⟨D,hd⟩ := hk
    rw [← hd]
    have hlen : ((walSrvHist H0).take k).length = k := by simp [Nat.min_eq_left hklen]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hb : (walSrvHist H0).take k ++ ((walSrvHist H).drop k ++ os) =
      (H.map WalOpG.toM ++ os).map (walOpMapE walEntUnwrap) := by
    rw [scan_srv_map H H0 os hos, ← List.append_assoc, ← htake, List.take_append_drop]
  apply scan_base_index_of_read (s := (m.Index', m.Term')) (T := (walSrvHist H).drop k ++ os)
    hr _ _ _ hl rfl hv
  · intro h hh
    exact (List.mem_append.1 hh).elim (hdh h) (hdo h)
  · rw [hb, walLastHS_map]; exact hc
  · rw [hb, walValidSnaps_map]; exact hs


variable {GF : BundledGFunctors}
section
variable [hG : HeapGS HasLC.hasLC GF]

/-- Convert the base read's own snapshot at its exact index, including an empty base. -/
theorem scan_base_sdk (sd Q : w64 → IProp GF) (B : WalHist) (σ : StorContents)
    (hr : walRead B = some σ) :
    walSnapDur sd σ ∗ □ (∀ j, sd j -∗ Q j) ⊢ SDK Q (uint.nat σ.base.index') := by
  iintro ⟨Hd, #Hconv⟩
  iunfold SDK
  rcases walRead_snapBase hr with ⟨-, hb⟩ | ⟨m, hm, hb⟩
  · ileft; ipureintro; rw [hb]; rfl
  iunfold walSnapDur at Hd
  icases Hd with (%hn | ⟨%m', %hm', #Hd⟩)
  · rw [hm] at hn; cases hn
  rw [hm] at hm'
  simp only [Option.some.injEq, SnapshotM.mk.injEq, true_and] at hm'
  subst m'
  iright; iexists m.Index'
  isplitr
  · ipureintro; rw [hb]
  imodintro; iapply Hconv $$ Hd

/-- A record in the certified tail has its own snapshot-hook certificate. -/
theorem scan_tail_sdk (cl : Cluster) (sd Q : w64 → IProp GF) (T : WalHist)
    (m : SnapshotMetadataM) (al : Bool) (hm : WalOpG.snap m al ∈ T) :
    walHistCerts cl sd T ∗ □ (∀ j, sd j -∗ Q j) ⊢ SDK Q (uint.nat m.Index') := by
  iintro ⟨#Ht, #Hconv⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hm
  iunfold walHistCerts at Ht
  ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hj $$ Ht
  iunfold walOpCert at Hv
  icases Hv with ⟨-, #Hd⟩
  iunfold SDK; iright; iexists m.Index'
  isplitr
  · ipureintro; rfl
  imodintro; iapply Hconv $$ Hd

end

variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]

/-- The scanned record is torn, in the certified suffix, or still live in the base.
In the last case the base read and its dangling certificates cover complementary indices. -/
theorem scan_at_cert (hG0 : HeapGS HasLC.hasLC GF) (cl : Cluster) (QF : GName → w64 → IProp GF)
    (H0 H : List (WalOpG WalEnt)) (os : WalHist) (s : w64 × w64)
    (hs : walNewestPair (walValidSnaps (H.map WalOpG.toM ++ os) 0) = some s)
    (hpre : walNzH H <+: walNzH H0) (hos : ∀ o ∈ os, tornRowPin H H0 o) :
    walPreCertsAt (hG := hG0) cl QF (walSrvHist H) H0 ⊢ ∃ γf, SDK (QF γf) (uint.nat s.1) := by
  iintro #Hrec
  iunfold walPreCertsAt at Hrec
  icases Hrec with ⟨%γf, %sl, %sd, %n, %t, #Hk, %hf, #Hconv, -⟩
  obtain ⟨hm, hnt, ht, hb, hsa⟩ := hf
  by_cases hz : uint.nat s.1 = 0
  · iexists γf; iunfold SDK; ileft; ipureintro; exact hz
  obtain ⟨m, al, hl, rfl⟩ := scan_live_record _ s hz hs
  have hle := scan_valid_le H0 H os _ hm hpre hos hs
  iunfold walHistCertsKQ at Hk
  icases Hk with ⟨%σ, %k, %hk, #Hd, #Htail, -, -, #Hq⟩
  obtain ⟨hkn, hbase⟩ := hk
  have hkt := Nat.le_trans hkn hnt
  have hr := hbase.2.1
  rw [List.take_take, Nat.min_eq_left hkt] at hr
  have hocc : WalOpG.snap m al ∈ walLive ((walSrvHist H0).take k) ∨
      WalOpG.snap m al ∈ ((walSrvHist H0).take t).drop k := by
    rcases walLive_snap_append_cases hl with hl | ho
    · have hl' : WalOpG.snap m al ∈ walLive (walSrvHist H) := by
        unfold walSrvHist
        rw [walLive_map]
        exact List.mem_map_of_mem (f := walOpMapE walEntUnwrap) hl
      exact scan_snap_occ hkn hnt ht hb hpre hsa hl' hle
    · exact Or.inr (mem_drop_of_le hkn (pin_interval_B' H0 H os hb hsa hm hpre hos m al ho hs))
  rcases hocc with hlb | htail
  · by_cases hv : uint.nat m.Index' ≤ uint.nat (walLastHS ((walSrvHist H0).take k)).Commit'
    · have hkb : (walSrvHist H0).take k <+: walSrvHist H := by
        apply List.IsPrefix.trans _ hb
        have h := List.take_prefix k ((walSrvHist H0).take n)
        rwa [List.take_take, Nat.min_eq_left hkn] at h
      have he := scan_base_bound hr hm hpre hos hkb (Nat.le_trans hkt ht) hs hlb hv
      iexists γf
      isimp only [he]
      iapply scan_base_sdk (hG := hG0) sd (QF γf) _ σ hr $$ [Hd Hconv]
      iframe Hd Hconv
    isimp only [List.take_take, Nat.min_eq_left hkt] at Hq
    iunfold walDangQF at Hq
    icases Hq $$ %m %al [] with ⟨-, %g, #HQ⟩
    · ipureintro; exact ⟨hlb, Nat.lt_of_not_ge hv⟩
    iexists g; iunfold SDK; iright; iexists m.Index'
    iframe HQ; ipureintro; rfl
  · iexists γf
    iapply scan_tail_sdk (hG := hG0) cl sd (QF γf) _ m al htail $$ [Htail Hconv]
    iframe Htail Hconv

/-- I-W. Discharge the torn pre-crash certificate using the generating heap's records. -/
theorem tornPreCert_law_holds [hG : HeapGS HasLC.hasLC GF] : tornPreCert.law (GF := GF) := by
  intro cl QF H0 d os l s hs _ hcut hl hpre hos
  rw [hl, hcut] at hs
  iunfold walPreCertsR
  iintro ⟨%L0, #Hrec⟩
  iapply scan_at_cert ⟨hG.goose_globalGS, L0⟩ cl QF H0 d.H os s hs hpre hos $$ Hrec

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-W. The files case at a kept base, possibly followed by an unsynced drop.
The old heap supplies the dangling records. The read at the actual commit
supplies the base snapshot. No all-commits read and no all-generations hook. -/
theorem walPreCertsR_files (cl : Cluster) (QF : GName → w64 → IProp GF)
    (sd : w64 → IProp GF) (γf : GName) (Y Hc : WalHist) (H0 : List (WalOpG WalEnt))
    (σ : StorContents) (hr : walRead Y = some σ) (hp : Y <+: Hc)
    (hpre : Y <+: walSrvHist H0) (hm : walCommitMono (walSrvHist H0))
    (hs : walSnapsAbove ((walSrvHist H0).drop Y.length) (walLastHS (walSrvHist H0)).Commit') :
    walDangR cl QF Y ∗ walSnapDur sd σ ∗ □ (∀ j, sd j -∗ QF γf j) ⊢
      walPreCertsR cl QF Hc H0 := by
  iintro ⟨#Hdg, #Hsd, #Hconv⟩
  iunfold walDangR at Hdg
  icases Hdg with ⟨%L0, #Hq⟩
  iunfold walPreCertsR
  iexists L0
  imodintro
  iunfold walPreCertsAt
  iexists γf, none, sd, Y.length, Y.length
  rw [← List.prefix_iff_eq_take.1 hpre]
  isplitl
  · iapply walHistCertsKQ_atEnd (hG := ⟨hG.goose_globalGS, L0⟩) cl sd QF Y σ hr $$ [Hsd Hq]
    iframe Hsd Hq
  isplitr
  · ipureintro; exact ⟨hm, Nat.le_refl _, hpre.length_le, hp, hs⟩
  iframe Hconv
  imodintro; iintro %γd %j %he; cases he

/-- I-W. At the synced mark or later, both outcomes of the optional restart drop
give the same certified base. The new generation supplies only the conversion. -/
theorem walPreCertsR_files_cut (cl : Cluster) (QF : GName → w64 → IProp GF)
    (sd : w64 → IProp GF) (sl : Option GName) (Y : WalHist) (H0 : List (WalOpG WalEnt))
    (dr : Bool) (j : Nat) (σ : StorContents) (hr : walRead Y = some σ)
    (hj : Y.length ≤ j) (hm : walCommitMono Y)
    (he : walSrvHist H0 = if dr then walRestartHist Y else Y) :
    walDangR cl QF Y ∗ walSnapDur sd σ ∗ walPreConvR sd sl QF ⊢
      walPreCertsR cl QF ((walSrvHist H0).take j) H0 := by
  have hp : Y <+: walSrvHist H0 := by
    rw [he]
    split
    · unfold walRestartHist
      split
      · exact List.prefix_append _ _
      · exact List.prefix_refl _
    · exact List.prefix_refl _
  have hcut : Y <+: (walSrvHist H0).take j := by
    apply List.prefix_iff_eq_take.2
    rw [List.take_take, Nat.min_eq_left hj]
    exact List.prefix_iff_eq_take.1 hp
  have hmo : walCommitMono (walSrvHist H0) := by
    rw [he]
    split
    · exact walCommitMono_restartHist hm
    · exact hm
  have hs : walSnapsAbove ((walSrvHist H0).drop Y.length) (walLastHS (walSrvHist H0)).Commit' := by
    intro m al h
    rw [he] at h
    split at h
    · unfold walRestartHist at h
      split at h <;> simp at h
    · simp at h
  iintro ⟨#Hdg, #Hsd, #Hcv⟩
  iunfold walPreConvR at Hcv
  icases Hcv with ⟨%γf, #Hconv, -, -⟩
  iapply walPreCertsR_files cl QF sd γf Y _ H0 σ hr hcut hp hmo hs
  iframe Hdg Hsd Hconv

section owner
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. (WI-2 (c), owner arm O; WAL lead 22's scratch, ported by lead 25) The scan record of the owner's history `Y` at
its crash, at the base `|Hs0|` (the history at rest): the store's certificates (`storeCertsR`'s parts), the at-rest
history's dangling records (`walDangQF`), at no location. -/
theorem walHistCertsKQ_owner (cl : Cluster) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF)
    (Hs0 Y : WalHist) (σ0 : StorContents) (hr : walRead Hs0 = some σ0) (hpre : Hs0 <+: Y)
    (hm : walCommitMono Y) :
    walSnapDur sd σ0 ∗ walHistCerts cl sd (Y.drop Hs0.length) ∗ walDangQF cl QF Hs0 ⊢
      walHistCertsKQ cl none sd QF Y Hs0.length := by
  have htk : Y.take Hs0.length = Hs0 := (List.prefix_iff_eq_take.1 hpre).symm
  have hlen : Hs0.length ≤ Y.length := hpre.length_le
  iintro ⟨#Hsd, #Htl, #Hq⟩
  iunfold walHistCertsKQ
  iexists σ0, Hs0.length
  rw [htk]
  iframe Hsd Htl Hq
  isplitr
  · ipureintro
    refine ⟨Nat.le_refl _, hlen, hr, ?_⟩
    intro j hj1 hj2
    have h1 := walCommitMono_take_le (walCommitMono_take hm j) (j := Hs0.length)
      (by simp only [List.length_take]; omega)
    rw [List.take_take, Nat.min_eq_left hj1, htk] at h1
    exact h1
  isplitr
  · iunfold walDanglingValid
    iunfold walDangQF at Hq
    imodintro
    iintro %m %al %hm
    icases Hq $$ %m %al %hm with ⟨#Hv, -⟩
    iframe Hv
    iintro %γd %h; cases h
  · iunfold walRecvSaved
    imodintro
    iintro %p %m %al %j %h %γd %e; cases e

/-- I-W. (WI-2 (c), owner arm O) **The owner's crash certifies the history it wrote** (`walPreCertsR` at the history
`H0` the crash records, `walSrvHist H0` the store's history), at the current generation: base `|Hs0|`, scan mark `|Hs0|`,
the whole history certified (`t = |H0|`, nothing above), for any next at-rest history `(walSrvHist H0).take j` at or past
`Hs0`. The at-rest history's dangling records come from an earlier generation (`walDangR`, transported: it reads only the
global part). -/
theorem walPreCertsR_owner (cl : Cluster) (QF : GName → w64 → IProp GF) (sd : w64 → IProp GF)
    (sl : Option GName) (Hs0 : WalHist) (H0 : List (WalOpG WalEnt)) (j : Nat)
    (hpre : Hs0 <+: walSrvHist H0) (hm : walCommitMono (walSrvHist H0)) (hj : Hs0.length ≤ j) :
    walDangR cl QF Hs0 ∗ storeCertsR cl sd Hs0 (walSrvHist H0) ∗ walPreConvR sd sl QF ⊢
      walPreCertsR cl QF ((walSrvHist H0).take j) H0 := by
  iintro ⟨#Hdg, #Hcs, #Hcv⟩
  ihave #Hq := walDangR_here cl QF Hs0 $$ Hdg
  iunfold storeCertsR at Hcs
  icases Hcs with ⟨%σ0, %hr, #Hsd, #Htl⟩
  iunfold walPreConvR at Hcv
  icases Hcv with ⟨%γf, #Hconv, -, -⟩
  have htk : (walSrvHist H0).take Hs0.length = Hs0 := (List.prefix_iff_eq_take.1 hpre).symm
  have hlen : Hs0.length ≤ (walSrvHist H0).length := hpre.length_le
  iunfold walPreCertsR
  iexists hG.goose_localGS
  imodintro
  iunfold walPreCertsAt
  iexists γf, none, sd, Hs0.length, (walSrvHist H0).length
  rw [List.take_length]
  isplitl
  · iapply walHistCertsKQ_owner cl sd QF Hs0 _ σ0 hr hpre hm
    iframe Hsd Htl Hq
  isplitr
  · ipureintro
    refine ⟨hm, hlen, Nat.le_refl _, ?_, ?_⟩
    · rw [htk]
      have h2 : Hs0 = ((walSrvHist H0).take j).take Hs0.length := by
        rw [List.take_take, Nat.min_eq_left hj, htk]
      rw [h2]; exact List.take_prefix _ _
    · intro m al h; simp at h
  iframe Hconv
  imodintro; iintro %γd %j' %he; cases he

end owner

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
