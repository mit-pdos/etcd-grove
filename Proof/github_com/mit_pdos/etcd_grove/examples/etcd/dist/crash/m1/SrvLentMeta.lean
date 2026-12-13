/- I-L, I-B. Membership and stored raft-term rows of the batch commit.
The bootstrap walk may expose any prefix of the voter list. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentICB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestConf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

open go_etcd_io.raft.v3

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B. The bucket after a partial bootstrap contains precisely the voters
already saved. The in-memory cluster is initialized from the whole boot log. -/
theorem restModel_conf_take (ps : List w64) (boot : List EntryM) (j : Nat)
    (hps : srvBootLogOk ps boot) (hnd : ps.Nodup) (hurl : bootURLsOk boot)
    (hbcc : ∀ e ∈ boot, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (D : Data) (hD : memBktOf D =
      memBktOf (restModel (W64 0) boot ((boot.take j).map EntryModel.ofM)).bk) :
    ∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple (GMap.listToSet (ps.take j))) := by
  have hids := bootSaved_ids (ps.take j) (boot.take j) (srvBootLogOk_take ps boot j hps)
  have hn := hnd.sublist (List.take_sublist j ps)
  have h0 : bootInv ps [] (restBoot boot) := by
    refine ⟨memOk_memBoot ps boot hbcc, fun k v => ?_, ?_⟩
    · simp [memBktOf, restBoot, restBootBk, GMap.lookup_insert_eq_iff, bootSaved]
    · simp [restBoot, restBootBk, GMap.lookup_insert_eq_iff]
  have hall : ∀ e ∈ boot.take j, e.Type' = W32 1 ∧ 0 < uint.Z e.Index' ∧
      ∃ cc, ccDecodeV1 e.Data' = some cc ∧ ccAddOk (GMap.listToSet ps) cc := by
    intro e he
    have he : e ∈ boot := List.mem_of_mem_take he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, -, hkk⟩ := hps
    obtain ⟨-, hix, hty, cc, hd, -, -⟩ := hkk k _ (List.getElem?_eq_getElem hk)
    exact ⟨hty, by rw [hix]; omega, cc, hd, hbcc _ he cc hd⟩
  have h1 := boot_fold ps [] (boot.take j) _ h0 hall (by simpa [hids] using hn)
    (by simpa using bootURLsOk_take boot j hurl)
  simp only [List.nil_append] at h1
  obtain ⟨-, hb, -⟩ := h1
  simp only [restModel, List.foldl_map] at hD
  refine confState_of_memVoters (ps.take j) hn _ ?_ ?_ D hD
  · intro k v hk
    obtain ⟨mm, hmm, rfl, rfl⟩ := (hb k v).1 hk
    refine ⟨mm, rfl, rfl, ?_, ?_⟩
    · rw [← hids]; exact List.mem_map.2 ⟨mm, hmm, rfl⟩
    · obtain ⟨e, he, hmm'⟩ := List.mem_filterMap.1 hmm
      obtain ⟨cc, hd, rfl⟩ := Option.map_eq_some_iff.1 hmm'
      exact (hbcc e (List.mem_of_mem_take he) cc hd).2.2.2
  · intro id hid
    rw [← hids] at hid
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hid
    exact ⟨_, (hb _ _).2 ⟨mm, hmm, rfl, rfl⟩⟩

/-- I-L. Agreement on all three hook keys recovers the lock's complete stored
row at the observed data, including whether the tag came from the opener. -/
theorem obsInX_metaRk (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ⊢
      obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗
        ⌜metaIs S (metaIdx S, metaTermOf S)⌝ ∗
        metaRkOk cl π (metaIdx S, metaTermOf S) (metaRaftTermOf S) := by
  iintro Ho
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, HQ⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hm : metaIs S mm := metaIs_of_hkData hP heq.symm Hm
  have hi : metaIdx S = mm.1 := metaIdx_of_metaIs hm
  have ht : metaTermOf S = mm.2 := metaTermOf_of_metaIs hm
  isplitl
  · iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr HQ
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck
      isplitr
      · ipureintro; exact Hm
      iexact Hrk
    · iunfold hkOwn; iexact Hh
  rw [hi, ht, ← metaRaftTermOf_of_hkData hP heq]
  iframe Hrk
  ipureintro; exact hm

/-- I-B. Read the membership bucket of an arbitrary committed prefix. For a
short prefix the boot voters come from the same cluster's committed boot log. -/
theorem srv_confFromMembers (γ : ServerRaftNames) (A : List EntryModel) (D : Data) (i : w64)
    (hi : uint.nat i = A.length)
    (hD : memBktOf D = memBktOf (restModel (W64 0) γ.raft.boot A).bk)
    (E : CoPset) (hC : ↑srvConfN ⊆ E) (hR : ↑srvRaftN ⊆ E) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ A ⊢
      |={E}=> ∃ m : Membership, confAt γ.raft.cl (uint.nat i) m ∗ confRowW γ.raft.cl i D m := by
  letI := srvStor (GF := GF) γ.raft
  have hL : ↑srvLogN ⊆ E := fun p hp => hR p (srvLogN_sub p hp)
  have hE : ↑srvClusterN ⊆ E := fun p hp => hR p (srvClusterN_sub p hp)
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, %hpre, #Hb, %Hvs0⟩
  have hvs : _ ∧ _ := ⟨Hvs0.2.1, Hvs0.2.2.1⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hcluster, -, -, -, -, -, -, -, %Hbl, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix γ _ A $$ [Hb HA]
  · iframe Hb HA
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, %Hidx⟩
  have hlen : uint.nat i ≤ (srvLE γ A).length := by simp [srvLE, hpre, hi]
  imod srv_confAt_simple γ (srvLE γ A) (uint.nat i) hlen E hC hL $$ [Hinv Hl] with #Hc
  · iframe Hinv Hl
  imod srv_committed_ccBoot γ (srvLE γ A) E hL $$ [Hinv Hl] with %Hcc
  · iframe Hinv Hl
  iunfold srvRLogLb at Hb
  icases Hb with ⟨#Hlb, -⟩
  have Hbo := hvs.2
  have Hids : BootIds γ.raft.vs (srvLE γ (γ.raft.boot.map EntryModel.ofM)) := by
    obtain ⟨hl, -, hk⟩ := Hbo
    refine ⟨by simp [srvLE, hpre, hl], fun k e hb => ?_⟩
    simp only [srvLE, hpre, List.nil_append, List.map_map, List.getElem?_map] at hb
    cases hk' : γ.raft.boot[k]? with
    | none => rw [hk'] at hb; simp at hb
    | some e0 =>
      rw [hk'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨-, -, -, m, hm, -, hp⟩ := hk k e0 hk'
      exact ⟨m, hm, hp⟩
  imod bootVoters_ids γ.raft.cl srvClusterN E γ.raft.vs _ hE Hids (by simp [srvLE, hpre, Hbl])
    $$ Hcluster Hlb with %Hv
  imodintro
  iexists Membership.simple γ.raft.cfg
  iframe Hc
  iunfold confRowW
  by_cases hboot : γ.raft.boot.length ≤ A.length
  case neg =>
    iright; iright; ipureintro
    refine ⟨by rw [Hbl, hi]; omega, ?_⟩
    have ha : (γ.raft.boot.take A.length).map EntryModel.ofM = A := by
      rw [List.map_take]
      rcases Hpfx with h | ⟨tail, ht⟩
      · have hl := h.length_le
        simp only [List.length_map] at hl
        omega
      · rw [← ht]; simp
    unfold bootPfx
    rw [Hv, hi]
    exact restModel_conf_take γ.raft.vs γ.raft.boot A.length hvs.2 hvs.1 Hurl Hbcc0 D (by rw [ha]; exact hD)
  ileft; ipureintro
  -- the log is the bootstrap log and the rest `R`
  obtain ⟨R, hR⟩ : (γ.raft.boot.map EntryModel.ofM) <+: A := by
    rcases Hpfx with h | h
    · exact h
    · have hl := h.length_le
      simp only [List.length_map] at hl
      have : A = γ.raft.boot.map EntryModel.ofM :=
        h.eq_of_length (by simp only [List.length_map]; omega)
      rw [this]; exact List.prefix_refl _
  -- a committed entry's conf change is `ccApplyOk`'s
  have hcfg : γ.raft.cfg = GMap.listToSet γ.raft.vs := rfl
  have hmem : ∀ m ∈ A, m.typ = W32 1 → ccWideOk γ.raft.cfg m.data := fun m hm ht =>
    Hcc m.toLE (by simp only [srvLE, hpre, List.nil_append]; exact List.mem_map_of_mem hm) ht
  have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γ.raft.vs) cc :=
    -- (route B) the boot policy's, `srvClusterOk`'s boot fact
    fun e he cc hd => Hbcc0 e he cc hd
  have hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet γ.raft.vs) cc := by
    intro e he hne cc hd
    have hin : e ∈ A := by rw [← hR]; exact List.mem_append_right _ he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
    obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
    rcases hty with h0 | ⟨h1, -⟩
    · exact absurd h0 hne
    · exact hmem e hin h1 cc hd
  have h2 := memVoters_boot γ.raft.vs γ.raft.boot hvs.2 hvs.1 Hurl hbcc
  have h3 := fold_memVoters γ.raft.vs (W64 0) R _ h2 hcc
  have hfold : restModel (W64 0) γ.raft.boot (γ.raft.boot.map EntryModel.ofM ++ R) =
      R.foldl (fun r m => restEntry (W64 0) m r)
        (γ.raft.boot.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) (restBoot γ.raft.boot)) := by
    simp [restModel, List.foldl_append, List.foldl_map]
  obtain ⟨-, hf, hc, -⟩ := h3
  rw [← hfold] at hf hc
  exact confState_of_memVoters γ.raft.vs hvs.1 _ hf hc D (by rw [hR]; exact hD)

/-- I-L. Either form of the hook pins the log prefix at the observed index. -/
theorem srvHk_logAt (γr : ReadNames) (k0 n0 : Nat) (P : BParams)
    (S : Data) (hz : γr.raft.ai0 = W64 0) :
    srvHk (GF := GF) γr k0 n0 P S ⊢
      ∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜uint.nat (metaIdx S) = A.length⌝ := by
  unfold srvHk ilCert
  iintro (⟨%A, #HA, %h⟩ | ⟨%A, #HA, %h⟩)
  · iexists A; iframe HA; ipureintro
    have hl := h.1
    change uint.Z (metaIdx S) = uint.Z γr.raft.ai0 + A.length at hl
    rw [hz, show uint.Z (W64 0) = 0 from rfl] at hl
    have he : (uint.nat (metaIdx S) : Int) = uint.Z (metaIdx S) := by simp [uint.nat]
    omega
  · iexists A; iframe HA; ipureintro
    exact h.2.1.trans h.1.symm

/-- I-L, I-B. Produce the membership row at commit from the actual saved
rest buckets, even when the members bucket has not yet been created. -/
theorem srvHk_conf (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true) (hc0 : γr.kv.c0 = W64 0)
    (γB : BNames) (path : GoString) (hn : γB.db.ns = dbNs path) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvHk γr k0 n0 P S ⊢
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> ∃ m : Membership,
        confAt γr.raft.raft.cl (uint.nat (metaIdx S)) m ∗ confRowW γr.raft.raft.cl (metaIdx S) S m := by
  iintro ⟨#HL, #Hk⟩
  ihave %hf := srvRaftLogInv_fresh γr.raft $$ HL
  have hz : γr.raft.ai0 = W64 0 := by rw [hf]
  have hpre : γr.raft.pre = [] := by rw [hf]
  icases srvHk_logAt γr k0 n0 P S hz $$ Hk with ⟨%A, #HA, %hi⟩
  ihave %hr := srvHk_rest_saved γr k0 n0 P S A hp hz hi $$ [$Hk $HA]
  ihave %hb := restModelAt_bk_inv γr k0 A (by rw [hc0, hz]; simp) $$ [$HL $HA]
  have hd : memBktOf S = memBktOf (restModel (W64 0) γr.raft.raft.boot A).bk := by
    rcases hr with ⟨⟨f, -, he⟩, -⟩ | ⟨rfl, -, -, hw⟩
    · unfold memBktOf
      rw [he go!"members" (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide),
        restLeasesWith_lookup_other _ _ _ _ (by decide), hb, hpre, List.nil_append, hc0]
    · rcases hw go!"members" (by simp [mvcc.restBuckets]) with he | he | he <;>
        unfold memBktOf <;> rw [he] <;>
        simp [bootRestView, authBucketsAfter, restModel, restBoot, restBootBk, GMap.lookup_insert_eq_iff]
  have mask (s : String) (hd : s ≠ "etcdBackendDb") (hc : s ≠ "backend") :
      (↑(nroot .@ s) : CoPset) ⊆ (⊤ \ ↑γB.db.ns) \ ↑cmtN := by
    rw [hn]
    have h1 : (↑(nroot .@ s) : CoPset) ## ↑(dbNs path) :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot hd)
    have h2 : (↑(nroot .@ s) : CoPset) ## ↑cmtN :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot hc)
    intro q hq
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
      ⟨CoPset.mem_full, fun hh => h1 q ⟨hq, hh⟩⟩, fun hh => h2 q ⟨hq, hh⟩⟩
  iapply (srv_confFromMembers γr.raft A S (metaIdx S) hi hd _
    (mask "server_conf" (by decide) (by decide)) (mask "raft_commit" (by decide) (by decide)))
  iframe HL HA

/-- I-L. A change outside both tagged fields preserves the provenance of an
opening certificate. The third disjunct remains at the very same index. -/
theorem dsRt_move (cl : Cluster) (r : Option Nat) (D S : Data)
    (hi : metaIdx S = metaIdx D) (hr : metaRaftTermOf S = metaRaftTermOf D) :
    dsRt (GF := GF) cl r D ⊢ dsRt cl r S := by
  unfold dsRt
  rw [hr, hi]

/-- I-L. The actual three-key save equations preserve the opening certificate
when no tag is written. On a new tag the committed-at-term proof of the
writer suffices, with no need for provenance from a rename. -/
theorem dsRt_after_save (cl : Cluster) (π : ApplyPhys) (r : Option Nat) (D S : Data)
    (mm : MetaCI) (k tm rt : w64) (hd : metaIs D mm)
    (hm : metaIs S (metaAfterSave mm k tm))
    (hr : metaRaftTermOf S = rtAfterSave (metaRaftTermOf D) k rt)
    (hb : k ≠ W64 0 → rt = W64 0 → k = π.m0.1 ∧ mm.1 = k) :
    dsRt (GF := GF) cl r D ∗ (⌜k = W64 0 ∨ rt = W64 0⌝ ∨ srvRtCert cl k rt) ⊢
      dsRt cl r S := by
  have hi : metaIdx S = (metaAfterSave mm k tm).1 := metaIdx_of_metaIs hm
  rw [metaAfterSave_fst] at hi
  iintro ⟨#HD, #Hw⟩
  by_cases h : k = W64 0 ∨ rt = W64 0
  · have he : metaIdx S = metaIdx D := by
      rw [hi, metaIdx_of_metaIs hd]
      split
      · rfl
      · next hk => exact (hb hk (h.resolve_left hk)).2.symm
    iapply (dsRt_move cl r D S he (by rw [hr, rtAfterSave, ite_eq_left h]))
    iexact HD
  · rw [ite_eq_right (fun hk => h (Or.inl hk))] at hi
    rw [rtAfterSave, ite_eq_right h] at hr
    icases Hw with (%hz | #Hrt)
    · exact absurd hz h
    iunfold dsRt
    iright; ileft; iexists rt
    rw [hi]
    iframe Hrt
    ipureintro; exact ⟨fun hz => h (Or.inr hz), hr⟩

/-- I-L. The actual commit observation either inherits the opening row or
identifies the precise fresh tag whose committed-at-term witness is needed.
The opener can be at any provenance, which is preserved on the first arm. -/
theorem obsInX_dsRt_cases (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (D S : Data) (X : VData)
    (r : Option Nat) (hi : metaIdx D = π.m0.1) (hr : metaRaftTermOf D = π.rk0) :
    obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗ dsRt cl r D ⊢
      obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗
        (dsRt cl r S ∨ ∃ rt : w64, ⌜rt ≠ W64 0 ∧ metaRaftTermOf S = some (metaIdx S, rt)⌝ ∗
          (srvRtCert cl (metaIdx S) rt -∗ dsRt cl none S)) := by
  iintro ⟨Ho, #HD⟩
  icases obsInX_metaRk cl γ π γB P hP W Ir Q S X $$ Ho with ⟨Ho, -, #Hrk⟩
  iframe Ho
  by_cases he : metaIdx S = metaIdx D ∧ metaRaftTermOf S = metaRaftTermOf D
  · ileft; iapply (dsRt_move cl r D S he.1 he.2); iexact HD
  iunfold metaRkOk at Hrk
  icases Hrk with ⟨-, (%hop | ⟨%rt, %hw, -⟩)⟩
  · exact absurd ⟨hop.1.trans hi.symm, hop.2.trans hr.symm⟩ he
  iright; iexists rt
  isplitr
  · ipureintro; exact ⟨hw.2, hw.1⟩
  iintro #Hrt
  iunfold dsRt
  iright; ileft; iexists rt
  iframe Hrt
  ipureintro; exact ⟨hw.2, hw.1⟩

end law
end Skel
end etcd_dist
end EtcdGrove
end Perennial
