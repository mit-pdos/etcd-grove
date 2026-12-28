module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshWalkRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandoverSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshCommit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthKitPr

@[expose] public section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
theorem cmtK_sync_updateWH (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)]
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (tx db : Loc) (nm : DBNames) (C D : Data) (q : Qp) (E : CoPset) (hE : (↑cmtN : CoPset) ⊆ E) (R Q : IProp GF)
    (hupd : ⊢ KB D D -∗ R ={E \ ↑cmtN}=∗ KB D D ∗ Q) :
    ⊢ cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk -∗ bOpen γ q -∗ ownDBN db γ.db nm C -∗
        ownWTx tx nm D D -∗ notCrashed -∗ R ={E}=∗
      bOpen γ q ∗ ownDBN db γ.db nm C ∗ ownWTx tx nm D D ∗ notCrashed ∗ Q := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [ownWTx, ownWTxG, txLive, onFs_none hfs]
    iintro - - - ⟨%G, H, -⟩
    iexfalso; iexact H
  · simp only [ownWTx, ownWTxG]
    iintro #Hinv Ho Hown ⟨%G, Hl, #Hw⟩ Hnc HR
    icases ownDBN_open db γ.db nm C $$ Hown with ⟨%gd, %hgd, Hgc, Hs, Hback⟩
    obtain ⟨hgn, -, -⟩ := hgd
    subst hgn
    imod cmtK_sync_update nex hfs γ P W Pk Pkh Pr Hk i0 gd KB hKBt IC Out gic gout γt tx D D G q E hE R Q hupd
      $$ [$Hinv $Ho $Hgc $Hl $HR $Hnc] with ⟨Ho, Hgc, Hl, Hnc, HQ⟩
    imodintro
    iframe Hnc Ho HQ
    isplitl [Hback Hgc Hs]
    · iapply Hback $$ Hgc Hs
    iexists G; iframe Hl Hw
end proof
end backend
end EtcdGrove
end Perennial

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section freshInit
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem freshProtect_map (γr : ReadNames) (k0 : Nat) (ls lw gr : GName) (v v' : Data)
    (h : restImgI γr k0 [] v → restImgI γr k0 [] v') :
    freshRestProtect (GF := GF) γr k0 ls lw gr v ⊢ freshRestProtect γr k0 ls lw gr v' := by
  unfold freshRestProtect
  iintro (Hc | ⟨#Hhot,(%hI | Hpub)⟩)
  · ileft; iexact Hc
  · iright; iframe Hhot; ileft; ipureintro; exact h hI
  iright; iframe Hhot; iright; iexact Hpub

theorem freshRestPr_rbUpdS_bootWin (γr : ReadNames) (k0 : Nat) (γls lw gr : GName) (S : GoString → Prop)
    (r r' : GMap GoString backend.BktData) (hS : S go!"auth")
    (hauth : ((r.lookup go!"auth").getD ∅).lookup schema.authRevisionKey = none)
    (hwin : ∀ n ∈ mvcc.restBuckets, S n → bootBkOk n (r'.lookup n)) :
    ⊢ backend.rbUpdS (GF := GF) (freshRestPr γr k0 γls lw gr) S r r' := by
  have HU := srvPr_rbUpdS_bootWin (GF := GF) γr k0 γls S r r' hS hauth hwin
  unfold backend.rbUpdS at HU ⊢
  unfold freshRestPr
  iintro %v0 %v1 %h0 %h1 %hoff ⟨HP,Hg⟩
  imod HU $$ %v0 %v1 %h0 %h1 %hoff HP with HP
  imodintro; iframe HP
  iapply freshProtect_map γr k0 γls lw gr v0 v1 (by
    intro hI
    have h3 := hI.2.1.2.2.1
    simp only [authDataOf] at h3
    rw [h0 _ hS, hauth] at h3
    cases h3) $$ Hg

theorem freshRestPr_rbUpdS_alarm (γr : ReadNames) (k0 : Nat) (γls lw gr : GName) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (hS : S go!"alarm") :
    ⊢ backend.rbUpdS (GF := GF) (freshRestPr γr k0 γls lw gr) S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) := by
  have HU := srvPr_rbUpdS_alarm (GF := GF) γr k0 γls S r hS
  unfold backend.rbUpdS at HU ⊢
  unfold freshRestPr
  iintro %v0 %v1 %h0 %h1 %hoff ⟨HP,Hg⟩
  imod HU $$ %v0 %v1 %h0 %h1 %hoff HP with HP
  imodintro; iframe HP
  iapply freshProtect_map γr k0 γls lw gr v0 v1 (by
    intro hI
    have hv1 : v1.lookup go!"alarm" = some ((v0.lookup go!"alarm").getD ∅) := by
      rw [h1 _ hS, GMap.lookup_insert, h0 _ hS]
    have hsame : ∀ n, v1.lookup n = v0.lookup n ∨ n = go!"alarm" := by
      intro n
      by_cases hn : n = go!"alarm"
      · exact Or.inr hn
      · by_cases hs : S n
        · left; rw [h1 n hs, h0 n hs, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
        · exact Or.inl (hoff n hs)
    have hv0 : v1.lookup go!"alarm" = v0.lookup go!"alarm" := by
      have h := bkRestAtNALk_alarm hI.1
      rw [hv1]; cases e : v0.lookup go!"alarm" with
      | none => rw [e] at h; cases h
      | some b => rfl
    have heq : v1 = v0 := by
      apply GMap.ext
      intro n
      rcases hsame n with h|h
      · exact h
      · subst n; exact hv0
    rw [heq]; exact hI) $$ Hg

private theorem fresh_crAuth [HasExt reflectExt] {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v : GMap GoString backend.BktData}
    (hv : restImgI γr k0 A v) : restImgI γr k0 A (authReal.crAuth v) := by
  have hl : crKeep v (authReal.crAuth v) := by
    have hm : ∀ i, i < 3 → authReal.crNames.getD i [] ∈ authReal.authBktL := by
      intro i hi
      rcases i with _ | _ | _ | i
      · simp [authReal.crNames, authReal.authBktL, authReal.authBI_name]
      · simp [authReal.crNames, authReal.authBktL, authReal.authUsersBI_name]
      · simp [authReal.crNames, authReal.authBktL, authReal.authRolesBI_name]
      · omega
    show crKeep v (authReal.rbCr (authReal.rbCr (authReal.rbCr v (authReal.crNames.getD 0 []))
      (authReal.crNames.getD 1 [])) (authReal.crNames.getD 2 []))
    exact crKeep_rbCr (hm 2 (by omega)) (crKeep_rbCr (hm 1 (by omega)) (crKeep_rbCr (hm 0 (by omega))
      (fun n => Or.inl rfl)))
  have hgd : ∀ n, ((authReal.crAuth v).lookup n).getD ∅ = (v.lookup n).getD ∅ := by
    intro n; rcases hl n with h | ⟨-, h0, h1⟩
    · rw [h]
    · rw [h0, h1]; rfl
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hv
  refine ⟨⟨f, hf, fun n hn hna => ?_⟩, ?_⟩
  · rcases hl n with h | ⟨hn', -, -⟩
    · rw [h]; exact hD n hn hna
    · exfalso; apply hna
      simp only [authReal.authBktL, List.mem_cons, List.not_mem_nil, _root_.or_false] at hn'
      simp only [auth.authBkts]; rcases hn' with rfl | rfl | rfl <;> simp
  · have hdo : authDataOf (authReal.crAuth v) = authDataOf v := by
      unfold authDataOf; rw [hgd, hgd, hgd]
    unfold authBucketsAt at ha ⊢
    rw [hdo]; exact ha

private theorem fresh_saveRev1 [HasExt reflectExt] {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v : GMap GoString backend.BktData}
    {st : auth.AuthState} {x : w64} (hst : authReal.authAt st (backend.bktOf v go!"auth")) (h0 : st.revision = 0)
    (hx : uint.nat x = 1) (hv : restImgI γr k0 A v) :
    restImgI γr k0 A (authReal.rbWr v (authReal.authWrRb (.saveRev x))) := by
  have h1 : uint.nat (schema.revisionOf ⟨backend.bktOf v go!"auth", ∅, ∅⟩) = 0 := hst.2.1.trans h0
  have hx1 : x = W64 1 := by word
  subst hx1
  obtain ⟨-, ha⟩ := hv
  exfalso
  have hpos : 1 ≤ (srvImgModelOn γr A).2.2.2.2.revision :=
    kvRaftOfOn_rev_pos _ _ _ A rfl
  have hlt := ha.2
  have hr : (backend.bktOf v go!"auth").lookup schema.authRevisionKey =
      some (u64Be (W64 (srvImgModelOn γr A).2.2.2.2.revision)) := ha.1.2.2.1
  have hdec : schema.revisionOf ⟨backend.bktOf v go!"auth", ∅, ∅⟩ =
      W64 (srvImgModelOn γr A).2.2.2.2.revision := by
    unfold schema.revisionOf; simp only [hr, beToU64_u64Be]
  rw [hdec] at h1
  word

theorem freshRestPr_authKitWin [HasExt reflectExt] (γr : ReadNames) (k0 : Nat) (γls lw gr : GName) :
    ⊢ authKitWin (GF := GF) (freshRestPr γr k0 γls lw gr) := by
  unfold freshRestPr
  iunfold authKitWin
  isplitr
  · iunfold authReal.crRight
    iintro !> %v0 ⟨HP,Hg⟩
    iunfold srvPr at HP
    icases HP with ⟨%A, Hlb, Hls, %hA⟩
    imodintro
    isplitl [Hlb Hls]
    · iunfold srvPr
      iexists A
      iframe Hlb Hls
      ipureintro
      exact restImg_crAuth hA
    iapply freshProtect_map γr k0 γls lw gr v0 _ (fun h => fresh_crAuth h) $$ Hg
  iunfold saveRight
  iintro !> %st %x %h0 %hx
  iunfold authReal.RbA_Pr
  iintro %v0 %hst ⟨HP,Hg⟩
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  isplitl [Hlb Hls]
  · iunfold srvPr
    iexists A
    iframe Hlb Hls
    ipureintro
    exact restImg_saveRev1 hst h0 hx hA
  iapply freshProtect_map γr k0 γls lw gr v0 _ (fun h => fresh_saveRev1 hst h0 hx h) $$ Hg

theorem freshRest_activate_actual (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (P : BParams) (S : Data)
    (hp : ∀ n ∈ mvcc.restBuckets, P.RB n = true)
    (hpre : γr.raft.pre = []) (hrest : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → S.lookup n = restBootBk.lookup n)
    (hauth : authBucketsAt (auth.bump auth.bootState) S) :
    freshRestCold (GF := GF) g ∗ freshRestPr γr k0 ls lw g (rbData P S) ==∗
    freshRestHot g ∗ freshRestPr γr k0 ls lw g (rbData P S) := by
  have he : ∀ n ∈ mvcc.restBuckets, (rbData P S).lookup n = S.lookup n := by
    intro n hn; rw [rbData_lookup, hp n hn, ite_eq_left rfl]
  have hI : restImgI γr k0 [] (rbData P S) := by
    constructor
    · rw [hpre, List.nil_append]
      refine ⟨id, ⟨leaseTTLsGeReq_nil _, leaseTTLsMt_nil _ _⟩, ?_⟩
      intro n hn hna
      rw [show (kvLeases γr.kv []).ids = [] from rfl, apply.restLeasesWith_nil]
      change (rbData P S).lookup n = restBootBk.lookup n
      exact (he n hn).trans (hrest n hn hna)
    · have ha : authDataOf (rbData P S) = authDataOf S := by
        unfold authDataOf; rw [he go!"auth" (by decide), he go!"authUsers" (by decide), he go!"authRoles" (by decide)]
      simp only [authBucketsAt, srvImgModelOn, hpre, List.nil_append, ha]
      exact hauth
  unfold freshRestPr freshRestProtect freshRestCold freshRestHot
  iintro ⟨H1,Hpr,(H2 | ⟨#Hhot,-⟩)⟩
  · imod dghostVar_update_halves true g false false $$ H1 H2 with ⟨H1,-⟩
    imod dghostVar_persist g _ _ $$ H1 with #Hhot
    imodintro; iframe Hpr
    isplitr; · iexact Hhot
    iright; iframe Hhot; ileft; ipureintro
    exact hI
  · ihave %hf := dghostVar_agree g false _ true _ $$ H1 Hhot
    cases hf

end freshInit

section narrowSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem fresh_narrow_synced (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc ρ gr : GName) (g : DataGB) (u : Nat)
    (rp : GName × Ino × Option Nat × GName) (γA : ApplyNames) (π : ApplyPhys) (qG : Qp)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (tx db : Loc) (nm : DBNames) (D : backend.Data) (γk : KVNames)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hmeta : ∃ m, metaIs D m)
    (hrest : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → D.lookup n = restBootBk.lookup n)
    (hauth : authBucketsAt (auth.bump auth.bootState) D) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u rp false (some ρ)) -∗
      monoNatLbOwn g.γb 2 -∗ freshRestHot gr -∗
      cmtInvKcH γB P W Pk Pkh Pr (freshPendingKB gr c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ ownDBN db γB.db nm D -∗ ownWTx tx nm D D -∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u rp false (some ρ)) ∗ bOpen γB q ∗
      notCrashed (hC := (atCtxD L).goose_crashGS) ∗ ownDBN db γB.db nm D ∗ ownWTx tx nm D D ∗ bootClosed g.γb := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hlb2 #Hhot #Hci Ho Hnc Hdb Htx #Hi
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hge := monoNatLbOwn_valid g.γb _ n 2 $$ Hbit Hlb2
  rcases Nat.lt_or_ge n 3 with hlt | hge3
  · obtain rfl : n = 2 := by omega
    isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
    icases Hbody with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk', %γl, %γh, %γc', %nl, %hf,
      #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpin, #Hps, Htok, Htk, Hc1, Hc2, Hc3,
      Hlend, Hfr, Hroot, Hpv2⟩, Hsn, Hfl⟩
    isimp only [runFileB] at Hpin
    icases Hpin with ⟨Hlive, HpinR⟩
    imod backend.cmtK_sync_updateWH γB P W Pk Pkh i0 (freshPendingKB gr c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk Pr tx db nm D D q
        (⊤ \ ↑dataBN) hsubCmt
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ srvRLogLb ⟨c.γ, [], W64 0⟩ [] ∗ freshRestHot gr)
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 3 ∗ bootClosed g.γb)
        (by
          iintro HK ⟨Hlive, Hbit, #Hi, #Hhot⟩
          iunfold freshPendingKB at HK
          icases writer_current ρ iprop(pendingGuard γA π qG ∗ freshKBStage gr c γc g.γb r D D)
            $$ [$Hlive $HK] with ⟨Hlive, HG, HK⟩
          ihave HK := freshKBStage_forget gr c γc g.γb r D D $$ HK
          imod kbStageB.start_image c γc g.γb r D γk hfresh hpin hmeta hrest hauth $$ Hi HK with ⟨HK, #Himg⟩
          imod kbStageB_narrow c γc g.γb r D D $$ Hbit HK Himg Himg with ⟨Hbit, HK, #Hcl⟩
          imodintro
          isplitl [HG HK]
          · iunfold freshPendingKB; iright; iframe HG
            iapply freshKBStage_hot gr c γc g.γb r D D $$ [$Hhot $HK]
          iframe Hlive Hbit Hcl)
        $$ Hci Ho Hdb Htx Hnc [Hlive Hbit] with ⟨Ho, Hdb, Htx, Hnc, Hlive, Hbit, #Hcl⟩
    · iframe Hlive Hbit Hi Hhot
    ihave Hpf3 : preFinB g.γpf g.γb 3 $$ [Hpf]
    · iunfold preFinB at Hpf
      icases Hpf with (Ht | %h2)
      · iunfold preFinB; ileft; iexact Ht
      · exact absurd h2 (by omega)
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf3 Hv2 Htr Hcd Htd Hcm Hmr Hsc Hdbn Hlive HpinR Htok Htk Hc1 Hc2 Hc3
        Hlend Hfr Hroot Hpv2 Hsn Hfl] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists 3
      iframe Hbit Hpf3
      iexists (BornPh.running none none u rp false (some ρ))
      isimp only [bornModeB, BornPh.mode, dataBodyB]
      iframe Hv2 Htr Hsn Hfl
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, js, i0', hd, hm, hs, γt', γk', γl, γh, γc', nl
      iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by decide⟩
      isimp only [runFileB]; iframe Hlive HpinR
    imodintro
    iframe Hv Ho Hnc Hdb Htx Hcl
  · ihave #Hlb : monoNatLbOwn g.γb n $$ [Hbit]
    · iapply monoNatLbOwn_get g.γb (1 : Qp).half n $$ Hbit
    ihave #Hcl : bootClosed g.γb $$ []
    · iunfold bootClosed; iapply monoNatLbOwn_le 3 hge3 $$ Hlb
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf Hv2 Htr Hbody] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists n
      iframe Hbit Hpf
      iexists (BornPh.running none none u rp false (some ρ))
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hv Ho Hnc Hdb Htx Hcl

theorem fresh_alarm_obs (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (g : DataGB)
    (x : GName × Ino × Option Nat × GName) (ρ : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (d : mvcc.KBReal) (cl : Cluster) (lw gr : GName) (γA : ApplyNames) (Ir Pkh : IProp GF) (γr : ReadNames) (k0 : Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF)
    (q : Qp) (γa : auth.AuthNames) (stl : Loc) (RD : IProp GF)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γr.kv) (hpre : γr.raft.pre = [])
    (hci : ciKeys d.P) (hp : ∀ n ∈ mvcc.restBuckets, d.P.RB n = true) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) -∗ monoNatLbOwn g.γb 2 -∗
      cmtInvKcH d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True)))) Pkh (freshRestPr γr k0 γA.ph.ls lw gr)
        (freshPendingKB gr c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
        (pendingOut ρ x.2.2.2) gic gout γt Hk -∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] -∗
      authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗ freshRestCold gr -∗
      rbCell true d.γB mvcc.leaseName restBootBk -∗
      alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True)))) (freshRestPr γr k0 γA.ph.ls lw gr) d.be q
        (fun n => kitSet (.on γa) n ∧ n ≠ mvcc.leaseName) restBootBk
        iprop(authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗
          ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗ bootClosed g.γb ∗ freshRestHot gr ∗
          rbCell true d.γB mvcc.leaseName restBootBk) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HDS Hv #Hlb2 #Hci #HL Hauth Hcold Hlease
  iunfold alarmSyncObs
  iintro Hrb
  iunfold batchSyncObs
  iintro %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc
  have hread := batchGhostAt_read_boot_freshRt true L γa stl d RD st cl lw γA Ir hci hp
  simp only [↓reduceIte] at hread
  imod hread $$ Hg HPk Hauth [Hrb Hlease] with
    ⟨Hg, HPk, Hauth, Hrb, %h⟩
  · iframe Hrb Hlease
  icases Hrb with ⟨Hrb, Hlease⟩
  obtain ⟨hm, hr, ha⟩ := h
  imod freshRest_activate_actual γr k0 γA.ph.ls lw gr d.P st.S hp hpre hr ha
    $$ [$Hcold $HPr] with ⟨#Hhot,HPr⟩
  iunfold batchPhys at Hph
  icases Hph with ⟨%hk, Htxf, Hpend, Hdel, Hwb, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
  have hSC : st.S = st.C := hfin.2
  rw [hSC] at hm hr ha
  isimp only [hSC] at Hwtx
  imod fresh_narrow_synced c img eqD L γd γf x.2.2.2 ρ gr g 0 x γA γA.ph (1 : Qp).half.half WLb
      d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True))))
      Pkh x.2.1 x.2.2.1 gic gout γt Hk (freshRestPr γr k0 γA.ph.ls lw gr) q st.tx db st.nm st.C γr.kv hfresh hpin hm hr ha
      $$ HDS Hv Hlb2 Hhot Hci Ho Hnc Hdb Hwtx HL with ⟨Hv, Ho, Hnc, Hdb, Hwtx, #Hcl⟩
  imodintro
  iframe Hg HW HPk HPr Ho Hnc Hrb Hauth Hv Hcl Hhot Hlease
  iunfold batchPhys
  iexists hk
  iframe Htxf Hpend Hdel Hwb Hhkf Hhk Hdb Htxdb Hmu
  rw [hSC]
  iexact Hwtx

end narrowSel

section selectedFresh
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
open Classical

private theorem fresh_body_transport (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (i0 : Fs.Ino) (KB KB' : Data → Data → IProp GF) (γt : GName) (Last : Data → IProp GF) :
    cmtBodyLast γ P W Pk KB γt Last -∗
    □ (∀ Dl Dn, KB Dl Dn -∗ KB' Dl Dn) -∗ cmtBodyLast γ P W Pk KB' γt Last := by
  unfold cmtBodyLast
  iintro (⟨%Dc,%Dl,%i,Hq,Hkeep,HK,Hlast,Hfk,Hregs,Hrec⟩ | Hsw | ⟨Hstop,Hds,H⟩) #Hto
  · ileft; iexists Dc, Dl, i; iframe Hq Hkeep Hlast Hfk Hregs Hrec
    iapply Hto $$ %Dl %Dc HK
  · iright; ileft
    icases cmtSwapL_kb γ P W Pk KB Last $$ Hsw with ⟨%Dl, %Dn, HK, Hback⟩
    iapply Hback
    iapply Hto $$ %Dl %Dn HK
  iright; iright; iframe Hstop Hds
  icases H with (⟨%Dl,%Dn,%i,Hq,Hkeep,HK,Hrec⟩ | ⟨%Dn,Hr,H⟩)
  · ileft; iexists Dl, Dn, i; iframe Hq Hkeep Hrec
    iapply Hto $$ %Dl %Dn HK
  iright; iexists Dn; iframe Hr
  icases H with (⟨%Dl,%i,Hq,Hfile,HK⟩ | Ht)
  · ileft; iexists Dl, i; iframe Hq Hfile
    iapply Hto $$ %Dl %Dn HK
  iright; iexact Ht

private theorem fresh_cmt_transport (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : Data → IProp GF) (i0 : Fs.Ino) (KB KB' IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName) (Hk : Data → IProp GF) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk -∗
    □ (∀ Dl Dn, KB Dl Dn -∗ KB' Dl Dn) -∗ □ (∀ Dl Dn, KB' Dl Dn -∗ KB Dl Dn) -∗
    cmtInvKcH γ P W Pk Pkh Pr KB' IC Out gic gout γt Hk := by
  unfold cmtInvKcH cmtInvLastR
  iintro ⟨#H1,#H2,#Hg,#Hs,#Hgo,#Hso,%Last,%ht,#Hl,#Hi⟩ #Hto #Hfrom
  iframe Hg Hs Hgo Hso
  isplitr
  · iunfold kbStepI at H1
    iunfold kbStepI
    iintro !> %Dl %Dn %S HK #HC
    ihave HK := Hfrom $$ %Dl %Dn HK
    imod H1 $$ %Dl %Dn %S HK HC with HK
    imodintro
    iapply Hto $$ %(if S = Dn then Dl else Dn) %S HK
  isplitr
  · iunfold kbSyncI at H2
    iunfold kbSyncI
    iintro !> %Dl %Dn HK
    ihave HK := Hfrom $$ %Dl %Dn HK
    imod H2 $$ %Dl %Dn HK with ⟨HK,Ho⟩
    imodintro; iframe Ho
    iapply Hto $$ %Dn %Dn HK
  iexists Last
  isplitr; · ipureintro; exact ht
  isplitr
  · iunfold cmtLastLawRLC at Hl
    iunfold cmtLastLawRLC
    iintro !> %Dl %Dn %S %X Hlc HK Hlast Ho Hr #Hh
    ihave HK := Hfrom $$ %Dl %Dn HK
    imod Hl $$ %Dl %Dn %S %X Hlc HK Hlast Ho Hr Hh with ⟨HK,Hlast,Ho,Hr⟩
    imodintro; iframe Hlast Ho Hr
    iapply Hto $$ %(if S = Dn then Dl else Dn) %S HK
  iapply inv_iff $$ Hi
  inext; imodintro
  isplit
  · iintro (H | H)
    · ileft; iapply fresh_body_transport γ P W Pk i0 KB KB' γt Last $$ H Hto
    iright; iexact H
  · iintro (H | H)
    · ileft; iapply fresh_body_transport γ P W Pk i0 KB' KB γt Last $$ H Hfrom
    iright; iexact H

theorem fresh_selected_writer (c : DataNU) (γc γb ρ gr : GName) (r : Option Nat) (γA : ApplyNames)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : Data → IProp GF) (i0 : Fs.Ino)
    (IC : Data → Data → IProp GF) (gic gout γo : GName) (Hk : Data → IProp GF) :
    freshRestHot gr ∗ cmtInvKcH γB P W Pk Pkh Pr
      (freshPendingKB gr c γc γb ρ r γA γA.ph (1 : Qp).half.half) IC (pendingOut ρ γc) gic gout γo Hk ⊢
    selectedWriterB c γb (γo, i0, r, γc) γB ρ γA := by
  iintro ⟨#Hhot,#Hci⟩
  iunfold selectedWriterB
  iexists P, W, Pk, Pkh, Pr, IC, Hk, gic, gout
  ihave #Hto : iprop(□ ∀ (Dl Dn : Data),
      freshPendingKB gr c γc γb ρ r γA γA.ph (1 : Qp).half.half Dl Dn -∗
      pendingKB c γc γb ρ r γA γA.ph (1 : Qp).half.half Dl Dn) $$ []
  · unfold freshPendingKB pendingKB
    iintro !> %Dl %Dn (Ht | ⟨HG,HK⟩)
    · ileft; iexact Ht
    iright; iframe HG
    iapply freshKBStage_forget gr c γc γb r Dl Dn $$ HK
  ihave #Hfrom : iprop(□ ∀ (Dl Dn : Data),
      pendingKB c γc γb ρ r γA γA.ph (1 : Qp).half.half Dl Dn -∗
      freshPendingKB gr c γc γb ρ r γA γA.ph (1 : Qp).half.half Dl Dn) $$ []
  · unfold freshPendingKB pendingKB
    iintro !> %Dl %Dn (Ht | ⟨HG,HK⟩)
    · ileft; iexact Ht
    iright; iframe HG
    iapply freshKBStage_hot gr c γc γb r Dl Dn $$ [$Hhot $HK]
  iapply fresh_cmt_transport γB P W Pk Pkh Pr i0
    (freshPendingKB gr c γc γb ρ r γA γA.ph (1 : Qp).half.half)
    (pendingKB c γc γb ρ r γA γA.ph (1 : Qp).half.half)
    IC (pendingOut ρ γc) gic gout γo Hk $$ Hci Hto Hfrom

end selectedFresh
end Perennial.EtcdGrove.etcd_dist.Skel
