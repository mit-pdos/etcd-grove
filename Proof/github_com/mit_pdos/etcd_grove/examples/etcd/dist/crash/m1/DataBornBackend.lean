/- I-B, I-F, I-L. Open the backend of a first-start born store. The open commits
the caller's update. The sync branch and the existing-name branch then enter
running with the same snapshot handle and the same live backend token. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpenGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSync
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The empty database represents the empty prefix of the cluster membership. -/
private theorem empty_db_conf (cl : Cluster) (cs : ConfStateM) (h : v3ConfStateIs ∅ cs) :
    confStateIs cs (bootPfx cl 0) := by
  obtain ⟨ms, hm, -, hv, hl, ho, hn, ha⟩ := h
  have he : ms = [] := by
    cases ms with
    | nil => rfl
    | cons m ms =>
      have h := (hm _ _).mpr ⟨m, List.mem_cons_self, rfl, rfl⟩
      simp at h
  subst he
  simp only [List.filter_nil, List.map_nil] at hv hl
  unfold confStateIs bootPfx Membership.simple
  have hE : ([] : List w64) ≡ₚ GMap.elements (∅ : GSet w64) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_nil (GMap.NoDup_elements _)).2 ?_
    intro k
    rw [GMap.elem_of_elements]
    simp only [List.not_mem_nil, false_iff]
    exact GMap.not_elem_of_empty k
  simp only [List.take_zero, GMap.listToSet]
  exact ⟨hv.trans hE, by rw [ho]; exact hE, hl.trans hE, by rw [hn]; exact hE, ha⟩

private theorem empty_dsKB (γ : ServerRaftNames) (r : Option Nat) :
    ⊢ srvRaftLogInv (GF := GF) γ ={⊤}=∗ □ dsKB γ.raft r ∅ ∅ := by
  iintro #Hlog
  ihave %hb := srvRaftLogInv_bootLen_pos γ $$ Hlog
  ihave #Hcl : isCommittedLogLb (GF := GF) γ.raft.cl [] $$ []
  · iapply isCommittedLogLb_nil (GF := GF) γ.raft.cl
  imod srv_confAt_simple (GF := GF) γ [] 0 (by simp) ⊤ CoPset.subseteq_top CoPset.subseteq_top $$ [Hlog Hcl] with #Hconf
  · iframe Hlog Hcl
  imodintro
  iintro !>
  ihave #Hdb : dbCert (GF := GF) γ.raft r ∅ $$ []
  · iunfold dbCert
    isplitr
    · iright; ipureintro; exact (preCreateB_window ⟨bootStageB_empty, Or.inl rfl⟩).1
    isplitr
    · iexists Membership.simple γ.raft.cfg
      rw [metaIdx_empty]
      isplitr; · iExactEq Hconf; rfl
      iunfold confRowW
      iright; iright; ipureintro; exact ⟨hb, empty_db_conf γ.raft.cl⟩
    iunfold dsRt
    ileft; ipureintro; exact metaIdx_empty
  iunfold dsKB
  iexists []
  isplitr; · iExactEq Hcl; rfl
  iframe Hdb
  isplitr
  · ipureintro
    have hi := Perennial.EtcdGrove.Skel.Model.bootStage_img [] bootStage_dataOf_empty
    exact ⟨hi, hi, Nat.le_refl _⟩
  iintro %h; exact absurd rfl h

/-- Return the actual lower bound from the cap update to the backend sync. -/
private theorem syncCap (c : DataNU) (γf γb : GName) (r : Option Nat) :
    ⊢ backend.kbSyncI (GF := GF) (kbStageB c γf γb r) (fun D => monoNatLbOwn γf (uint.nat (metaIdx D))) := by
  iunfold backend.kbSyncI
  iintro !> %Dl %Dn HK
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hI, -, #Hn, -⟩
  imod (mono_nat_own_update (GF := GF) (γ := γf) (uint.nat (metaIdx Dn)) hI.2.2) $$ Hf with ⟨Hf, #Hlb⟩
  imodintro
  isplitl
  · iunfold kbStageB
    iexists n
    iframe Ha
    isplitr [Hf]
    · iunfold dsKBP
      iexists C
      iframe Hc
      isplitr; · ipureintro; exact ⟨hI.2.1, hI.2.1, Nat.le_refl _⟩
      isplitl; iexact Hn; isplitl; iexact Hn
      iintro %h; exact absurd rfl h
    · isplitr; · ipureintro; exact fun h => ⟨(hpre h).2, (hpre h).2⟩
      iexact Hf
  · iintro !>; iexact Hlb

private theorem splitOpen (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino) (Pr : BNames → GMap GoString BktData → IProp GF)
    (Hk : BNames → Data → IProp GF) :
    newPostKM γ P W Pk (bootLeft N) b D t Pr Hk ⊢ newPostKM γ P W Pk (bootLeftW N) b D t Pr Hk ∗ bOpen γ 1 := by
  unfold newPostKM
  iintro ⟨H1, H2, HK, Hr⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hw, Ho⟩
  iframe H1 H2 Hr Ho
  iunfold bootLeftW
  iexact Hw

/-- A crash-mode backend's stop channels hold its inode tag (`bootstrapBackend.lean`'s `isStopChansM_tagIno`). -/
private theorem bornTag (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Ino) (Pr : GMap GoString BktData → IProp GF) :
    isStopChansM (GF := GF) γ P W Pk b t Pr ⊢ tagIno γ.db t := by
  unfold isStopChansM isStopChansAtM bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

end facts

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Borrow the database name and inspect the client update. Abort that inspection
so the open itself can commit the update. -/
private theorem bornEntry [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (R : Roots) (q : Qp)
    (p : Option Nat) (odb : Option backend.Data) (Q : DA → Unit → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let au := osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗
      ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
      (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB;
    ⊢ notCrashed (GF := GF) -∗ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) -∗ ghostVar g.γpv (1 : Qp).half (p, odb) -∗
      Robust.dataPin g.γR R -∗ osCallPerm (L := atCtxD L) (callKey R c.dd) q -∗ au ={⊤}=∗
      notCrashed ∗ ghostVar g.γpv (1 : Qp).half (p, odb) ∗ au ∗
      ∃ (js : Ino) (hs : NamesH) (D : Data),
        ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          (hs.cur !! go!"db" = none ↔ odb = none) ∧ (odb = some D ∨ (odb = none ∧ D = ∅)) ∧ preCreateB D⌝ ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        osCallPerm (L := atCtxD L) (callKey R (config.snapDirOf c.dd)) q ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  letI : GooseLocalGS GF := atCtxD L
  iintro Hnc #Hs Hv Hpc #HpR Hq Hau
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  ihave Hacc := osAUncX_unfold _ _ _ dataMB $$ Hau
  unfold osAUncXPre
  imod (fupd_mask_subseteq dataMB_sub) with Hmc
  imod Hacc $$ Hnc with ⟨%d0, ⟨Hα, %hpre⟩, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hd0
  subst d0
  icases Hcl with ⟨Hab, -⟩
  imod Hab $$ [Hα] with Hau
  · try simp only
    isplitl [Hα]; · iexact Hα
    ipureintro; exact hpre
  imod Hmc with -
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  icases restCB_lend c eqD (n < 3) n (rmLiveB γf WLb) L g.γR g.γM d R q $$ [Hc HpR Hq]
    with ⟨%js, %hs, ⟨%hen, %hck, %hname⟩, #HpJ, Hc1, Hq, Hc⟩
  · iframe Hc HpR Hq
  imod ghostVar_update_halves (BornPh.rest (some (js, hs, hs)) none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc HK Hst] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest (some (js, hs, hs)) none)
    iframe Hv'
    isplitl [Htr]; · simp only [BornPh.inst]; iexact Htr
    isimp only [dataBodyB]
    iframe Hc HK Hst
    iexists w0
    iframe HB0
    ipureintro; exact hn
  ihave Hq := osCallPerm_congr q hck.symm $$ Hq
  imodintro
  iframe Hnc Hpc Hau
  iexists js, hs, d.db.getD ∅
  iframe HpJ Hc1 Hq Hv
  ipureintro
  refine ⟨hen, hname, ?_, ?_⟩
  · cases d.db <;> simp
  · have hp : bkPreImageU (d.db.getD ∅) := by
      cases he : d.db with
      | none => exact Or.inl rfl
      | some D => exact hpre D (Or.inl he)
    exact ⟨bkPreImageU_metaIdx hp, hp⟩


end lemmas

section frames
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

private theorem syncFrames (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (γc γb : GName) (r : Option Nat) (gic gout γo : GName) (J : Ino) (A : IProp GF)
    (hfs : ∃ cf, theFs GF = some cf) :
    ⊢ bootSyncLaw (openSeedMd c γc γb r (kbStageIC c γb) (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γo)
      (fun y => iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J)))
      (fun y => iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))) := by
  obtain ⟨⟨S, ok, has, ne⟩, hcf⟩ := hfs
  simp only [bootSyncLaw, openSeedMd, hcf, onFs_some hcf]
  letI := S; letI := ok; letI := has
  iintro %y ⟨HA, Hn⟩
  imod nameAtFQJ_syncLaw (GF := GF) _ _ _ _ $$ Hn with ⟨%n, Hlb, Hw⟩
  imodintro
  iexists n
  iframe Hlb
  iintro Hc
  iframe HA
  iapply Hw $$ Hc

private theorem takeFrame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (J : Ino)
    (A : IProp GF) (b : Bool) (odb : Option Data) (hb : b = true → odb ≠ none)
    (y : Option (Nat × Nat × Ino) × Ino) :
    bootQoS b (fun y => iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J)))
      (fun y => iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))) y ⊢
    A ∗ (onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J) ∨
      (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J))) := by
  cases b <;> simp only [bootQoS, Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨HA, Hn⟩; iframe HA; ileft; iexact Hn
  iintro ⟨HA, Hn⟩; iframe HA; iright; iframe Hn; ipureintro; exact hb rfl

end frames
section caller
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. First start with the born store's live backend and link certificate. -/
theorem dataU.bootstrapBackend_holdsB
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.specFirstExist (GF := GF) true)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.bootstrapBackend.spec (FDB c img eqD p L WLb) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  intro γd ss Q Lk γr k0 Ir
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, Hlc, Hst, Hsn, #Hcert, #Hl, HLB, HIr, Hau⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv, %pv, -, Hpc⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', %hw0⟩, #HB0, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  icases (osCallPerm_halves (callKey R c.dd) q).1 $$ Hq with ⟨Hq, Hq2⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨-, %hfs, %hfit⟩, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R $$ HpR' HpR
  subst R'
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  iunfold openLinkB at Hl
  icases Hl with ⟨%hf, #Hlog, #Hlb, #Hlk⟩
  -- (I-L; D67 lead 17) The open's names: the caller's, with the member's storage registry. Neither `srvPr`,
  -- `srvRaftLogInv`, `srvRLogLb` nor `bootLinkCert` reads `reg`, so the caller's resources are at both.
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hf' : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 := hf
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hlog' := eHlog $$ Hlog
  have eHlb : srvRLogLb (GF := GF) γr.raft [] ⊢ srvRLogLb (GF := GF) γr'.raft [] := BIBase.Entails.rfl
  ihave #Hlb' := eHlb $$ Hlb
  have eHlk : bootLinkCert (GF := GF) Lk γr k0 ⊢ bootLinkCert (GF := GF) Lk γr' k0 := BIBase.Entails.rfl
  ihave #Hlk' := eHlk $$ Hlk
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornEntry c img eqD L g γd γf (WLb γf) R q.half r odb Q
    $$ Hnc Hs Hv Hpc HpR Hq Hau with ⟨Hnc, Hpc, Hau, %js, %hs, %D0, ⟨%hfile, %hname, %hdata, %hpre⟩, #HpS, Hdbc, Hcp, Hv⟩
  -- At an absent name the first open installs the empty boot image.
  imod empty_dsKB γr'.raft r $$ Hlog' with #Hempty
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out : Data → IProp GF := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  let md := openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo
  let A := iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let Qo := fun y : Option (Nat × Nat × Ino) × Ino =>
    iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs := fun y : Option (Nat × Nat × Ino) × Ino =>
    iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R js q.half hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  ihave Hdirs : dataHalfKA (GF := GF) cfg.DataDir' $$ []
  · unfold dataHalfKA
    rw [onFs_eq]
    iexists R, js
    iframe Hos Hsi Hab HpS
    ipureintro; exact hlen
  have hQu : ∀ _ : Option (Nat × Nat × Ino) × Ino,
      ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ((∃ d, Q d ()) ∨ ⌜false = true ∧ odb ≠ none⌝) ⊢ A := by
    intro _
    iintro ⟨Hv, Hp, (HQ | %hx)⟩
    · dsimp only [A]; iframe Hv Hp HQ
    · cases hx.1
  -- Register the open with the extra credit earned by the backend call.
  ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => A) Qo P W Pk md) $$ [Hv Hpc Ho Hlc Hcap Hau]
  · iintro Hpre Hlc1
    ihave Hupd := bornOpenGlue_holds cfg c img eqD L g γd γf (WLb γf) js hs r odb D0 γo γc Out
      gic gout false Q hdata (fun _ => A) hQu $$ [Hv Hpc Ho Hlc Hlc1 Hcap Hau]
    · iframe Hs Hv Hpc Ho Hcap
      isplitl [Hlc Hlc1]
      · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
      isplitr
      · iintro !> %hn
        have he : D0 = ∅ := by
          rcases hdata with h | h
          · rw [hn] at h; cases h
          exact h.2
        rw [he, ← hf'.1]
        iexact Hempty
      ileft; isplitr; · ipureintro; exact hpre
      iExactEq Hau; rfl
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave #Hst := kbStageB_stepI (GF := GF) c γc g.γb r
    ihave #Hsy := syncCap (GF := GF) c γc g.γb r
    dsimp only [md, openSeedMd]
    iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl (fun _ => A)
      (fun _ => A) Qo (fun _ => .rfl) (fun _ => .rfl) (fun _ => iprop(True))
    iframe Hn0 Hst Hsy Hgic Hgout Hupd
  have hp0 := bootKB_P Classical.ofNonempty null γd (storage.openLimit cfg) hcfg.2.1 hcfg.2.2.1
  obtain ⟨_, hci, hh, hwf, hlim, _⟩ := hp0
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  ihave #Hlaw := openCertB_bootOpenLawL c L γd γf γc g r (kbStageIC c g.γb) Out gic gout γo cfg
    (bootP (storage.openLimit cfg)) γr' k0 Lk Ir BQ D0 ⟨hci, hh, hwf, hlim, hpre.2, hf'⟩ hg
    $$ Hcert Hpin Hlog' Hlb' [] Hlk'
  · iintro !> %γB %a %b %hab -
    imodintro; itrivial
  have eLaw : bootOpenLaw c.cl (bootP (storage.openLimit cfg)) (openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo)
      D0 Lk Ir BQ (fun γ => srvPr (GF := GF) γr' k0 γ.ph.ls) (fun _ => True) ⊢
    bootOpenLaw c.cl (bootP (storage.openLimit cfg)) (openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo)
      D0 Lk Ir BQ (fun γ => srvPr (GF := GF) γr k0 γ.ph.ls) (fun _ => True) := BIBase.Entails.rfl
  ihave #Hlaw := eLaw $$ Hlaw
  ihave #Hsync := syncFrames cfg c γc g.γb r gic gout γo js A ⟨cf, hcf⟩
  have hS := hspec cfg p.N c.cl Lk Ir BQ (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True)
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md D0 (fun _ => A) Qo Qs (odb ≠ none) hlen hcfg hwb hdbo bootQMono_true
    (bornExistHalf hEx cfg js hs odb D0 hname hdata)
  isimp only [hcl] at Htp
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx Hnew HLB HIr] as %bkl %err Hr
  · iframe Hfg HLB HIr HFx Hnew
    try iframe #
    try (isplitr; · ipureintro; exact hpre.2)
    try (iintro %_; itrivial)
  icases Hr with (%he | ⟨%he, %bk, %γA, %cil, %d, %D, %i0, %Hk, Hbk, %hpp, -, Hrows, Hnew, Hwb, HrunCredit⟩)
  · iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iright; ipureintro; exact he.1
  obtain ⟨hsn, hD, -, hprior⟩ := hpp
  iintro Hnc
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ Hbk with #Hbk
  iunfold bootBackendRows at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %hbe, H14, H15, Hpath, H17⟩
  isimp only [storage.openOutM, md, openSeedMd] at Hpath
  icases Hpath with ⟨#Hci, ⟨%oc, Hq⟩, -, HinoP⟩
  icases takeFrame cfg js A bk.beExist' odb hprior (oc, i0) $$ Hq with ⟨⟨Hv, Hpc, HQ⟩, Hname⟩
  isimp only [BQ, Out] at Hci
  let Pk := batchLockInv γA (metaTMR c.cl γA.ph d.γB d.P (Ir d.γB))
  let Pr := srvPr (GF := GF) γr k0 γA.ph.ls
  isimp only [md, openSeedMd, BModeF.at, BMode.tagOf] at Hnew
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnk, Hck⟩
  ihave Hck : dghostVar (GF := GF) γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) $$ [Hck]
  · rw [claimOfP_none (bootBackendData_claim0 hD)]; iexact Hck
  icases splitOpen _ _ _ _ _ _ _ _ _ _ $$ Hnk with ⟨Hnk, Hopen⟩
  iunfold newPostKM at Hnk
  icases Hnk with ⟨#HBS, #HSC, Hnk⟩
  ihave #Htag := bornTag d.γB d.P _ _ d.be (some i0) Pr $$ HSC
  ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) d.γB $$ []
  · iunfold runHBAt
    iexists d.P, mvcc.api.mvccW d.gx, Pk, gic, gout, Hk d.γB, Pr
    isplitr
    · iExactEq Hci; rfl
    iexact Htag
  -- The existing-file branch uses the prior-file witness to justify skipping sync.
  imod bornROpen_runName c img eqD L g γd γf (WLb γf) js i0 γo γc r odb D0
    d.γB (config.snapDirOf cfg.DataDir') htrans hpre.2 $$ Hs Hv Hpc Hrun HrunCredit [Hname] Hnc
      with ⟨Hnc, Hn, -, #HsiO, #Hk, Hvw⟩
  · iExactEq Hname; rfl
  ihave #HB := isBackendS_isBackend d.γB d.P _ _ _ _ d.be Pr $$ HBS
  ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hn HinoP]
  · iframe HinoP; iExactEq Hn; rfl
  imodintro
  iframe Hnc
  iapply HΦ
  ileft
  iframe HQ
  isplitr; · ipureintro; exact he
  isplitr
  · iunfold isDataStoreOB
    iexists γf, g
    iframe Hpin Hs HsiO
    ipureintro; exact hg
  isplitl [Hq2]
  · iunfold snapUB
    iexists γf, g, w0
    iframe Hpin HB0
    isplitr; · ipureintro; exact ⟨hg, hw0⟩
    iunfold snapHB
    iexists R, q.half
    iframe HpR Hq2 Hss
  iunfold backendB
  iexists γf, g, (γo, i0, r, γc), d.γB, d.be, d.P, mvcc.api.mvccW d.gx, Pk, gic, gout, Hk d.γB, Pr
  have hzero : uint.nat (metaIdx D0) = 0 := by rw [preCreateB_metaIdx hpre]; rfl
  isimp only [hzero] at Hvw
  iframe Hpin Hs Hvw Hk Hci
  isplitr; · ipureintro; exact hg
  -- Close owns the sole open token. Finalize keeps the lock predicates and hook.
  isplitl [Hopen]
  · iunfold bkCloseB
    iexists bk, d.P, mvcc.api.mvccW d.gx, Pk, Pr, d.be, some i0
    iframe Hbk HB HSC Hopen
    ipureintro; exact hbe.1
  iunfold backendRowsB
  rw [hcl]
  iexists bk, γA, cil, d, D, gic, gout, γo, Hk d.γB
  iframe Hbk Hck Hdirs
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsn, hD⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17 Hbp]
  · iunfold bootBackendRows
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17
    isplitr; · ipureintro; exact hbe
    isplitr; · iExactEq Hci; rfl
    iexists js; iexact Hbp
  isimp only [Bool.false_eq_true, ↓reduceIte]
  iframe Hwb
  iunfold newPostKM
  iframe HBS HSC Hnk

end caller
end Perennial.EtcdGrove.etcd_dist.Skel
