/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Selected-owner fresh `bootstrapBackend` on `DataBorn`** (`DataBornBackendSel.lean`,
twin of `DataBornBackend.lean` using `pendingMd` / `selectedWriterB` / `selectedRunCode` /
`bootstrapBackend.specFirstExistSel`):
* `openCertB_bootOpenLawSel`: lifts the existing untouched `openCertB` (`DataBornFreshUI.lean`) to
  `bootOpenLawRP` for `pendingMd` via `srvFloor_open` + `cmtLastLawR_stage` + `writer_pending_commit`
  using `kbIcMR`'s `∃ path, γB.db.ns = dbNs path` guard (zero change to `openCertB`, zero new premise).
* `backendRowsBSel` & `backendBSel`: selected-owner twins of `backendRowsB` / `backendB` carrying
  `bootBackendRowsQ ... (1/4)`, `BornPh.running none none 0 x false (some ρ)`, and `pendingKB` at
  `(γA, γA.ph, 1/4)`, directly exposing `selectedWriterB` and `selectedRunCode` at the actual `γA`.
* `dataU.bootstrapBackend_holdsB_Sel`: fresh selected-owner `bootstrapBackend` triple at `£ 3`
  (unchanged), using `bornOpenGlue_sel (isRestart := false)`, `bornROpen_swap0`, and
  `bornROpen_runName_fresh_sel`, producing `backendBSel`.
* `backendBSel_selectedRunCode`: projects `backendBSel` to `selectedWriterB` and `selectedRunCode` at `γA`
  (ready for `FreshShareSel.dataBorn_finalize_stage_sel`, `FreshShareSel.dataBorn_narrow_sel`, and
  `DataBornSel.selectedWriterB_sync` at the first live snapshot replacement).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpenGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSync
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshShareSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenGate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshRtMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistSelDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)

/-! ### Part 1: Lifting untouched `openCertB` to `bootOpenLawRP` for `pendingMd` -/

section openCertSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **Selected-owner fresh opener's certificate** (fresh twin of `OpenCertRestart.openCertBRSel`,
beside untouched `openCertB` in `DataBornFreshUI.lean`): asks only for the live-commit `liveStageR` obligation
at `srvHk` (discharging `hooksOk` via `hooksOk_server_futR` + `bootLinkCert`, `applyRetired` via
`writer_pending_commit` + `kbIcMR`'s `∃ path, γB.db.ns = dbNs path`, and `srvHkRowProp` via
`srvHkRowProp_openSeed` at `Hk := openSeedHk`). -/
def openCertBSel (c : DataNU) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (γf : GName) (g : DataGB)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data),
    bornPinD γd γf -∗ ⌜gnAtB g γf⌝ -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    srvRLogLb (GF := GF) γr.raft [] -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
    bootLinkCert Lk γr k0 ={⊤}=∗
    □ (∀ γB : BNames,
      ⌜∃ path : GoString, γB.db.ns = dbNs path⌝ -∗
      liveStageR c g.γb γB P W
        (openSeedPk c.cl γA π0 P Ir Q γB)
        (openSeedPr γr k0 π0 γB)
        (srvHk γr k0 (uint.nat π0.m0.1) P)))

instance openCertBSel_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (openCertBSel (G := G) c L γd) := by
  unfold openCertBSel; infer_instance

end openCertSel

/-! ### Part 2: Selected-owner fresh backend handles (`backendRowsBSel`, `backendBSel`) -/

/-! ### Part 3: Local entry, sync-frame, and `dataU.bootstrapBackend_holdsB_Sel` -/

section helpersSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem bornEntrySel [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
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
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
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
    isplitl [Htr]; · simp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst]; iexact Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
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

private theorem empty_db_confSel (cl : Cluster) (cs : ConfStateM) (h : v3ConfStateIs ∅ cs) :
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

private theorem empty_dsKBSel [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (L : GooseLocalGS GF) (γ : ServerRaftNames) (r : Option Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ srvRaftLogInv (GF := GF) γ ={⊤}=∗ □ dsKB γ.raft r ∅ ∅ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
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
      iright; iright; ipureintro; exact ⟨hb, empty_db_confSel γ.raft.cl⟩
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

private theorem syncFramesSel [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (γc γb ρ0 : GName) (r : Option Nat) (γ0 : ApplyNames) (π0 : ApplyPhys) (q : Qp)
    (gic gout γo : GName) (J : Ino) (A : IProp GF)
    (hfs : ∃ cf, theFs GF = some cf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ bootSyncLaw (pendingMd c γc γb ρ0 r γ0 π0 q gic gout γo)
      (fun y => iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J)))
      (fun y => iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨S, ok, has, ne⟩, hcf⟩ := hfs
  simp only [bootSyncLaw, pendingMd, hcf, onFs_some hcf]
  letI := S; letI := ok; letI := has
  iintro %y ⟨HA, Hn⟩
  imod nameAtFQJ_syncLaw (GF := GF) _ _ _ _ $$ Hn with ⟨%n, Hlb, Hw⟩
  imodintro
  iexists n
  iframe Hlb
  iintro Hc
  iframe HA
  iapply Hw $$ Hc

end helpersSel

/-! ### Part 4: Guarded fresh open (`threshold := 2`), stage-0 discharge, and `backendBSelG` -/

section guardedFreshSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Guarded fresh opener's certificate** (`threshold := 2`):
requires `liveStageR` ONLY at stages `1 ≤ n` (`n = 0` is proved directly by `first_commit_stage0`). -/
def openCertBSelG (c : DataNU) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (γf : GName) (g : DataGB)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data),
    bornPinD γd γf -∗ ⌜gnAtB g γf⌝ -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooksG (monoNatLbOwn g.γb 2) bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    srvRLogLb (GF := GF) γr.raft [] -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) ={⊤}=∗
    □ (∀ γB : BNames,
      ⌜∃ path : GoString, γB.db.ns = dbNs path⌝ -∗
      □ ∀ (S : Data) (X : VData) (n : Nat), ⌜1 ≤ n⌝ -∗
        □ srvHk γr k0 (uint.nat π0.m0.1) P S -∗
        monoNatAuthOwn g.γb (1 : Qp).half n -∗
        obsInX γB P W (openSeedPk c.cl γA π0 P Ir Q γB) S X -∗
        openSeedPr γr k0 π0 γB (rbData P S) -∗ |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=>
        monoNatAuthOwn g.γb (1 : Qp).half n ∗
        obsInX γB P W (openSeedPk c.cl γA π0 P Ir Q γB) S X ∗
        openSeedPr γr k0 π0 γB (rbData P S) ∗
        dbCertP c.γ (n < 3) none S ∗ ⌜n = 0 → preCreateB S⌝))

instance openCertBSelG_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (openCertBSelG (G := G) c L γd) := by
  unfold openCertBSelG; infer_instance

/-- Guarded twin of `bkCloseB` holding `backend.isBackendG Gg` and `backend.isStopChansMG Gg`. -/
def bkCloseBG (L : GooseLocalGS GF) (Gg : backend.Data → IProp GF) (bkl : Loc) (γB : BNames) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (bk : bootstrappedBackend) (P : BParams) (W Pk : IProp GF)
      (Pr : GMap GoString BktData → IProp GF) (be : Loc) (t : Option Ino),
    bkl ↦□ bk ∗
    ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
    backend.isBackendG Gg γB P W Pk be Pr ∗ backend.isStopChansMG Gg γB P W Pk be t Pr ∗ backend.bOpen γB 1)

theorem bkCloseBG_release (L : GooseLocalGS GF) (G_g : backend.Data → IProp GF) (bkl : Loc) (γB : BNames) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    bkCloseBG (G := G) L G_g bkl γB ∗ □ (∀ S, G_g S) ⊢ bkCloseB bkl γB := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨H, #HG⟩
  iunfold bkCloseBG at H
  icases H with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  ihave #HB' := backend.isBackendG_release G_g γB P W Pk be Pr $$ HB HG
  ihave #HSC' := backend.isStopChansMG_release G_g γB P W Pk be t Pr $$ HSC HG
  iunfold bkCloseB
  iexists bk, P, W, Pk, Pr, be, t
  iframe Hbk HB' HSC' Hopen
  ipureintro; exact Hbe

end guardedFreshSel

/-! ### Part 5: Guarded fresh open at `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta` (`threshold := 2`) -/

section guardedFreshSelRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Guarded fresh opener's certificate at `ciSavedFresh` + `freshRtMeta`** (`threshold := 2`):
twin of `openCertBSelG` for `ciSavedFresh gBoot lw c.cl γA` and `freshRtMeta c.cl none lw`; requires `liveStageR`
ONLY at stages `1 ≤ n` (`n = 0` is proved directly by `first_commit_stage0`), and exposes `dsRt c.cl none S ∗
freshMetaMarker lw S` inside `obsInX` via `obs_freshRtMeta`. -/
def openCertBSelGFreshRt (c : DataNU) (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (gBoot lw : GName) (γf : GName) (g : DataGB)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data),
    bornPinD γd γf -∗ ⌜gnAtB g γf⌝ -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true ∧
      metaIs D π0.m0 ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooksG (monoNatLbOwn g.γb 2) bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (ciSavedFresh gBoot lw c.cl γA) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    srvRLogLb (GF := GF) γr.raft [] -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) ={⊤}=∗
    □ (∀ γB : BNames,
      ⌜∃ path : GoString, γB.db.ns = dbNs path⌝ -∗
      □ ∀ (S : Data) (X : VData) (n : Nat), ⌜1 ≤ n⌝ -∗
        □ srvHk γr k0 (uint.nat π0.m0.1) P S -∗
        monoNatAuthOwn g.γb (1 : Qp).half n -∗
        obsInX γB P W
          (batchLockInv (γA.withPh (futPhys π0 γB)) (freshRtMeta c.cl none lw (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          S X -∗
        openSeedPr γr k0 π0 γB (rbData P S) -∗ |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=>
        monoNatAuthOwn g.γb (1 : Qp).half n ∗
        obsInX γB P W
          (batchLockInv (γA.withPh (futPhys π0 γB)) (freshRtMeta c.cl none lw (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          S X ∗
        openSeedPr γr k0 π0 γB (rbData P S) ∗
        dbCertP c.γ (n < 3) none S ∗ ⌜n = 0 → preCreateB S⌝))

instance openCertBSelGFreshRt_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) :
    Persistent (openCertBSelGFreshRt (G := G) c L γd) := by
  unfold openCertBSelGFreshRt; infer_instance

end guardedFreshSelRt

end Perennial.EtcdGrove.etcd_dist.Skel
