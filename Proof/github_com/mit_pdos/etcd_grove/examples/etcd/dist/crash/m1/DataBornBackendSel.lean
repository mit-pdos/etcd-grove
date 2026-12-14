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

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshShareSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenGate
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

/-- I-L. Weakening `hooksOk`'s certificate `Hk` (positive postcondition position). -/
private theorem hooksOk_weaken (L : GooseLocalGS GF) (P : BParams) (W Pk : BNames → IProp GF) (h : GoInterface)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk Hk' : BNames → Data → IProp GF)
    (hW : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ∀ γB S, □ Hk γB S ⊢ Hk' γB S) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    hooksOk (GF := GF) P W Pk h Pr Hk ⊢ hooksOk P W Pk h Pr Hk' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold hooksOk hooksSpec
  iintro #H !> %γ %b %t Hbe Ht
  ihave #Hs := H $$ %γ %b %t Hbe Ht
  icases Hs with (⟨%hn, #Hall⟩ | ⟨%ho, %hho, #Hwp⟩)
  · ileft; isplitr; · ipureintro; exact hn
    iintro !> %S; iapply hW γ S; iintro !>; iapply Hall
  · iright; iexists ho; isplitr; · ipureintro; exact hho
    iintro !> %st %stop %m %u !> %Φ Hpre HΦ
    iapply Hwp $$ %st %stop %m %u Hpre
    inext
    iintro ⟨%st', Hbl, HPk, HPr, #Hhk, Hpay, %hstep⟩
    iapply HΦ
    iexists st'; iframe Hbl HPk HPr Hpay
    isplitr; · iintro !>; iapply hW γ st'.S $$ Hhk
    ipureintro; exact hstep

/-- I-L. Strengthening `cmtLastLawR`'s hook premise from `Hk` to `fun S => iprop(□ Hk S)`. -/
private theorem cmtLastLawR_pers (L : GooseLocalGS GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    cmtLastLawR (GF := GF) γ P W Pk Pr KB Hk Last ⊢
      cmtLastLawR γ P W Pk Pr KB (fun S => iprop(□ Hk S)) Last := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK HL Hobs HPr #Hhk
  iapply H $$ HK HL Hobs HPr Hhk

/-- I-B, I-L, I-F. **Existing `openCertB` lifts to `bootOpenLawRP` for `pendingMd`** (no change to `openCertB`):
uses `openCertB` directly for `hooksOk` and `liveStageR`, then lifts `cmtLastLawR` to `pendingKB` / `pendingOut`
via `srvFloor_open` + `cmtLastLawR_stage` + `writer_pending_commit` using `kbIcMR`'s `∃ path, γB.db.ns = dbNs path`. -/
theorem openCertB_bootOpenLawSel
    (c : DataNU) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (r : Option Nat) (q : Qp)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0)
    (hg : gnAtB g γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertB c L γd -∗ bornPinD γd γf -∗ srvRaftLogInv (GF := GF) γr.raft -∗ srvRLogLb (GF := GF) γr.raft [] -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootLinkCert Lk γr k0 -∗
      bootOpenLawRP c.cl (bootP (storage.openLimit cfg))
        (fun γA π0 => pendingMd c γc g.γb ρ r γA π0 q gic gout γt) D Lk Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls) (fun _ => True) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hpreD, hraft, hpre, hai0, hc0⟩ := hfacts
  let kb0 : mvcc.KBReal := bootKB Classical.ofNonempty null 0 (storage.openLimit cfg)
  have hkbP0 : kb0.P = bootP (storage.openLimit cfg) := bootKB_P_eq _ _ _ _
  have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  obtain ⟨_, hP, hH, hWf, hlimEq, _⟩ := hp0
  rw [hkbP0] at hP hH hWf hlimEq
  iintro #Hcert #Hpin #Hlog #Hlb #HQm #HLc
  iunfold bootOpenLawRP
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv -
  ihave #Hlk : iprop(□ ∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB)
      (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) $$ []
  · iintro !> %γB
    iunfold bootLinkCert at HLc
    ihave #H1 := HLc $$ %γA %π0 %γB
    iapply lkCertW_mono $$ H1
    iintro !> %v %m Hc
    iapply ilCert_live_first γr k0 _ hai0 v m $$ Hc
  iunfold openCertB at Hcert
  ihave Hc1 := Hcert $$ %γf %g %cfg %(bootP (storage.openLimit cfg)) %(mvcc.api.mvccW gx)
    %γA %π0 %Lk %Ir %Q %bh %ci %lgh %γr %k0 %D
    Hpin [] [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hlb HQm Hlk
  · ipureintro; exact hg
  · ipureintro; exact ⟨hP, hH, hWf, hlimEq, hm, hpreD, hraft, hpre, hai0, hc0⟩
  imod Hc1 with ⟨%Hk, #Hhk, #Hlive⟩
  imodintro
  iexists (fun γB S => iprop(□ Hk γB S ∨ applyRetired (γA.withPh (futPhys π0 γB))))
  isplitr
  · ipureintro; trivial
  isplitr
  · iapply (hooksOk_weaken L (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
      (bootOpenPk c.cl γA π0 (bootP (storage.openLimit cfg)) Ir Q) (storage.hooksIface bh)
      (fun γB => srvPr γr k0 (γA.withPh (futPhys π0 γB)).ph.ls) Hk
      (fun γB S => iprop(□ Hk γB S ∨ applyRetired (γA.withPh (futPhys π0 γB))))
      (fun _ _ => by iintro #H; ileft; iexact H))
    iExactEq Hhk; rfl
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    ihave ⟨Hq, #Hlast0⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
    iframe Hq
    isimp only [pendingMd, BModeF.at, kbIcMR]
    iexists srvFloorLast π0.q
    isplitr; · ipureintro; intro _; infer_instance
    isplitl; · iexact Hlast0
    iintro !> ⟨%path, %hns⟩
    ihave #Hst := Hlive $$ %γB
    ihave #Hlaw0 := cmtLastLawR_stage c γc g.γb r γA (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) hP
      (mvcc.api.mvccW gx) (Ir γB) (Q γB) (openSeedPr γr k0 π0 γB) (Hk γB) $$ Hst
    let bk : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
    have hbkP : bk.P = bootP (storage.openLimit cfg) := bootKB_P_eq γB null gx (storage.openLimit cfg)
    have hP' : ciKeys bk.P := by rw [hbkP]; exact hP
    have hns' : bk.γB.db.ns = dbNs path := hns
    ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk) $$ []
    · iExactEq Hinv; rfl
    ihave #Hlaw0' : cmtLastLawR bk.γB bk.P (mvcc.api.mvccW bk.gx)
        (batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR c.cl (futPhys π0 γB) bk.γB bk.P (Ir γB) (Q γB)))
        (openSeedPr γr k0 π0 γB) (kbStageB c γc g.γb r) (fun S => iprop(□ Hk γB S)) (srvFloorLast (futPhys π0 γB).q) $$ []
    · iapply cmtLastLawR_pers L
      rw [hbkP]; iExactEq Hlaw0; rfl
    ihave #Hlaw1 := writer_pending_commit c γc g.γb ρ r γA (futPhys π0 γB) bk hP' (Ir γB) (Q γB)
      (openSeedPr γr k0 π0 γB) (fun S => iprop(□ Hk γB S)) Lk q path hns' $$ [$Hinv' $Hlaw0']
    rw [← hbkP]
    iExactEq Hlaw1; rfl
  iintro !> %γB Hls
  have hz : uint.nat π0.m0.1 = 0 := by
    have h1 := metaIdx_of_metaIs hm
    have h2 := metaIdx_of_metaIs (bkPreImage_metaIsSel hpreD)
    rw [← h1, h2]; rfl
  rw [hz]
  iapply srvPr_bootWin γr k0 π0.ls (rbData (bootP (storage.openLimit cfg)) D) hpre hc0
    (bootWinOk_rbData_pre (bootP (storage.openLimit cfg)) hpreD)
  iframe Hlb Hls

/-- I-L. Package `srvHkRowProp` into the persistent Iris predicate `srvHkRow` at `γA.ph.m0.1`. -/
theorem srvHkRow_of_prop (L : GooseLocalGS GF) (γA : ApplyNames) (P : BParams)
    (γr : ReadNames) (k0 : Nat) (Hk : Data → IProp GF)
    (h : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; srvHkRowProp (GF := GF) P γr k0 γA.ph.m0.1 Hk) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ srvHkRow γA P γr k0 Hk := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iunfold srvHkRow
  isplitr
  · iapply h.1
  · iapply h.2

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

/-- I-B, I-L, I-F. **`openCertBSel` gives `bootOpenLawRP` for `pendingMd` with `Hk := openSeedHk` and
`HkOk := ∀ γB, srvHkRowProp ... (Hk γB)`** (fresh twin of `OpenCertRestart.openCertBRSel_bootOpenLawRP`):
derives `srvHkRowProp` via `srvHkRowProp_openSeed`, `hooksOk` via `hooksOk_server_futR` + `bootLinkCert`,
and `kbIcMR` via `srvFloor_open` + `cmtLastLawR_stage` + `writer_pending_commit`. -/
theorem openCertBSel_bootOpenLawSel
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    (c : DataNU) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (r : Option Nat) (q : Qp)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hQ : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0)
    (hg : gnAtB g γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBSel c L γd -∗ bornPinD γd γf -∗ srvRaftLogInv (GF := GF) γr.raft -∗ srvRLogLb (GF := GF) γr.raft [] -∗
      bootLinkCert Lk γr k0 -∗
      bootOpenLawRP c.cl (bootP (storage.openLimit cfg))
        (fun γA π0 => pendingMd c γc g.γb ρ r γA π0 q gic gout γt) D Lk Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls)
        (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D) (Hk γB)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hpreD, hraft, hpre, hai0, hc0⟩ := hfacts
  let kb0 : mvcc.KBReal := bootKB Classical.ofNonempty null 0 (storage.openLimit cfg)
  have hkbP0 : kb0.P = bootP (storage.openLimit cfg) := bootKB_P_eq _ _ _ _
  have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  obtain ⟨_, hP, hH, hWf, hlimEq, _⟩ := hp0
  rw [hkbP0] at hP hH hWf hlimEq
  iintro #Hcert #Hpin #Hlog #Hlb #HLc
  iunfold bootOpenLawRP
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv -
  ihave #HQm : iprop(□ ∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) $$ []
  · iintro !> %γB; iapply hQ γB
  iunfold openCertBSel at Hcert
  imod Hcert $$ %γf %g %cfg %(bootP (storage.openLimit cfg)) %(mvcc.api.mvccW gx)
      %γA %π0 %Lk %Ir %Q %bh %ci %lgh %γr %k0 %D
      Hpin [] [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hlb HQm HLc
    with #Hlive
  · ipureintro; exact hg
  · ipureintro; exact ⟨hP, hH, hWf, hlimEq, hm, hpreD, hraft, hpre, hai0, hc0⟩
  imodintro
  iexists openSeedHk γr k0 γA π0 (bootP (storage.openLimit cfg))
  isplitr
  · ipureintro
    exact fun γB => srvHkRowProp_openSeed γr k0 γA π0 (bootP (storage.openLimit cfg)) hH
      (metaIdx D) (metaIdx_of_metaIs hm) γB
  isplitr
  · iunfold bootLinkCert at HLc
    ihave #Hhk := hooksOk_server_futR (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe
      c.cl γA π0 ci (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh lgh hP hH
      (openSeedPr γr k0 π0) (fun _ => ilCert γr k0 (uint.nat π0.m0.1))
      (openSeedHk γr k0 γA π0 (bootP (storage.openLimit cfg)))
      (openSeedHk γr k0 γA π0 (bootP (storage.openLimit cfg)))
      (fun γB S m hm => openSeed_hHs γr k0 γA π0 (bootP (storage.openLimit cfg)) γB S m hm)
      (fun γB st1 st' hs => openSeed_hHk γr k0 γA π0 (bootP (storage.openLimit cfg)) hH γB st1 st' hs)
      Lk Ir Q hQ
      $$ [Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv HLc]
    · iframe Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv
      iintro !> %γB; iapply HLc $$ %γA %π0 %γB
    iExactEq Hhk; rfl
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    ihave ⟨Hq, #Hlast0⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
    iframe Hq
    isimp only [pendingMd, BModeF.at, kbIcMR]
    iexists srvFloorLast π0.q
    isplitr; · ipureintro; intro _; infer_instance
    isplitl; · iexact Hlast0
    iintro !> ⟨%path, %hns⟩
    ihave #Hst := Hlive $$ %γB []
    · ipureintro; exact ⟨path, hns⟩
    ihave #Hlaw0 := cmtLastLawR_stage c γc g.γb r γA (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) hP
      (mvcc.api.mvccW gx) (Ir γB) (Q γB) (openSeedPr γr k0 π0 γB)
      (srvHk γr k0 (uint.nat π0.m0.1) (bootP (storage.openLimit cfg))) $$ Hst
    let bk : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
    have hbkP : bk.P = bootP (storage.openLimit cfg) := bootKB_P_eq γB null gx (storage.openLimit cfg)
    have hP' : ciKeys bk.P := by rw [hbkP]; exact hP
    have hns' : bk.γB.db.ns = dbNs path := hns
    ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk) $$ []
    · iExactEq Hinv; rfl
    ihave #Hlaw0' : cmtLastLawR bk.γB bk.P (mvcc.api.mvccW bk.gx)
        (batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR c.cl (futPhys π0 γB) bk.γB bk.P (Ir γB) (Q γB)))
        (openSeedPr γr k0 π0 γB) (kbStageB c γc g.γb r)
        (srvHk γr k0 (uint.nat π0.m0.1) bk.P) (srvFloorLast (futPhys π0 γB).q) $$ []
    · rw [hbkP]; iExactEq Hlaw0; rfl
    ihave #Hlaw1 := writer_pending_commit c γc g.γb ρ r γA (futPhys π0 γB) bk hP' (Ir γB) (Q γB)
      (openSeedPr γr k0 π0 γB) (srvHk γr k0 (uint.nat π0.m0.1) bk.P) Lk q path hns' $$ [$Hinv' $Hlaw0']
    rw [← hbkP]
    iExactEq Hlaw1; rfl
  iintro !> %γB Hls
  have hz : uint.nat π0.m0.1 = 0 := by
    have h1 := metaIdx_of_metaIs hm
    have h2 := metaIdx_of_metaIs (bkPreImage_metaIsSel hpreD)
    rw [← h1, h2]; rfl
  rw [hz]
  iapply srvPr_bootWin γr k0 π0.ls (rbData (bootP (storage.openLimit cfg)) D) hpre hc0
    (bootWinOk_rbData_pre (bootP (storage.openLimit cfg)) hpreD)
  iframe Hlb Hls

end openCertSel

/-! ### Part 2: Selected-owner fresh backend handles (`backendRowsBSel`, `backendBSel`) -/

section handlesSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L. **Selected-owner twin of `backendRowsB`**: carries `bootBackendRowsQ ... (1/4)` and `cmtInvKc`
at `pendingKB c γc g.γb ρ r γA γA.ph (1/4)` / `pendingOut ρ γc`, indexed by the actual returned `γA`. -/
def backendRowsBSel (c : DataNU) (p : BackendPU GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (L : GooseLocalGS GF)
    (γc ρ : GName) (γA : ApplyNames) (g : DataGB) (bkl : Loc) (i0 : Ino) (r : Option Nat)
    (γB : BNames) (be : Loc) (fin : Bool) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (bk : bootstrappedBackend) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
      (gic gout γt : GName) (Hk : backend.Data → IProp GF),
    bkl ↦□ bk ∗ ⌜d.γB = γB ∧ d.be = be ∧ bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
      (Hp := iprop(cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) i0
          (pendingKB c γc g.γb ρ r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ γc) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    dataHalfKA cfg.DataDir' ∗
    srvHkRow γA d.P γr k0 Hk ∗
    (if fin then
      iprop(bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be
        (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts)
     else
      iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
        (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗ backend.wbTok d.γB)))

/-- I-B, I-F, I-L. **Selected-owner twin of `backendB`**: holds `BornPh.running none none 0 x false (some ρ)`,
`pendingKB ... (1/4)` at `(γA, γA.ph)`, `bkCloseB`, and `backendRowsBSel` at the same `(ρ, γA)`. -/
def backendBSel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName)
      (γA : ApplyNames) (γB : BNames) (be : Loc) (P : BParams) (W Pk : IProp GF)
      (gic gout : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗
    cmtInvKc γB P W Pk x.2.1 (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
      (pendingOut ρ x.2.2.2) gic gout x.1 Hk Pr ∗
    bkCloseB bkl γB ∗
    backendRowsBSel c p cfg Lk γr k0 Ir L x.2.2.2 ρ γA g bkl x.2.1 x.2.2.1 γB be fin)

/-- I-B, I-S, I-L. `backendBSel` exposes the exact `selectedWriterB` and `selectedRunCode` at the returned `γA`. -/
theorem backendBSel_selectedRunCode
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg fin WLb ⊢
      ∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName)
        (γA : ApplyNames) (γB : BNames) (be : Loc),
        bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        selectedWriterB c g.γb x γB ρ γA ∗
        selectedRunCode c img eqD L γd γf (WLb γf) γB x.2.1 (W64 0) γA ∗
        bkCloseB bkl γB ∗
        backendRowsBSel c p cfg Lk γr k0 Ir L x.2.2.2 ρ γA g bkl x.2.1 x.2.2.1 γB be fin := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold backendBSel at H
  icases H with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be, %P, %W, %Pk, %gic, %gout, %Hk, %Pr,
    #Hpin, %hg, #Hs, Hv, #Hci, Hcl, Hrows⟩
  ihave #Hsw : selectedWriterB c g.γb x γB ρ γA $$ []
  · iunfold selectedWriterB
    iexists P, W, Pk, Pk, Pr, kbStageIC c g.γb, Hk, gic, gout
    iExactEq Hci; rfl
  iexists γf, g, x, ρ, γA, γB, be
  iframe Hpin Hsw Hcl Hrows
  isplitr; · ipureintro; exact hg
  iunfold selectedRunCode
  iexists ρ, g, 0, x
  iframe Hs Hv Hsw
  ipureintro; exact ⟨hg, rfl, Nat.zero_le _⟩

end handlesSel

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

private theorem splitOpenSel (L : GooseLocalGS GF) (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF)
    (N : Nat) (b : Loc) (D : backend.Data) (t : Option Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    newPostKM γ P W Pk (bootLeft N) b D t Pr Hk ⊢ newPostKM γ P W Pk (bootLeftW N) b D t Pr Hk ∗ bOpen γ 1 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold newPostKM
  iintro ⟨H1, H2, HK, Hr⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hw, Ho⟩
  iframe H1 H2 Hr Ho
  iunfold bootLeftW
  iexact Hw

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

private theorem bornTagSel (L : GooseLocalGS GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isStopChansM (GF := GF) γ P W Pk b t Pr ⊢ tagIno γ.db t := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold isStopChansM isStopChansAtM bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

end helpersSel

section callerSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Selected-owner fresh `bootstrapBackend` triple on `DataBorn`** (twin of
`dataU.bootstrapBackend_holdsB` at `£ 3` unchanged): opens in `pendingMd` via `bornOpenGlue_sel (isRestart := false)`
and `openCertB_bootOpenLawSel`, swaps via `SetBackend.specNC` + `bornROpen_swap0`, transitions to
`BornPh.running none none 0 (γo, i0, r, γc) false (some ρ0)` via `bornROpen_runName_fresh_sel`, and returns
`backendBSel` (with `bootBackendRowsQ ... (1/4)`, `selectedWriterB`, and `selectedRunCode` at `γA`). -/
theorem dataU.bootstrapBackend_holdsB_Sel
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.specFirstExistSel (GF := GF) (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN) true)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF)
      (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        isDataStoreUB c img eqD L γd WLb ∗ snapUB c L γd ss ∗ openCertBSel c L γd ∗
        openLinkB c L Lk γr k0 ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
          (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ isDataStoreOB c img eqD L γd WLb ∗
          snapUB c L γd ss ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg false WLb) ∨
        ⌜err ≠ GoInterface.nil⌝ }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  intro γd ss Q Lk γr k0 Ir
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
  imod bornEntrySel c img eqD L g γd γf (WLb γf) R q.half r odb Q
    $$ Hnc Hs Hv Hpc HpR Hq Hau with ⟨Hnc, Hpc, Hau, %js, %hs, %D0, ⟨%hfile, %hname, %hdata, %hpre⟩, #HpS, Hdbc, Hcp, Hv⟩
  imod empty_dsKBSel L γr'.raft r $$ Hlog' with #Hempty
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod srvLive_alloc (GF := GF) with ⟨%ρ0, Hl0⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out := pendingOut (GF := GF) ρ0 γc
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  let mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF :=
    fun γ0 π0 => pendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo
  let A_in : ApplyNames → IProp GF := fun γ0 =>
    iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let A_out : IProp GF :=
    iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let Qo0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun γ0 _ y => iprop(A_in γ0 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun γ0 _ y => iprop(A_in γ0 ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qo0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun _ _ y => iprop(A_out ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun _ _ y => iprop(A_out ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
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
  have hQu : ∀ (γ0 : ApplyNames) (_ : Option (Nat × Nat × Ino) × Ino),
      ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ((∃ d, Q d ()) ∨ ⌜false = true ∧ odb ≠ none⌝) ⊢ A_in γ0 := by
    intro γ0 _
    iintro ⟨Hv, Hp, Hcu, (HQ | %hx)⟩
    · dsimp only [A_in]; iframe Hv Hcu Hp HQ
    · cases hx.1
  -- Register the fresh open in `pendingMd` via `bornOpenGlue_sel (isRestart := false)`
  ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      dghostVar π0.wr (DFrac.own 1) false -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => A_in γ0) (Qo0 γ0 π0) P W Pk (mf γ0 π0))
      $$ [Hv Hpc Ho Hl0 Hlc Hcap Hau]
  · iintro Hpre Hlc1 %γ0 %π0 #HinvA Hcu0 Hwr0
    ihave Hupd := bornOpenGlue_sel cfg c img eqD L g γd γf (WLb γf) js hs r odb D0 γo γc ρ0
      gic gout γ0 π0 Lk false Q hdata (fun _ => A_in γ0) (hQu γ0)
      $$ Hs HinvA Hv Hpc Hcu0 Hl0 Hwr0 Ho [Hlc Hlc1] Hcap [] [Hau]
    · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
    · iintro !> %hn
      have he : D0 = ∅ := by
        rcases hdata with h | h
        · rw [hn] at h; cases h
        exact h.2
      rw [he, ← hf'.1]
      iexact Hempty
    · iunfold bornClient; ileft; isplitr; · ipureintro; exact hpre
      iExactEq Hau; rfl
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave Hwpl := writer_pending_laws c γc g.γb ρ0 r (γ0.withPh π0) (1 : Qp).half.half
    icases Hwpl with ⟨Hst, Hsy⟩
    dsimp only [mf, pendingMd]
    iapply dataOpen0KC cfg js hs D0 (pendingKB c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half)
      (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl
      (fun _ => A_in γ0) (fun _ => A_in γ0) (Qo0 γ0 π0) (fun _ => .rfl) (fun _ => .rfl) (fun _ => iprop(True))
    iframe Hn0 Hgic Hgout Hupd
    isplitl [Hst]; · iExactEq Hst; rfl
    iExactEq Hsy; rfl
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  have hQtrue : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ BQ γB a ==∗ BQ γB b) :=
    fun _ => by iintro !> %a %b %_ -; imodintro; itrivial
  ihave #Hlaw := openCertBSel_bootOpenLawSel c L γd γf γc ρ0 g r (1 : Qp).half.half gic gout γo cfg
    γr' k0 Lk Ir BQ D0 hOn hSave hPut hUR hID hName hSafe hQtrue ⟨hcfg.2.1, hcfg.2.2.1⟩ ⟨hpre.2, hf'⟩ hg
    $$ Hcert Hpin Hlog' Hlb' Hlk'
  have eLaw : bootOpenLawRP c.cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir BQ
      (fun γ => srvPr (GF := GF) γr' k0 γ.ph.ls)
      (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr' k0 (metaIdx D0) (Hk γB)) ⊢
    bootOpenLawRP c.cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir BQ
      (fun γ => srvPr (GF := GF) γr k0 γ.ph.ls)
      (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) (Hk γB)) :=
    BIBase.Entails.rfl
  ihave #Hlaw := eLaw $$ Hlaw
  have hS := hspec cfg p.N c.cl Lk Ir BQ (fun γ => srvPr γr k0 γ.ph.ls)
    (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) (Hk γB))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    mf D0 (fun γ0 _ _ => A_in γ0) Qo0 Qs0 Qo0Out Qs0Out (odb ≠ none) hlen hcfg hwb hdbo bootQMono_true
    (bornExistHalf hEx cfg js hs odb D0 hname hdata)
  isimp only [hcl] at Htp
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx Hnew HLB HIr] as %bkl %err Hr
  · iframe Hfg HLB HIr HFx Hnew Hlaw
    iframe #
    isplitr; · ipureintro; exact hpre.2
    isplitr; · iintro %_; itrivial
    isplitr
    · iintro %γ0 %π0
      iapply syncFramesSel L cfg c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo js (A_in γ0) ⟨cf, hcf⟩
    -- `SwapAu0`: `bornROpen_swap0` trades `dghostVar π0.wr 1 false` for `ghostVar γ0.cur (1/4) (futPhys π0 γB)`
    iintro !> %γ0 %π0 %γB %io %gx %Hk %b #HinvA Hout Hs0
    let R0 : Option (Nat × Nat × Ino) × Ino → IProp GF := fun y =>
      iprop((ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ()) ∗
        (if b then onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js)
         else onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js)))
    have hIn : openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
        cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
        (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk ⊢
      openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
        cfg.UnsafeNoFsync'
        (fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R0 y))
        io (mf γ0 π0) (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk := by
      iintro H
      iunfold openOutM at H; iunfold openOutM
      isimp only [mf, pendingMd] at H
      isimp only [mf, pendingMd]
      icases H with ⟨Hcmt, ⟨%oc, Hq⟩, Hdir⟩
      iframe Hcmt Hdir; iexists oc
      cases b
      · isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte] at Hq
        isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte]
        icases Hq with ⟨⟨Hv, Hcu, Hpc, HQ⟩, Hn⟩; iframe Hv Hcu Hpc HQ Hn
      · isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte] at Hq
        isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte]
        icases Hq with ⟨⟨Hv, Hcu, Hpc, HQ⟩, Hn⟩; iframe Hv Hcu Hpc HQ Hn
    have hOut : openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
        cfg.UnsafeNoFsync'
        (fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R0 y))
        io (mf γ0 π0) (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk ⊢
      openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
        cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
        (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk := by
      iintro H
      iunfold openOutM at H; iunfold openOutM
      isimp only [mf, pendingMd] at H
      isimp only [mf, pendingMd]
      icases H with ⟨Hcmt, ⟨%oc, Hq⟩, Hdir⟩
      iframe Hcmt Hdir; iexists oc
      cases b
      · isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte] at Hq
        isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte]
        icases Hq with ⟨Hv, ⟨Hpc, HQ⟩, Hn⟩; iframe Hv Hpc HQ Hn
      · isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte] at Hq
        isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte]
        icases Hq with ⟨Hv, ⟨Hpc, HQ⟩, Hn⟩; iframe Hv Hpc HQ Hn
    ihave Hout := hIn $$ Hout
    iintro Hnc
    imod bornROpen_swap0 c img eqD L g γd γf (WLb γf) js γo γc ρ0 gic gout r odb
        γ0 π0 Lk ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB
        (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
        cfg.UnsafeNoFsync' R0 io (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk
      $$ Hs HinvA Hout Hs0 Hnc with ⟨Hnc, Hst, Hwr, Hback⟩
    imodintro
    iframe Hnc Hst Hwr
    iintro Hcur4
    imod Hback $$ Hcur4 with Hres
    imodintro
    iapply hOut $$ Hres
  icases Hr with (%he | ⟨%he, %bk, %γ0, %π0, %γA, %cil, %d, %D, %i0, %Hk, Hbk, %hpp, %hHkOk, Hrows, Hnew, Hwb, Hlc1, HlcPin⟩)
  · iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iright; ipureintro; exact he.1
  obtain ⟨hsn, hγA, hdP, hD, -, hprior⟩ := hpp
  have hm0Eq : γA.ph.m0.1 = metaIdx D0 := by
    have hD0 : metaIdx D0 = W64 0 := (metaIdx_of_metaIs (bkPreImage_metaIsSel hpre.2)).trans rfl
    have hDm : metaIs D (W64 0, W64 0) := by
      have hmE := hD.2.2.2.2
      have hdg : ∀ k : GoString, backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName k = none := by
        intro k; unfold backend.dget
        cases hlu : D.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName with
        | none => rfl
        | some m => simp [hlu] at hmE; subst hmE; rfl
      unfold metaIs; rw [hdg, hdg]; exact ⟨rfl, rfl⟩
    have h1 := metaIdx_of_metaIs hD.1
    have h2 := metaIdx_of_metaIs hDm
    rw [hD0, ← h2, h1]
  ihave #HhkR : srvHkRow γA d.P γr k0 (Hk d.γB) $$ []
  · iapply srvHkRow_of_prop L γA d.P γr k0 (Hk d.γB)
    rw [hdP, hm0Eq]; exact hHkOk d.γB
  iintro Hnc
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ Hbk with #Hbk
  iunfold bootBackendRowsQ at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %hbe, H14, H15, Hpath, H17⟩
  isimp only [storage.openOutM, mf, pendingMd] at Hpath
  icases Hpath with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  -- Unpack `bootQoS bk.beExist' Qo0Out Qs0Out`
  have hTake : bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0) (oc, i0) ⊢
      A_out ∗ (onFs (nameAtFQJD (dataBkPath cfg) srvRowShare i0 js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 js))) := by
    cases hbeE : bk.beExist' <;> simp only [bootQoS, Qo0Out, Qs0Out, Bool.false_eq_true, ↓reduceIte]
    · iintro ⟨HA, Hn⟩; iframe HA; ileft; iexact Hn
    · iintro ⟨HA, Hn⟩; iframe HA; iright; iframe Hn; ipureintro; exact hprior hbeE
  icases hTake $$ Hq with ⟨⟨Hv, Hpc, HQ⟩, Hname⟩
  isimp only [BQ, Out] at Hci
  let Pk := batchLockInv γA (metaTMR c.cl γA.ph d.γB d.P (Ir d.γB))
  let Pr := srvPr (GF := GF) γr k0 γA.ph.ls
  -- Fresh `.ropen ... (some ρ0) → .running none none 0 (γo, i0, r, γc) false (some ρ0)`
  imod bornROpen_runName_fresh_sel c img eqD L g γd γf (WLb γf) js i0 γo γc ρ0 r odb D0
      (config.snapDirOf cfg.DataDir') htrans hpre.2
    $$ Hs Hv Hpc Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Hn, -, #HsiO, Hvw⟩
  · iExactEq Hname; rfl
  isimp only [mf, pendingMd, BModeF.at, BMode.tagOf] at Hnew
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnk, Hck⟩
  ihave Hck : dghostVar (GF := GF) γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) $$ [Hck]
  · rw [claimOfP_none (bootBackendData_claim0 hD)]; iexact Hck
  icases splitOpenSel L _ _ _ _ _ _ _ _ _ _ $$ Hnk with ⟨Hnk, Hopen⟩
  iunfold newPostKM at Hnk
  icases Hnk with ⟨#HBS, #HSC, Hnk⟩
  ihave #Htag := bornTagSel L d.γB d.P _ _ d.be (some i0) Pr $$ HSC
  ihave #HB := isBackendS_isBackend d.γB d.P _ _ _ _ d.be Pr $$ HBS
  ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hn]
  · iframe Htag; iExactEq Hn; rfl
  -- Transport `cmtInvKc` from `(γ0, π0)` to `(γA, γA.ph)` using `hγA : γA = γ0.withPh (futPhys π0 d.γB)`
  ihave #HciA : cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx) Pk i0
      (pendingKB c γc g.γb ρ0 r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
      (pendingOut ρ0 γc) gic gout γo (Hk d.γB) Pr $$ []
  · iExactEq Hci; dsimp only [Pk, Pr]; rw [hγA]; rfl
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
  iunfold backendBSel
  iexists γf, g, (γo, i0, r, γc), ρ0, γA, d.γB, d.be, d.P, mvcc.api.mvccW d.gx, Pk, gic, gout, Hk d.γB, Pr
  iframe Hpin Hs Hvw HciA
  isplitr; · ipureintro; exact hg
  isplitl [Hopen]
  · iunfold bkCloseB
    iexists bk, d.P, mvcc.api.mvccW d.gx, Pk, Pr, d.be, some i0
    iframe Hbk HB HSC Hopen
    ipureintro; exact hbe.1
  iunfold backendRowsBSel
  rw [hcl]
  iexists bk, cil, d, D, gic, gout, γo, Hk d.γB
  iframe Hbk Hck Hdirs HhkR
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsn, hD⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17 Hbp]
  · iunfold bootBackendRowsQ
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17
    isplitr; · ipureintro; exact hbe
    isplitr; · iExactEq HciA; rfl
    iexists js; iexact Hbp
  isimp only [Bool.false_eq_true, ↓reduceIte]
  iframe Hwb
  iunfold newPostKM
  iframe HBS HSC Hnk

end callerSel

/-! ### Part 4: Guarded fresh open (`threshold := 2`), stage-0 discharge, and `backendBSelG` -/

section guardedFreshSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Stage-0 live-commit discharge at `threshold := 2`**:
when the born store is at stage `n = 0` (`monoNatAuthOwn γb (1/2) 0`), `beforeRelease 2 γb S` rules out
`monoNatLbOwn γb 2` and forces `preCreateB S`. Together with `srvHk`, this discharges all conjuncts of
`liveStageR` at `n = 0` (`dbCertP c.γ (0 < 3) none S` and `preCreateB S`) without any stage-0 premise. -/
theorem first_commit_stage0 (L : GooseLocalGS GF)
    (c : DataNU) (γb : GName) (γB : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (γr : ReadNames) (k0 n0 : Nat) (path : GoString)
    (hP : ∀ b ∈ mvcc.restBuckets, P.RB b = true) (hraft : γr.raft.raft = c.γ) (hc0 : γr.kv.c0 = W64 0)
    (hns : γB.db.ns = dbNs path) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    srvRaftLogInv (GF := GF) γr.raft ⊢
      □ ∀ (S : Data) (X : VData),
        □ (srvHk γr k0 n0 P S ∗ beforeRelease 2 γb S) -∗
        monoNatAuthOwn γb (1 : Qp).half 0 -∗
        obsInX γB P W Pk S X -∗ Pr (rbData P S) -∗ |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=>
        monoNatAuthOwn γb (1 : Qp).half 0 ∗ obsInX γB P W Pk S X ∗ Pr (rbData P S) ∗
          dbCertP c.γ (0 < 3) none S ∗ ⌜0 = 0 → preCreateB S⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hlog !> %S %X ⟨#Hshk, #Hbr⟩ Ha Ho HPr
  iunfold beforeRelease at Hbr
  icases Hbr with (%hpreS | #Hlb2)
  · imod srvHk_conf γr k0 n0 P S hP hc0 γB path hns $$ [$Hlog $Hshk] with ⟨%m, #Hconf, #Hrow⟩
    imodintro
    iframe Ha Ho HPr
    isplitr
    · iunfold dbCertP
      isplitr
      · iright; ipureintro; exact ⟨by omega, (preCreateB_window hpreS).1⟩
      isplitr
      · iexists m; rw [← hraft]; iframe Hconf Hrow
      iunfold dsRt
      ileft; ipureintro; exact (preCreateB_window hpreS).1.1
    ipureintro; exact fun _ => hpreS
  · icases monoNatLbOwn_valid γb _ 0 2 $$ Ha Hlb2 with %hle
    exact False.elim (by omega)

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

/-- I-B, I-F, I-L. **`openCertBSelG` produces `bootOpenLawRPG` at `threshold := 2`**:
seeds `openingGate 2` via `openingGate_preCreate 2`, builds `hooksOkG` via `openSeed_hooksGuarded 2` at the
internal gated link `writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl`, discharges `n = 0` via
`first_commit_stage0` and `1 ≤ n` via `openCertBSelG`, lifts `applyRetired` via `writer_pending_commit`, and
certifies `monoNatLbOwn g.γb 2 ⊢ srvHkRow ... (Hk γB)` via `openedHk_release 2`. -/
theorem openCertBSelG_bootOpenLawSel
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    (c : DataNU) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (r : Option Nat) (q : Qp)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hQ : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : bkImage.bkPreImage D ∧
      { γr.raft.raft with reg := c.γ.reg } = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0)
    (hg : gnAtB g γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let LkG := writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl;
    ⊢ openCertBSelG c L γd -∗ bornPinD γd γf -∗ srvRaftLogInv (GF := GF) γr.raft -∗ srvRLogLb (GF := GF) γr.raft [] -∗
      bootOpenLawRPG (monoNatLbOwn g.γb 2)
        (fun γA π0 γB => openingGate 2 g.γb (γA.withPh (futPhys π0 γB)))
        c.cl (bootP (storage.openLimit cfg))
        (fun γA π0 => pendingMd c γc g.γb ρ r γA π0 q gic gout γt) D LkG Ir Q
        (fun γ => srvPr γr k0 γ.ph.ls)
        (fun γA π0 Hk => ∀ γB,
          monoNatLbOwn (GF := GF) g.γb 2 ⊢
            srvHkRow (γA.withPh (futPhys π0 γB)) (bootP (storage.openLimit cfg)) γr k0 (Hk γB)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hpreD, hraft, hpre, hai0, hc0⟩ := hfacts
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hraft' : γr'.raft.raft = c.γ := hraft
  have hpre' : γr'.raft.pre = [] := hpre
  have hai0' : γr'.raft.ai0 = W64 0 := hai0
  have hc0' : γr'.kv.c0 = W64 0 := hc0
  let kb0 : mvcc.KBReal := bootKB Classical.ofNonempty null 0 (storage.openLimit cfg)
  have hkbP0 : kb0.P = bootP (storage.openLimit cfg) := bootKB_P_eq _ _ _ _
  have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  obtain ⟨_, hP, hH, hWf, hlimEq, _⟩ := hp0
  have hRB0 : ∀ b ∈ mvcc.restBuckets, (bootP (storage.openLimit cfg)).RB b = true := by
    rw [← hkbP0]; exact schema.kb_RB kb0
  rw [hkbP0] at hP hH hWf hlimEq
  iintro #Hcert #Hpin #Hlog #Hlb
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hlog' := eHlog $$ Hlog
  have eHlb : srvRLogLb (GF := GF) γr.raft [] ⊢ srvRLogLb (GF := GF) γr'.raft [] := BIBase.Entails.rfl
  ihave #Hlb' := eHlb $$ Hlb
  iunfold bootOpenLawRPG
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv
  ihave #HQm : iprop(□ ∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) $$ []
  · iintro !> %γB; iapply hQ γB
  iunfold openCertBSelG at Hcert
  imod Hcert $$ %γf %g %cfg %(bootP (storage.openLimit cfg)) %(mvcc.api.mvccW gx)
      %γA %π0 %(writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl) %Ir %Q %bh %ci %lgh %γr' %k0 %D
      Hpin [] [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog' Hlb' HQm
    with #Hlive
  · ipureintro; exact hg
  · ipureintro; exact ⟨hP, hH, hWf, hlimEq, hm, hpreD, hraft', hpre', hai0', hc0'⟩
  icases openingGate_preCreate 2 g.γb γA π0 D hm hpreD with ⟨#Hidx0, #HG0⟩
  imodintro
  iexists openedHk 2 g.γb γr k0 γA π0 (bootP (storage.openLimit cfg))
  isplitr
  · ipureintro
    intro γB
    exact openedHk_release 2 g.γb γr k0 γA π0 (bootP (storage.openLimit cfg)) hH γB
  isplitr
  · ihave #Hhk := openSeed_hooksGuarded 2 g.γb hOn hSave hPut hUR hID hName hSafe
      c.cl γA π0 ci (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) bh lgh hP hH γr k0 lw γl Ir Q hQ
      $$ [$Hp1 $Hp2 $Hp3 $Hp4 $Hbh $Hci $Htp $Hinv $Hlog $Hidx0]
    iExactEq Hhk; rfl
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    ihave ⟨Hq, #Hlast0⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
    iframe Hq
    isimp only [pendingMd, BModeF.at, kbIcMR]
    iexists srvFloorLast π0.q
    isplitr; · ipureintro; intro _; infer_instance
    isplitl; · iexact Hlast0
    iintro !> ⟨%path, %hns⟩
    ihave #Hlive1 := Hlive $$ %γB []
    · ipureintro; exact ⟨path, hns⟩
    ihave #Hstage0 := first_commit_stage0 L c g.γb γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (openSeedPk c.cl γA π0 (bootP (storage.openLimit cfg)) Ir Q γB) (openSeedPr γr' k0 π0 γB)
      γr' k0 (uint.nat π0.m0.1) path hRB0 hraft' hc0' hns $$ Hlog'
    ihave #Hst : liveStageR c g.γb γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (openSeedPk c.cl γA π0 (bootP (storage.openLimit cfg)) Ir Q γB) (openSeedPr γr k0 π0 γB)
        (fun S => iprop(srvHk γr k0 (uint.nat π0.m0.1) (bootP (storage.openLimit cfg)) S ∗ beforeRelease 2 g.γb S)) $$ []
    · iunfold liveStageR
      iintro !> %S %X %n #Hhk Ha Ho HPr
      ihave HPr' : openSeedPr γr' k0 π0 γB (rbData (bootP (storage.openLimit cfg)) S) $$ [HPr]
      · iExactEq HPr; rfl
      cases n with
      | zero =>
        imod Hstage0 $$ %S %X [] Ha Ho HPr' with ⟨Ha, Ho, HPr', Hdb, Hpre⟩
        · iintro !>; iExactEq Hhk; rfl
        imodintro; iframe Ha Ho Hdb Hpre; iExactEq HPr'; rfl
      | succ n' =>
        icases Hhk with ⟨#Hshk, -⟩
        imod Hlive1 $$ %S %X %(n' + 1) [] [] Ha Ho HPr' with ⟨Ha, Ho, HPr', Hdb, Hpre⟩
        · ipureintro; omega
        · iintro !>; iExactEq Hshk; rfl
        imodintro; iframe Ha Ho Hdb Hpre; iExactEq HPr'; rfl
    ihave #Hlaw0 := cmtLastLawR_stage c γc g.γb r γA (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) hP
      (mvcc.api.mvccW gx) (Ir γB) (Q γB) (openSeedPr γr k0 π0 γB)
      (fun S => iprop(srvHk γr k0 (uint.nat π0.m0.1) (bootP (storage.openLimit cfg)) S ∗ beforeRelease 2 g.γb S)) $$ Hst
    let bk : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
    have hbkP : bk.P = bootP (storage.openLimit cfg) := bootKB_P_eq γB null gx (storage.openLimit cfg)
    have hP' : ciKeys bk.P := by rw [hbkP]; exact hP
    have hns' : bk.γB.db.ns = dbNs path := hns
    ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv
        (writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl)) $$ []
    · iExactEq Hinv; rfl
    ihave #Hlaw0' : cmtLastLawR bk.γB bk.P (mvcc.api.mvccW bk.gx)
        (batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR c.cl (futPhys π0 γB) bk.γB bk.P (Ir γB) (Q γB)))
        (openSeedPr γr k0 π0 γB) (kbStageB c γc g.γb r)
        (fun S => iprop(srvHk γr k0 (uint.nat π0.m0.1) bk.P S ∗ beforeRelease 2 g.γb S))
        (srvFloorLast (futPhys π0 γB).q) $$ []
    · rw [hbkP]; iExactEq Hlaw0; rfl
    ihave #Hlaw1 := writer_pending_commit c γc g.γb ρ r γA (futPhys π0 γB) bk hP' (Ir γB) (Q γB)
      (openSeedPr γr k0 π0 γB)
      (fun S => iprop(srvHk γr k0 (uint.nat π0.m0.1) bk.P S ∗ beforeRelease 2 g.γb S))
      (writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl) q path hns' $$ [$Hinv' $Hlaw0']
    rw [← hbkP]
    iExactEq Hlaw1; rfl
  iintro !> %γB Hls
  have hz : uint.nat π0.m0.1 = 0 := by
    have h1 := metaIdx_of_metaIs hm
    have h2 := metaIdx_of_metaIs (bkPreImage_metaIsSel hpreD)
    rw [← h1, h2]; rfl
  isplitl [Hls]
  · rw [hz]
    iapply srvPr_bootWin γr k0 π0.ls (rbData (bootP (storage.openLimit cfg)) D) hpre hc0
      (bootWinOk_rbData_pre (bootP (storage.openLimit cfg)) hpreD)
    iframe Hlb Hls
  · iapply HG0 $$ %γB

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

/-- Guarded pre-`Finalize` twin of `backendRowsBSel`: keeps `Lk_gated` strictly internal, holds
`bootBackendRowsQG ... (monoNatLbOwn g.γb 2)` and `newPostKMG (fun _ => openingGate 2 g.γb γA)`. -/
def backendRowsBSelG (c : DataNU) (p : BackendPU GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (L : GooseLocalGS GF)
    (γc ρ : GName) (γA : ApplyNames) (g : DataGB) (bkl : Loc) (i0 : Ino) (r : Option Nat)
    (γB : BNames) (be : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let LkG := writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl
  iprop(∃ (bk : bootstrappedBackend) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
      (gic gout γt : GName) (Hk : backend.Data → IProp GF),
    bkl ↦□ bk ∗ ⌜d.γB = γB ∧ d.be = be ∧ bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRowsQG cfg bk γA (1 : Qp).half.half cil d p.cl (monoNatLbOwn g.γb 2) (Lk := LkG) (rd := true)
      (Hp := iprop(cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) i0
          (pendingKB c γc g.γb ρ r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ γc) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    dataHalfKA cfg.DataDir' ∗
    ⌜monoNatLbOwn (GF := GF) g.γb 2 ⊢ srvHkRow γA d.P γr k0 Hk⌝ ∗
    backend.newPostKMG (fun _ => openingGate 2 g.γb γA) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
      (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
    backend.wbTok d.γB)

/-- Guarded pre-`Finalize` twin of `backendBSel`: keeps `gatedLink 2` and `openingGate 2` strictly internal
until `Finalize` releases them back to the exact ungated `backendBSel ... true`. -/
def backendBSelG (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName)
      (γA : ApplyNames) (γB : BNames) (be : Loc) (P : BParams) (W Pk : IProp GF)
      (gic gout : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗
    cmtInvKc γB P W Pk x.2.1 (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
      (pendingOut ρ x.2.2.2) gic gout x.1 Hk Pr ∗
    bkCloseBG (G := G) L (openingGate 2 g.γb γA) bkl γB ∗
    backendRowsBSelG c p cfg lw γl γr k0 Ir L x.2.2.2 ρ γA g bkl x.2.1 x.2.2.1 γB be)

private theorem splitOpenSelG (L : GooseLocalGS GF) (Gg : BNames → Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc) (D : backend.Data)
    (t : Option Ino) (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    newPostKMG Gg γ P W Pk (bootLeft N) b D t Pr Hk ⊢
      newPostKMG Gg γ P W Pk (bootLeftW N) b D t Pr Hk ∗ bOpen γ 1 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold newPostKMG
  iintro ⟨H1, H2, HK, Hr⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hw, Ho⟩
  iframe H1 H2 Hr Ho
  iunfold bootLeftW
  iexact Hw

private theorem bornTagSelG (L : GooseLocalGS GF) (Gg : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isStopChansMG (GF := GF) Gg γ P W Pk b t Pr ⊢ tagIno γ.db t := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold isStopChansMG isStopChansAtMG bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

/-- I-B, I-F, I-L. **Guarded selected-owner fresh `bootstrapBackend` triple on `DataBorn`** (`threshold := 2`):
takes the ungated link's boot part `(writerLink (srvLink γr.raft.raft lw) γr k0 γl).B` (definitionally equal to
`Lk_gated.B`) and `openCertBSelG` (requiring `liveStageR` only at `1 ≤ n`), opens through `bootstrapBackend.specFirstExistSelG`
with internal `Lk_gated` and `openingGate 2`, preserves `openingGate 2` across `CreateMetaBucket` via
`openingGate_createMeta 2`, and returns `backendBSelG`. -/
theorem dataU.bootstrapBackend_holdsB_SelG
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.specFirstExistSelG (GF := GF) (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN) true)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (lw γl : GName)
      (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        isDataStoreUB c img eqD L γd WLb ∗ snapUB c L γd ss ∗ openCertBSelG c L γd ∗
        openLinkB c L (writerLink (srvLink γr.raft.raft lw) γr k0 γl) γr k0 ∗
        (writerLink (srvLink γr.raft.raft lw) γr k0 γl).B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
          (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ isDataStoreOB c img eqD L γd WLb ∗
          snapUB c L γd ss ∗ backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb) ∨
        ⌜err ≠ GoInterface.nil⌝ }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  intro γd ss Q lw γl γr k0 Ir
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
  icases Hl with ⟨%hf, #Hlog, #Hlb, -⟩
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hf' : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 := hf
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hlog' := eHlog $$ Hlog
  let LkG : TLink GF := writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornEntrySel c img eqD L g γd γf (WLb γf) R q.half r odb Q
    $$ Hnc Hs Hv Hpc HpR Hq Hau with ⟨Hnc, Hpc, Hau, %js, %hs, %D0, ⟨%hfile, %hname, %hdata, %hpre⟩, #HpS, Hdbc, Hcp, Hv⟩
  imod empty_dsKBSel L γr'.raft r $$ Hlog' with #Hempty
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod srvLive_alloc (GF := GF) with ⟨%ρ0, Hl0⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out := pendingOut (GF := GF) ρ0 γc
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  let mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF :=
    fun γ0 π0 => pendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo
  let A_in : ApplyNames → IProp GF := fun γ0 =>
    iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let A_out : IProp GF :=
    iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let Qo0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun γ0 _ y => iprop(A_in γ0 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun γ0 _ y => iprop(A_in γ0 ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qo0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun _ _ y => iprop(A_out ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun _ _ y => iprop(A_out ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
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
  have hQu : ∀ (γ0 : ApplyNames) (_ : Option (Nat × Nat × Ino) × Ino),
      ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ((∃ d, Q d ()) ∨ ⌜false = true ∧ odb ≠ none⌝) ⊢ A_in γ0 := by
    intro γ0 _
    iintro ⟨Hv, Hp, Hcu, (HQ | %hx)⟩
    · dsimp only [A_in]; iframe Hv Hcu Hp HQ
    · cases hx.1
  ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
      inv applyN (consInv γ0 TRow.triv LkG) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      dghostVar π0.wr (DFrac.own 1) false -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => A_in γ0) (Qo0 γ0 π0) P W Pk (mf γ0 π0))
      $$ [Hv Hpc Ho Hl0 Hlc Hcap Hau]
  · iintro Hpre Hlc1 %γ0 %π0 #HinvA Hcu0 Hwr0
    ihave Hupd := bornOpenGlue_sel cfg c img eqD L g γd γf (WLb γf) js hs r odb D0 γo γc ρ0
      gic gout γ0 π0 LkG false Q hdata (fun _ => A_in γ0) (hQu γ0)
      $$ Hs HinvA Hv Hpc Hcu0 Hl0 Hwr0 Ho [Hlc Hlc1] Hcap [] [Hau]
    · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
    · iintro !> %hn
      have he : D0 = ∅ := by
        rcases hdata with h | h
        · rw [hn] at h; cases h
        exact h.2
      rw [he, ← hf'.1]
      iexact Hempty
    · iunfold bornClient; ileft; isplitr; · ipureintro; exact hpre
      iExactEq Hau; rfl
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave Hwpl := writer_pending_laws c γc g.γb ρ0 r (γ0.withPh π0) (1 : Qp).half.half
    icases Hwpl with ⟨Hst, Hsy⟩
    dsimp only [mf, pendingMd]
    iapply dataOpen0KC cfg js hs D0 (pendingKB c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half)
      (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl
      (fun _ => A_in γ0) (fun _ => A_in γ0) (Qo0 γ0 π0) (fun _ => .rfl) (fun _ => .rfl) (fun _ => iprop(True))
    iframe Hn0 Hgic Hgout Hupd
    isplitl [Hst]; · iExactEq Hst; rfl
    iExactEq Hsy; rfl
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  have hQtrue : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ BQ γB a ==∗ BQ γB b) :=
    fun _ => by iintro !> %a %b %_ -; imodintro; itrivial
  let G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF :=
    fun γA π0 γB => openingGate 2 g.γb (γA.withPh (futPhys π0 γB))
  ihave #Hlaw := openCertBSelG_bootOpenLawSel c L γd γf γc ρ0 g r (1 : Qp).half.half gic gout γo cfg
    γr k0 lw γl Ir BQ D0 hOn hSave hPut hUR hID hName hSafe hQtrue ⟨hcfg.2.1, hcfg.2.2.1⟩ ⟨hpre.2, hf⟩ hg
    $$ Hcert Hpin Hlog Hlb
  have hS := hspec (monoNatLbOwn g.γb 2) G_f cfg p.N c.cl LkG Ir BQ (fun γ => srvPr γr k0 γ.ph.ls)
    (fun γA π0 Hk => ∀ γB,
      monoNatLbOwn (GF := GF) g.γb 2 ⊢
        srvHkRow (γA.withPh (futPhys π0 γB)) (bootP (storage.openLimit cfg)) γr k0 (Hk γB))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    mf D0 (fun γ0 _ _ => A_in γ0) Qo0 Qs0 Qo0Out Qs0Out (odb ≠ none) hlen hcfg hwb hdbo bootQMono_true
    (bornExistHalf hEx cfg js hs odb D0 hname hdata)
  isimp only [hcl] at Htp
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx Hnew HLB HIr] as %bkl %err Hr
  · iframe Hfg HIr HFx Hnew Hlaw
    iframe #
    isplitr
    · isplitr; · ipureintro; exact hpre.2
      isplitr
      · iintro !> %γ0 %π0 %γB %st Hg
        iapply openingGate_createMeta 2 g.γb (γ0.withPh (futPhys π0 γB)) st $$ Hg
      isplitr; · iintro %_; itrivial
      isplitr
      · iintro %γ0 %π0
        iapply syncFramesSel L cfg c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo js (A_in γ0) ⟨cf, hcf⟩
      iintro !> %γ0 %π0 %γB %io %gx %Hk %b #HinvA Hout Hs0
      let R0 : Option (Nat × Nat × Ino) × Ino → IProp GF := fun y =>
        iprop((ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ()) ∗
          (if b then onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js)
           else onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js)))
      have hIn : openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
          (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk ⊢
        openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
            ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R0 y))
          io (mf γ0 π0) (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk := by
        iintro H
        iunfold openOutM at H; iunfold openOutM
        isimp only [mf, pendingMd] at H
        isimp only [mf, pendingMd]
        icases H with ⟨Hcmt, ⟨%oc, Hq⟩, Hdir⟩
        iframe Hcmt Hdir; iexists oc
        cases b
        · isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨⟨Hv, Hcu, Hpc, HQ⟩, Hn⟩; iframe Hv Hcu Hpc HQ Hn
        · isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨⟨Hv, Hcu, Hpc, HQ⟩, Hn⟩; iframe Hv Hcu Hpc HQ Hn
      have hOut : openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R0 y))
          io (mf γ0 π0) (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk ⊢
        openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
          (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk := by
        iintro H
        iunfold openOutM at H; iunfold openOutM
        isimp only [mf, pendingMd] at H
        isimp only [mf, pendingMd]
        icases H with ⟨Hcmt, ⟨%oc, Hq⟩, Hdir⟩
        iframe Hcmt Hdir; iexists oc
        cases b
        · isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨Hv, ⟨Hpc, HQ⟩, Hn⟩; iframe Hv Hpc HQ Hn
        · isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨Hv, ⟨Hpc, HQ⟩, Hn⟩; iframe Hv Hpc HQ Hn
      ihave Hout := hIn $$ Hout
      iintro Hnc
      imod bornROpen_swap0 c img eqD L g γd γf (WLb γf) js γo γc ρ0 gic gout r odb
          γ0 π0 LkG ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB
          (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR c.cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          cfg.UnsafeNoFsync' R0 io (fun γB => srvPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls) Hk
        $$ Hs HinvA Hout Hs0 Hnc with ⟨Hnc, Hst, Hwr, Hback⟩
      imodintro
      iframe Hnc Hst Hwr
      iintro Hcur4
      imod Hback $$ Hcur4 with Hres
      imodintro
      iapply hOut $$ Hres
    · iExactEq HLB; rfl
  icases Hr with (%he | ⟨%he, %bk, %γ0, %π0, %γA, %cil, %d, %D, %i0, %Hk, Hbk, %hpp, %hHkOk, Hrows, Hnew, Hwb, Hlc1, HlcPin⟩)
  · iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iright; ipureintro; exact he.1
  obtain ⟨hsn, hγA, hdP, hD, -, hprior⟩ := hpp
  have hHkRel : monoNatLbOwn (GF := GF) g.γb 2 ⊢ srvHkRow γA d.P γr k0 (Hk d.γB) := by
    rw [hγA, hdP]; exact hHkOk d.γB
  iintro Hnc
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ Hbk with #Hbk
  iunfold bootBackendRowsQG at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %hbe, H14, H15, Hpath, H17⟩
  isimp only [storage.openOutM, mf, pendingMd] at Hpath
  icases Hpath with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  have hTake : bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0) (oc, i0) ⊢
      A_out ∗ (onFs (nameAtFQJD (dataBkPath cfg) srvRowShare i0 js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 js))) := by
    cases hbeE : bk.beExist' <;> simp only [bootQoS, Qo0Out, Qs0Out, Bool.false_eq_true, ↓reduceIte]
    · iintro ⟨HA, Hn⟩; iframe HA; ileft; iexact Hn
    · iintro ⟨HA, Hn⟩; iframe HA; iright; iframe Hn; ipureintro; exact hprior hbeE
  icases hTake $$ Hq with ⟨⟨Hv, Hpc, HQ⟩, Hname⟩
  isimp only [BQ, Out] at Hci
  let Pk := batchLockInv γA (metaTMR c.cl γA.ph d.γB d.P (Ir d.γB))
  let Pr := srvPr (GF := GF) γr k0 γA.ph.ls
  imod bornROpen_runName_fresh_sel c img eqD L g γd γf (WLb γf) js i0 γo γc ρ0 r odb D0
      (config.snapDirOf cfg.DataDir') htrans hpre.2
    $$ Hs Hv Hpc Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Hn, -, #HsiO, Hvw⟩
  · iExactEq Hname; rfl
  isimp only [mf, pendingMd, BModeF.at, BMode.tagOf] at Hnew
  iunfold bootBackendNewMG at Hnew
  icases Hnew with ⟨Hnk, Hck⟩
  ihave Hck : dghostVar (GF := GF) γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) $$ [Hck]
  · rw [claimOfP_none (bootBackendData_claim0 hD)]; iexact Hck
  icases splitOpenSelG L _ _ _ _ _ _ _ _ _ _ _ $$ Hnk with ⟨Hnk, Hopen⟩
  iunfold newPostKMG at Hnk
  icases Hnk with ⟨#HBS, #HSC, Hnk⟩
  ihave #Htag := bornTagSelG L (G_f γ0 π0 d.γB) d.γB d.P _ _ d.be (some i0) Pr $$ HSC
  ihave #HB := isBackendSG_isBackendG (G_f γ0 π0 d.γB) d.γB d.P _ _ _ _ d.be Pr $$ HBS
  ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hn]
  · iframe Htag; iExactEq Hn; rfl
  ihave #HciA : cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx) Pk i0
      (pendingKB c γc g.γb ρ0 r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
      (pendingOut ρ0 γc) gic gout γo (Hk d.γB) Pr $$ []
  · iExactEq Hci; dsimp only [Pk, Pr]; rw [hγA]; rfl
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
  iunfold backendBSelG
  iexists γf, g, (γo, i0, r, γc), ρ0, γA, d.γB, d.be, d.P, mvcc.api.mvccW d.gx, Pk, gic, gout, Hk d.γB, Pr
  iframe Hpin Hs Hvw HciA
  isplitr; · ipureintro; exact hg
  isplitl [Hopen]
  · iunfold bkCloseBG
    iexists bk, d.P, mvcc.api.mvccW d.gx, Pk, Pr, d.be, some i0
    iframe Hbk Hopen
    isplitr; · ipureintro; exact hbe.1
    isplitr
    · iExactEq HB; dsimp only [G_f, Pk, Pr, BQ]; rw [hγA]
    · iExactEq HSC; dsimp only [G_f, Pk, Pr, BQ]; rw [hγA]
  iunfold backendRowsBSelG
  rw [hcl]
  iexists bk, cil, d, D, gic, gout, γo, Hk d.γB
  iframe Hbk Hck Hdirs
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsn, hD⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17 Hbp]
  · iunfold bootBackendRowsQG
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17
    isplitr; · ipureintro; exact hbe
    isplitr; · iExactEq HciA; rfl
    iexists js; iexact Hbp
  isplitr; · ipureintro; exact hHkRel
  iframe Hwb
  iunfold newPostKMG
  isplitr
  · iExactEq HBS; dsimp only [G_f]; rw [hγA]
  isplitr
  · iExactEq HSC; dsimp only [G_f]; rw [hγA]
  iExactEq Hnk; rfl

end guardedFreshSel

end Perennial.EtcdGrove.etcd_dist.Skel
