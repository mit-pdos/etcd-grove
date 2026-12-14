/- Lean-first (no Rocq counterpart).

**The born data store's narrowing (`2 → 3`) and fresh handover (`ImgR.dataHandover.spec` / `fresh_handover`)**
(X04 hole #9 / Step 2 of switching `X04.member` from `FDU` to `DataBorn` + `RestDBw`; I-B, I-L, I-S, I-F).

* `dataBorn_narrow`: credit-free (`|={⊤}=>`) narrowing of `DataBorn`'s two-share stage counter `g.γb` from `2 → 3`
  (minting persistent `bootClosed g.γb`), opening `dataBN` via `notCrashed` and `cmtN` via `cmtInvKc_upd_KB_open`
  (when `n = 2`, applying `kbStageB_narrow` with the caller's `srvImageOn` observation of `(Dl, Dn)`; when `n ≥ 3`,
  reading `bootClosed g.γb` directly).
* `dataBorn_crash_holds`: `dataStoreR_crash.spec` for `DS := dataStoreB … ∗ bootClosed g.γb` (persistent) and
  `tokD := dataTokB L g`, directly from `dataStoreB_crashCore` (`DataBornCrash.lean`) and `bootOpened_of_closed`.
  Carrying `bootClosed g.γb` inside the persistent keep `DS` lets the pure `ImgR.dataCrash` property read it at crash
  time without requiring a global Iris derivation `⊢ bootClosed g.γb`.
* `dataBorn_handover`: turns `isDataStoreOB ∗ backendHoB ∗ PreDB` into `∃ γf DS tokD, ⌜Persistent DS ∧ …⌝ ∗ DS ∗
  tokD ∗ codeDFB … ∗ walPinPend γf` (the exact shape of `ImgR.dataHandover.spec`).
* `dataBorn_dataHandover_spec`: packages `dataBorn_handover` as `ImgR.dataHandover.spec R` for any `R : ImgR GF`
  whose fresh/born data slots match `DataBornFreshUI` + `ImgRCode.codeDFM` + `RestDBw` + `walLbF` + `walPinPend`.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalFloorNz

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section narrow
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Credit-free narrowing (`2 → 3`) on `DataBorn`, minting `bootClosed g.γb`** (over `cmtInvLastR` at any
`(Hk, Pr)`): opens `dataBN` via `notCrashed` (timeless `dataRepB`), reads `2 ≤ n` from `monoNatLbOwn g.γb 2`
(`finShotB_U`); if `n = 2`, opens `cmtN` via `backend.cmtInvKc_updKB_open` (framing `Last Dc` unchanged), runs the
caller's `srvImageOn` observation on `(Dl, Dn)`, and applies `kbStageB_narrow`; if `n ≥ 3`, reads `bootClosed g.γb`
directly. -/
theorem dataBorn_narrow (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc : GName) (g : DataGB) (u : Nat)
    (rp : GName × Ino × Option Nat × GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (R : IProp GF)
    (hobs : ∀ Dl Dn : backend.Data,
      letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ⊢ kbStageB c γc g.γb r Dl Dn -∗ R ={((⊤ \ ↑dataBN) \ ↑cmtN)}=∗
        kbStageB c γc g.γb r Dl Dn ∗ R ∗ srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) -∗
      monoNatLbOwn g.γb 2 -∗
      cmtInvKc γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk Pr -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ R ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) ∗ bOpen γB q ∗
      notCrashed (hC := (atCtxD L).goose_crashGS) ∗ R ∗ bootClosed g.γb := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hlb2 #Hci Ho Hnc HR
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
    imod backend.cmtInvKc_updKB_open γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk Pr q
        (⊤ \ ↑dataBN) hsubCmt
        iprop(monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ R)
        iprop(monoNatAuthOwn g.γb (1 : Qp).half 3 ∗ R ∗ bootClosed g.γb)
        (fun Dl Dn => by
          iintro HK ⟨Hbit, HR⟩
          imod hobs Dl Dn $$ HK HR with ⟨HK, HR, #Hil, #Hin⟩
          imod kbStageB_narrow c γc g.γb r Dl Dn $$ Hbit HK Hil Hin with ⟨Hbit, HK, #Hcl⟩
          imodintro
          iframe HK Hbit HR Hcl)
        $$ Hci Ho Hnc [Hbit HR] with ⟨Ho, Hnc, Hbit, HR, #Hcl⟩
    · iframe Hbit HR
    -- `preFinB g.γpf g.γb 2` has `token g.γpf ∗ monoNatLbOwn g.γb 2` (since `¬ 2 < 2`), so it holds at `3` too
    ihave Hpf3 : preFinB g.γpf g.γb 3 $$ [Hpf]
    · iunfold preFinB at Hpf
      icases Hpf with (Ht | %h2)
      · iunfold preFinB; ileft; iexact Ht
      · exact absurd h2 (by omega)
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf3 Hv2 Htr Hbody] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists 3
      iframe Hbit Hpf3
      iexists BornPh.run u rp
      isimp only [dataBodyB] at Hbody
      icases Hbody with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk, %γl, %γh, %γc', %nl, %hf, Hrest⟩, Hsn, Hfl⟩
      isimp only [dataBodyB]
      iframe Hv2 Htr Hsn Hfl
      isplitr; · ipureintro; exact hpr
      iexists R, jd, jm, js, i0', hd, hm, hs, γt', γk, γl, γh, γc', nl
      iframe Hrest
      ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by decide⟩
    imodintro
    iframe Hv Ho Hnc HR Hcl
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
      iexists BornPh.run u rp
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hv Ho Hnc HR Hcl

end narrow

section handover
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The born store's live keep at `bootClosed`**: `dataStoreB … ∗ bootClosed g.γb` (persistent). -/
def dataKeepB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(dataStoreB c img eqD L g γd γf WLb ∗ bootClosed g.γb)

instance dataKeepB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) : Persistent (dataKeepB (G := G) c img eqD L g γd γf WLb) := by
  unfold dataKeepB; infer_instance

/-- (I-S; WAL lead 63, named premise until WAL lead 55's arm switch on WAL lead 59's floor row, #92 7679556572)
**`dataStoreB_crashCore` with the retired floor at the crashed WAL's positive-WAL evidence**: the same statement, its
`floorRet γf d' True` at `pw := walSyncedIn (walOf w')` (`floorRet_freezeAt` with the floor row's `0 < f → □ HN`).
Producer: 55's main core (`theorem crashCoreF_law_holds`); consumer: `dataBorn_crash_holds`. -/
def crashCoreF.law : Prop :=
  ∀ (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)],
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    (∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) →
    (⊢ □ (∀ i D, img L i D -∗ img L' i D)) →
    (⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝)) →
    ∀ (d : DA) (C : List LogEntry) (A A2 : List Nat) (w w' : Robust.WalAbs),
    Skel.Model.MOk (P := skelP) C (dataAOf d) A → Skel.Model.walAbsCrashG (walOf w) (walOf w') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) -∗ □ bootOpened g.γb -∗
      skelClb c.γ.cl C -∗ dataStoreB c img eqD L g γd γf WLb -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      -- (I-S; WAL lead 87) the member's HN wand: the floor's witness gives the WAL's synced record
      □ (floorNz γf -∗ ⌜Skel.Model.walSyncedPos (walOf w)⌝) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ Skel.Model.MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d')⌝ ∗
        (□ ∀ j, ⌜dcur.ren = some j ∨ dcur.prov = some j⌝ -∗ WLb j) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorRet γf d' (walSyncedIn (walOf w'))) ∗
        RestDBw c img eqD w' L' d' ∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorReg c.γr c.γsd γf)

/-- (I-S; WAL lead 87) **`crashCoreF.law` holds**: `dataStoreB_crashCore`, whose arms freeze the floor at the
crashed WAL's evidence (`floorRet_freezeNz`). -/
theorem crashCoreF_law_holds : crashCoreF.law (GF := GF) := by
  intro Q L L' V' c img eqD g γd γf SD WLb _ hQ hSD hImg hDet d C A A2 w w' hM hcG
  exact dataStoreB_crashCore Q L L' V' c img eqD g γd γf SD WLb hQ hSD hImg hDet d C A A2 w w' hM hcG

/-- **The born store's `dataStoreR_crash.spec` from `dataKeepB`**: unpacks `bootClosed g.γb` from `DS` (giving
`bootOpened g.γb` via `bootOpened_of_closed` and `□ (⌜¬ noRecord w'⌝ → bootClosed g.γb)` unconditionally), and
delegates to `dataStoreB_crashCore`. -/
theorem dataBorn_crash_holds (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hcore : crashCoreF.law (GF := GF)) (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataStoreR_crash.spec (skelK (GF := GF) c.γ.cl) γd SD WLb (floorNz γf)
      (dataKeepB c img eqD L g γd γf WLb) (dataTokB L g)
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
      (fun w' d' => RestDBwF c img eqD w' L' d') := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro w w' d C A A2 hM hcG
  dsimp only [skelK]
  iintro #Hwlw #HN HC #HDS Hda #HSD Htok Hcd #Hcr
  iunfold dataKeepB at HDS
  icases HDS with ⟨#HDS, #Hcl⟩
  ihave #Hgd : □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) $$ []
  · iintro !> -; iexact Hcl
  ihave #Hop : □ bootOpened g.γb $$ []
  · iintro !>; iapply bootOpened_of_closed g.γb $$ Hcl
  ihave #Hwlw' : □ ∀ j, WLb j -∗
      ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝ $$ []
  · iintro !>; iexact Hwlw
  imod hcore Q L L' V' c img eqD g γd γf SD WLb hQ hSD hImg hDet d C A A2 w w' hM hcG
      $$ Hwlw' Hgd Hop HC HDS Hda HSD Htok Hcd Hcr HN with ⟨%dcur, %d', %C', HC', %hok, #Hrp, #Hret, Hdr, Hreg⟩
  ihave Hdr := restDBwF_pack c img eqD w' L L' d' γf $$ [Hdr Hreg]
  · iframe Hdr Hret Hreg
  imodintro
  iexists dcur, d', C'
  iframe HC' Hdr
  isplitr; · ipureintro; exact hok
  iintro !> %j %hj
  iapply Hrp
  ipureintro; exact hj

/-- **The born store's handover at `Start` (`ImgR.dataHandover.spec`'s core)**: from `isDataStoreOB`, `backendHoB`
(holding `codeDFB`'s pieces and `bootClosed g.γb`), and `PreDB` (holding `dataTokB L g` and `walPinPend γf`),
equates `(γf, g)` via `bornPinD_agree` / `gnAtB_agree`, and returns `γf`, `DS := dataKeepB …`, `tokD := dataTokB L g`,
its `dataStoreR_crash.spec` for every `(L', Q, V')`, `codeDFB`, and `walPinPend γf`. -/
theorem dataBorn_handover (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (hcore : crashCoreF.law (GF := GF))
    (γd : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : backend.BNames) (i0 : Fs.Ino)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ isDataStoreOB c img eqD L γd -∗
      backendHoB c img eqD L γd bk Lk Ir cfg γB i0 -∗
      PreDB L γd ={E}=∗
      ∃ (γf : GName) (DS tokD : IProp GF),
        ⌜Persistent DS ∧
          ∀ (L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (V' : Hist),
            (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
            dataStoreR_crash.spec (skelK (GF := GF) c.γ.cl) γd (SD γf) (walLbF (P := skelP) walOf γf) (floorNz γf)
              DS tokD
              iprop((∃ R, dataInU L L' Q R c.dd V') ∗
                idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
              (fun w' d' => RestDBwF c img eqD w' L' d')⌝ ∗
        DS ∗ tokD ∗
        codeDFB c img eqD L γd γf (walLbF (P := skelP) walOf γf) bk ∗
        walPinPend γf ∗ ∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro _ Hho Hpre
  iunfold backendHoB at Hho
  icases Hho with ⟨%γf, %g, %x, #Hbd, %hgn, #HDS, Hv, #Hx, Hbh, #Hcl, -, -⟩
  iunfold PreDB at Hpre
  icases Hpre with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, Hpend, Hwb⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  imodintro
  iexists γf, dataKeepB c img eqD L g γd γf (walLbF (P := skelP) walOf γf), dataTokB L g
  isplitr
  · ipureintro
    refine ⟨inferInstance, fun L' Q V' hQ => ?_⟩
    exact dataBorn_crash_holds Q L L' V' c img eqD hcore g γd γf (SD γf) (walLbF (P := skelP) walOf γf)
      hQ (hSD γf) (hImg L') (hDet L')
  isplitr
  · iunfold dataKeepB; iframe HDS Hcl
  iframe Htok Hpend
  isplitr [Hwb]
  · iunfold codeDFB
    iexists g, x, γB, 0
    iframe HDS Hv Hbh
  icases Hwb with ⟨%w0, #Hb0, %hw0⟩
  iexists w0; iframe Hb0; ipureintro; exact hw0.2

end handover

end Skel
end etcd_dist
end EtcdGrove
end Perennial
