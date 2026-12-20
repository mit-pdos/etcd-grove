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
      cmtInvKc γB P W Pk (kbStageB c γc g.γb r) (kbStageIC c g.γb)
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
      isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
      icases Hbody with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk, %γl, %γh, %γc', %nl, %hf, Hrest⟩, Hsn, Hfl⟩
      isimp only [bornModeB, BornPh.mode, dataBodyB]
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

/-- (I-S; WAL lead 63 + T3 `W*` floor carry)
**`dataStoreB_crashCoreN` with the retired floor at the crashed WAL's positive-WAL evidence or `NR' w'`**:
generalizes `dataStoreB_crashCore` to `W* := WLb ∨ NRw` and `□ (NRw -∗ NR w ∗ NR' w')`, returning
`floorRet γf d' (walSyncedIn (walOf w')) ∨ (floorRet γf d' True ∗ NR' w')`, `RestDBwN ... NR' w' L' d'`, and
`floorReg c.γr c.γsd γf` (no standalone `hnb`). Clean specialization at `NRw := False, NR := False, NR' := False`
recovers the clean `RestDBw` + `floorRet (walSyncedIn (walOf w'))` statement. -/
def crashCoreF.law : Prop :=
  ∀ (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) (NRw : IProp GF)
    (NR NR' : Robust.WalAbs → IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw],
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    (∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) →
    (⊢ □ (∀ i D, img L i D -∗ img L' i D)) →
    (⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝)) →
    ∀ (d : DA) (C : List LogEntry) (A A2 : List Nat) (w w' : Robust.WalAbs)
    [Persistent (NR' w')],
    Skel.Model.MOk (P := skelP) C (dataAOf d) A → Skel.Model.walAbsCrashG (walOf w) (walOf w') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let W : Nat → IProp GF := fun j => iprop(WLb j ∨ NRw);
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (NRw -∗ NR w ∗ NR' w') -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) -∗ □ bootOpened g.γb -∗
      skelClb c.γ.cl C -∗ dataStoreB c img eqD L g γd γf W -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      -- (I-S; WAL lead 87) the member's HN wand: the floor's witness gives the WAL's synced record
      □ (floorNz γf -∗ ⌜Skel.Model.walSyncedPos (walOf w)⌝) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ Skel.Model.MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d')⌝ ∗
        (□ ∀ j, ⌜dcur.ren = some j ∨ dcur.prov = some j⌝ -∗ WLb j ∨ NR w) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(floorRet γf d' (walSyncedIn (walOf w')) ∨ (floorRet γf d' True ∗ NR' w'))) ∗
        RestDBwN c img eqD NR' w' L' d' ∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorReg c.γr c.γsd γf)

/-- (I-S; WAL lead 87, lead 89) **`crashCoreF.law` holds**: `dataStoreB_crashCoreN` at `pw := walSyncedIn (walOf w')`,
its `floorPw` from the member's HN wand (the floor's witness gives the WAL's synced record, which survives the crash).
The arms freeze the floor at that evidence (`floorRet_freezeNz`); a rename bound by `NRw` retires it at `True` beside
`NR' w'`. -/
theorem crashCoreF_law_holds : crashCoreF.law (GF := GF) := by
  intro Q L L' V' c img eqD g γd γf SD WLb NRw NR NR' _ _ hQ hSD hImg hDet d C A A2 w w' _ hM hcG
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hcore := dataStoreB_crashCoreN Q L L' V' c img eqD g γd γf SD WLb NRw NR NR' hQ hSD hImg hDet d C A A2 w w'
    hM hcG (walSyncedIn (walOf w')) id
  dsimp only at hcore ⊢
  iintro #Hwlw #Hnr #Hgd #Hop HC HDS Hda HSD Htok Hcd #Hcr #HN
  ihave #Hpw : floorPw γf (walSyncedIn (walOf w')) $$ []
  · iunfold floorPw
    iintro !> Hn
    ihave %hp := HN $$ Hn
    ipureintro; exact walSyncedIn_of_pos_crash hp hcG
  iapply hcore $$ Hwlw Hnr Hgd Hop HC HDS Hda HSD Htok Hcd Hcr Hpw

/-- **The born store's `dataStoreR_crash.spec` from `dataKeepB`**: unpacks `bootClosed g.γb` from `DS`, and
specializes `crashCoreF.law` at `NRw := False, NR := False, NR' := False`, with the member's HN wand. -/
theorem dataBorn_crash_holds (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hcore : crashCoreF.law (GF := GF)) (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataStoreR_crash.spec (skelK (GF := GF) c.γ.cl) γd SD WLb (floorNz γf)
      (dataKeepB c img eqD L g γd γf (fun j => iprop(WLb j ∨ False))) (dataTokB L g)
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
  ihave #HnrF : □ (iprop(False) -∗ iprop(False) ∗ iprop(False)) $$ []
  · iintro !> %hF; exact hF.elim
  imod hcore Q L L' V' c img eqD g γd γf SD WLb iprop(False) (fun _ => iprop(False)) (fun _ => iprop(False))
      hQ hSD hImg hDet d C A A2 w w' hM hcG
      $$ Hwlw' HnrF Hgd Hop HC HDS Hda HSD Htok Hcd Hcr HN with ⟨%dcur, %d', %C', HC', %hok, #Hrp, HretArm, Hdr, Hreg⟩
  icases HretArm with (#Hret | ⟨-, %hF⟩)
  rotate_left
  · exact hF.elim
  ihave Hdr : RestDBw c img eqD w' L' d' $$ [Hdr]
  · iExactEq Hdr; rfl
  ihave Hdr := restDBwF_pack c img eqD w' L L' d' γf $$ [Hdr Hreg]
  · iframe Hdr Hret Hreg
  imodintro
  iexists dcur, d', C'
  iframe HC' Hdr
  isplitr; · ipureintro; exact hok
  iintro !> %j %hj
  icases Hrp $$ %j %hj with (H | %hF)
  · iexact H
  · exact hF.elim

/-- **The born store's `dataStoreR_crashN.spec` from `dataKeepB` at `W* := WLb ∨ NRw`** (codex-1 #92 7680952183,
7681414793, 7682622996): unpacks `bootClosed g.γb` from `DS`, delegates to `crashCoreF.law` (NO standalone `hnb`),
and outputs both the joint rename/provenance bound `WLb j ∨ NR w` and the floor-carrying at-rest store
`RestDBwFN ... NR' w' L' d'`. -/
theorem dataBorn_crashN_holds (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hcore : crashCoreF.law (GF := GF))
    (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) (NRw : IProp GF)
    (NR NR' : Robust.WalAbs → IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw] [∀ w', Persistent (NR' w')]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ w w', Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (NRw -∗ NR w ∗ NR' w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataStoreR_crashN.spec (skelK (GF := GF) c.γ.cl) γd SD WLb NR (floorNz γf)
      (dataKeepB c img eqD L g γd γf (fun j => iprop(WLb j ∨ NRw))) (dataTokB L g)
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
      (fun w' d' => RestDBwFN c img eqD NR' w' L' d') := by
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
  ihave #Hnr := hNR w w' hcG
  imod hcore Q L L' V' c img eqD g γd γf SD WLb NRw NR NR' hQ hSD hImg hDet d C A A2 w w' hM hcG
      $$ Hwlw' Hnr Hgd Hop HC HDS Hda HSD Htok Hcd Hcr HN with ⟨%dcur, %d', %C', HC', %hok, #Hrp, HretArm, Hdr, Hreg⟩
  ihave Hdr := restDBwFN_pack c img eqD NR' w' L L' d' γf $$ [Hdr HretArm Hreg]
  · iframe Hdr HretArm Hreg
  imodintro
  iexists dcur, d', C'
  iframe HC' Hdr
  isplitr; · ipureintro; exact hok
  iintro !> %j %hj
  iapply Hrp
  ipureintro; exact hj

/-- **Unconditional torn-arm `dataStoreR_crashN.spec` (NO `crashCoreF.law` hole!)**: when `NR' w'` is already in hand
(the torn two-crash round-trip), `dataStoreB_crashCoreN` already supplies `floorRet γf d' True`, which pairs with
`NR' w'` into `floorRestWN`'s right disjunct to form `RestDBwFN` with zero unproved premises. -/
theorem dataBorn_crashN_torn_uncond (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (SD WLb : Nat → IProp GF) (NRw : IProp GF)
    (NR NR' : Robust.WalAbs → IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw] [∀ w', Persistent (NR' w')]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (w w' : Robust.WalAbs) (d : DA) (C : List LogEntry) (A A2 : List Nat)
    (hM : Skel.Model.MOk (P := skelP) C (dataAOf d) A)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w'))
    (hNR : ⊢ □ (NRw -∗ NR w ∗ NR' w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ NR' w' -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗
      dataKeepB c img eqD L g γd γf (fun j => iprop(WLb j ∨ NRw)) -∗
      dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗
      dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ Skel.Model.MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d')⌝ ∗
        (□ ∀ j, ⌜dcur.ren = some j ∨ dcur.prov = some j⌝ -∗ WLb j ∨ NR w) ∗
        RestDBwFN c img eqD NR' w' L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hnr' #Hwlw HC #HDS Hda #HSD Htok Hcd #Hcr
  iunfold dataKeepB at HDS
  icases HDS with ⟨#HDS, #Hcl⟩
  ihave #Hgd : □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) $$ []
  · iintro !> -; iexact Hcl
  ihave #Hop : □ bootOpened g.γb $$ []
  · iintro !>; iapply bootOpened_of_closed g.γb $$ Hcl
  ihave #Hnr := hNR
  imod dataStoreB_crashCoreN Q L L' V' c img eqD g γd γf SD WLb NRw NR NR' hQ hSD hImg hDet d C A A2 w w' hM hcG
      True (fun _ => trivial)
      $$ Hwlw Hnr Hgd Hop HC HDS Hda HSD Htok Hcd Hcr [] with ⟨%dcur, %d', %C', HC', %hok, #Hrp, #HretArm, Hdr, Hreg⟩
  · iapply floorPw_true
  ihave #Hret : floorRet γf d' True $$ []
  · icases HretArm with (#H | ⟨#H, -⟩) <;> iexact H
  ihave Hdr := restDBwFN_pack c img eqD NR' w' L L' d' γf $$ [Hdr Hreg]
  · iframe Hdr Hreg; iright; iframe Hret Hnr'
  imodintro
  iexists dcur, d', C'
  iframe HC' Hdr
  isplitr; · ipureintro; exact hok
  iintro !> %j %hj
  iapply Hrp
  ipureintro; exact hj

/-- **Unconditional torn-above-commit two-crash round-trip test for arbitrary non-trivial `NR`** (codex-1 #92
7681414793, 7682622996): starting at rest in generation `L0` with `NR L0 w0` and `RestDBwFN` (NO `WDOk`, NO
standalone `hnb`, NO `crashCoreF.law`), opens via `dataOpenB_boot_pinN` at `W* := WLb ∨ NRw`, crashes once into
`L1` (`RestDBwFN ... (NR L1) w1 L1 d1`), re-opens via `dataOpenB_boot_pinN` in `L1` (still without `WDOk`), and
crashes a second time into `L2` (`RestDBwFN ... (NR L2) w2 L2 d2`). -/
theorem dataBorn_torn_two_crash_roundtrip
    (Q01 Q12 : OsState → OsState → Prop) (L0 L1 L2 : GooseLocalGS GF) (V1 V2 : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γd0 γd1 : GName) (d0 : DA) (C0 : List LogEntry) (A0 A0' A1' : List Nat) (w0 w0c w1 w1c w2 : Robust.WalAbs)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (NR : GooseLocalGS GF → Robust.WalAbs → IProp GF)
    (NRw : GooseLocalGS GF → GName → IProp GF)
    [∀ L γf j, Timeless (WLb L γf j)] [∀ L γf, Timeless (NRw L γf)] [∀ L w, Persistent (NR L w)]
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hQ01 : ∀ st st', Q01 st st' → bbolt.BoltCrashDb st st')
    (hQ12 : ∀ st st', Q12 st st' → bbolt.BoltCrashDb st st')
    (hImg01 : ⊢ □ (∀ i D, img L0 i D -∗ img L1 i D))
    (hImg12 : ⊢ □ (∀ i D, img L1 i D -∗ img L2 i D))
    (hDet1 : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L1 k D1 -∗ img L1 k D2 -∗ ⌜eqD D1 D2⌝))
    (hDet2 : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L2 k D1 -∗ img L2 k D2 -∗ ⌜eqD D1 D2⌝))
    (hboot : ∀ L γf w j, Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)) →
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ⊢ walBootPin (GF := GF) γf w -∗ WLb L γf j)
    (hbootNR : ∀ L γf w, letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      walBootPin (GF := GF) γf w ∗ NR L w ⊢ NRw L γf)
    (hNR01 : ∀ γf w w', Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (NRw L0 γf -∗ NR L0 w ∗ NR L1 w'))
    (hNR12 : ∀ γf w w', Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (NRw L1 γf -∗ NR L1 w ∗ NR L2 w'))
    (hnr0 : ¬ noRecord w0) (hnr1 : ¬ noRecord w1)
    -- (WAL lead 89) the opens' synced records (`dataOpenB_boot_pinN`'s `hsy`, lead 86)
    (hsy0 : walSyncedIn (walOf w0)) (hsy1 : walSyncedIn (walOf w1))
    (hM0 : Skel.Model.MOk C0 (dataAOf d0) A0)
    (hc01 : Skel.Model.walAbsCrashG (walOf w0c) (walOf w1))
    (hc12 : Skel.Model.walAbsCrashG (walOf w1c) (walOf w2)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L0⟩;
    ⊢ NR L0 w0 -∗
      NR L1 w1 -∗
      NR L2 w2 -∗
      RestDBwFN c img eqD (NR L0) w0 L0 d0 -∗
      skelClb c.γ.cl C0 -∗
      dataAbsU (hG := ⟨G, atCtxD L0⟩) γd0 (1 : Qp).half d0 -∗
      dataAbsU (hG := ⟨G, atCtxD L0⟩) γd0 (1 : Qp).half d0 -∗
      (∀ γf0,
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L0⟩;
          iprop(□ ∀ j, WLb L0 γf0 j -∗
            ⌜Skel.Model.walDurCommitGe (walOf w0c) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w0c))⌝)) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L0⟩;
          iprop(□ ∀ j, ⌜j ∈ A0'⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf0) j))) -∗
      ((∃ R, dataInU L0 L1 Q01 R c.dd V1) ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L0)) (gooseIdIssueGS (L := atCtxD L1))) -∗
      crashed (hC := (atCtxD L0).goose_crashGS) -∗
      (∀ (d1 : DA) (C1 : List LogEntry),
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L1⟩;
          iprop(dataAbsU (hG := ⟨G, atCtxD L1⟩) γd1 (1 : Qp).half d1 ∗
          dataAbsU (hG := ⟨G, atCtxD L1⟩) γd1 (1 : Qp).half d1 ∗
          ∀ γf1,
            (□ ∀ j, WLb L1 γf1 j -∗
              ⌜Skel.Model.walDurCommitGe (walOf w1c) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w1c))⌝) ∗
            (□ ∀ j, ⌜j ∈ A1'⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf1) j)))) -∗
      ((∃ R, dataInU L1 L2 Q12 R c.dd V2) ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L1)) (gooseIdIssueGS (L := atCtxD L2))) -∗
      crashed (hC := (atCtxD L1).goose_crashGS) ={⊤}=∗
      ∃ (dcur1 d1 dcur2 d2 : DA) (C1 C2 : List LogEntry),
        skelClb c.γ.cl C2 ∗
        ⌜C0 <+: C1 ∧ C1 <+: C2 ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur1) (dataAOf d1) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur2) (dataAOf d2)⌝ ∗
        RestDBwFN c img eqD (NR L2) w2 L2 d2 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L0⟩
  iintro #Hnr0 #Hnr1 #Hnr2 Hrd0 #Hcl0 Hda0 Hda0m Hw0 Hcd01 #Hcr0 Hgen1 Hcd12 #Hcr1
  have hImg0 : ∀ D, d0.db = some D → Skel.Model.Img skelP C0 (dataOf D) := fun D hD =>
    hM0.1.1 (dataOf D) (durOut_dataAOf.2 ⟨D, .inl hD, rfl⟩)
  have hA0 : ∀ j, j ∈ A0 → j = 0 ∨ (∃ D, d0.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d0.snaps !! j ≠ none := by
    intro j hj
    rcases hM0.2.2.2.1 j hj with hdb | ⟨D, hsn⟩
    · rcases hdd : d0.db with _ | D
      · exact absurd (by simp [dataAOf, hdd]) hM0.2.2.1
      · right; left; refine ⟨D, rfl, ?_⟩
        simpa [dataOf] using hdb (dataOf D) (durOut_dataAOf.2 ⟨D, .inl hdd, rfl⟩)
    · right; right
      simp only [dataAOf, Option.map_eq_some_iff] at hsn
      rcases hsn with ⟨a, ha, -⟩; simp [ha]
  have hdbw0 : d0.db = none → noRecord w0 := fun h => absurd (by simp [dataAOf, h]) hM0.2.2.1
  -- Generation 0 open (under `NR L0 w0`, NO `WDOk`)
  imod dataOpenB_boot_pinN c img eqD L0 ⊤ γd0 d0 C0 (· ∈ A0) (WLb L0) (NR L0) (NRw L0) w0 hfs hdf
      hImg0 hA0 (fun h => absurd h hnr0) hdbw0 (fun _ => hsy0) (by iintro _; ipureintro; exact hnr0)
      (fun γf j hj => hboot L0 γf w0 j hj) (fun γf => hbootNR L0 γf w0)
      $$ [] Hrd0 Hcl0 Hda0
      with ⟨%γf0, %g0, -, -, -, #Hclb0, #HDS0, Htok0, -, -, -⟩
  · iright; iexact Hnr0
  ihave #Hclosed0 := Hclb0 $$ %hnr0
  icases Hw0 $$ %γf0 with ⟨#Hwlw0, #Hsd0⟩
  -- 1st crash: L0 → L1 (unconditional `dataBorn_crashN_torn_uncond` at `W* := WLb ∨ NRw`)
  imod dataBorn_crashN_torn_uncond Q01 L0 L1 V1 c img eqD g0 γd0 γf0
      (fun j => Robust.SDK (bkImage.srvSnapSd c.γsd γf0) j) (WLb L0 γf0) (NRw L0 γf0) (NR L0) (NR L1)
      hQ01 (fun _ => .rfl) hImg01 hDet1 w0c w1 d0 C0 A0 A0' hM0 hc01 (hNR01 γf0 w0c w1 hc01)
      $$ Hnr1 Hwlw0 Hcl0 [] Hda0m Hsd0 Htok0 Hcd01 Hcr0 with ⟨%dcur1, %d1, %C1, Hcl1, %hok1, -, Hrd1⟩
  · iunfold dataKeepB; iframe HDS0 Hclosed0
  -- Generation 1 open (under `NR L1 w1`, STILL NO `WDOk`)
  icases Hgen1 $$ %d1 %C1 with ⟨Hda1, Hda1m, Hw1⟩
  have hM1 : Skel.Model.MOk C1 (dataAOf d1) [] := by
    have hcrM := Skel.Model.MOk_crash hok1.2.1 hok1.2.2
    exact Skel.Model.MOk_sub (fun _ h => by cases h) hcrM
  have hImg1 : ∀ D, d1.db = some D → Skel.Model.Img skelP C1 (dataOf D) := fun D hD =>
    hM1.1.1 (dataOf D) (durOut_dataAOf.2 ⟨D, .inl hD, rfl⟩)
  have hdbw1 : d1.db = none → noRecord w1 := fun h => absurd (by simp [dataAOf, h]) hM1.2.2.1
  haveI : Persistent (skelClb (GF := GF) c.γ.cl C1) := skelClb_persistent c.γ.cl C1
  icases Hcl1 with #Hcl1
  imod dataOpenB_boot_pinN c img eqD L1 ⊤ γd1 d1 C1 (· ∈ ([] : List Nat)) (WLb L1) (NR L1) (NRw L1) w1 hfs hdf
      hImg1 (fun _ h => by cases h) (fun h => absurd h hnr1) hdbw1 (fun _ => hsy1) (by iintro _; ipureintro; exact hnr1)
      (fun γf j hj => hboot L1 γf w1 j hj) (fun γf => hbootNR L1 γf w1)
      $$ [] Hrd1 Hcl1 Hda1
      with ⟨%γf1, %g1, -, -, -, #Hclb1, #HDS1, Htok1, -, -, -⟩
  · iright; iexact Hnr1
  ihave #Hclosed1 := Hclb1 $$ %hnr1
  icases Hw1 $$ %γf1 with ⟨#Hwlw1, #Hsd1⟩
  -- 2nd crash: L1 → L2 (unconditional `dataBorn_crashN_torn_uncond` at `W* := WLb ∨ NRw`)
  imod dataBorn_crashN_torn_uncond Q12 L1 L2 V2 c img eqD g1 γd1 γf1
      (fun j => Robust.SDK (bkImage.srvSnapSd c.γsd γf1) j) (WLb L1 γf1) (NRw L1 γf1) (NR L1) (NR L2)
      hQ12 (fun _ => .rfl) hImg12 hDet2 w1c w2 d1 C1 [] A1' hM1 hc12 (hNR12 γf1 w1c w2 hc12)
      $$ Hnr2 Hwlw1 Hcl1 [] [Hda1m] [] Htok1 Hcd12 Hcr1 with ⟨%dcur2, %d2, %C2, Hcl2, %hok2, -, Hrd2⟩
  · iunfold dataKeepB; iframe HDS1 Hclosed1
  · iExactEq Hda1m; rfl
  · iintro !> %j %hj; ihave #H := Hsd1 $$ %j %hj; iExactEq H; rfl
  imodintro
  iexists dcur1, d1, dcur2, d2, C1, C2
  iframe Hcl2 Hrd2
  ipureintro
  exact ⟨hok1.1, hok2.1, hok1.2.2, hok2.2.2⟩

/-- **The born store's handover at `Start` at `W* := walLbN NR L` (`dataBorn_handoverN`)**:
produces `dataStoreR_crashN.spec` at `RestDBwFN ... NR'`, `codeDFB ... (walLbN NR L)`, and `walPinPend γf`. -/
theorem dataBorn_handoverN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (hcore : crashCoreF.law (GF := GF))
    (NR : Robust.WalAbs → IProp GF) (NR' : GooseLocalGS GF → Robust.WalAbs → IProp GF)
    [∀ w, Persistent (NR w)] [∀ w, Timeless (NR w)] [∀ L' w', Persistent (NR' L' w')]
    (γd : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : backend.BNames) (i0 : Fs.Ino)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ (L' : GooseLocalGS GF) (γf : GName) (w w' : Robust.WalAbs),
      Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (nrBOf NR L γf -∗ NR w ∗ NR' L' w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ isDataStoreOB c img eqD L γd (walLbN NR L) -∗
      backendHoB c img eqD L γd bk Lk Ir cfg γB i0 (walLbN NR L) -∗
      PreDB L γd ={E}=∗
      ∃ (γf : GName) (DS tokD : IProp GF),
        ⌜Persistent DS ∧
          ∀ (L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (V' : Hist),
            (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
            dataStoreR_crashN.spec (skelK (GF := GF) c.γ.cl) γd (SD γf) (walLbF (P := skelP) walOf γf) NR (floorNz γf)
              DS tokD
              iprop((∃ R, dataInU L L' Q R c.dd V') ∗
                idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
              (fun w' d' => RestDBwFN c img eqD (NR' L') w' L' d')⌝ ∗
        DS ∗ tokD ∗
        codeDFB c img eqD L γd γf (walLbN NR L γf) bk ∗
        (walPinPend γf ∗ runPermitB γf) ∗ ∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ := by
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
  iexists γf, dataKeepB c img eqD L g γd γf (walLbN NR L γf), dataTokB L g
  isplitr
  · ipureintro
    refine ⟨inferInstance, fun L' Q V' hQ => ?_⟩
    exact dataBorn_crashN_holds Q L L' V' c img eqD hcore g γd γf (SD γf)
      (walLbF (P := skelP) walOf γf) (nrBOf NR L γf) NR (NR' L')
      hQ (hSD γf) (hImg L') (hDet L') (hNR L' γf)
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
