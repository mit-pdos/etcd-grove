/- Lean-first (no Rocq counterpart).

**Fresh member's initial quarter-share producer-consumer connection** (I-B, I-L, I-S, I-F; codex-1 #92 7689713610):
Proves the smallest end-to-end connection showing that a fresh member deposits its outgoing `1/4` of `γA.cur`
into the first backend's `pendingKB` (`bornOpenGlue_sel` at `isRestart := false` + `bornROpen_swap0` at `SetBackend`),
carries `owner = some ρ` and `pendingGuard γA γA.ph (1/4)` untouched through fresh `.ropen → .running`, `Finalize`
(`< 2 → 2`), and narrowing (`2 → 3`), and retrieves full `applyThread γA s` (`1/2`) on first live retirement
(`writer_pending_sync`):

* `bornROpen_run_fresh_sel` / `bornROpen_runName_fresh_sel`: fresh twin of `bornROpen_run_closed_sel` for
  `bkPreImageU D` (stage `< 3`, no `bootClosed g.γb` required, using `monoNatLbOwn_0` as in `DataBornSync`),
  transferring `ropenPinB … (some ρ)` + `£ 1` directly into `runPinB … (some ρ)` at `.running none none 0 … false (some ρ)`.
* `dataBorn_finalize_stage_sel`: selected-owner twin of `dataBorn.finalize_stage` (`< 2 → 2`) over `pendingKB`
  and `BornPh.running … (some ρ)`, borrowing `srvLive ρ` from `runPinB` inside `dataBN` to unwrap `pendingKB` via
  `writer_current` while framing `pendingGuard γA π q` untouched.
* `dataBorn_narrow_sel`: selected-owner twin of `dataBorn_narrow` (`2 → 3`, minting `bootClosed g.γb`) over
  `pendingKB` and `BornPh.running … (some ρ)`, borrowing `srvLive ρ` from `runPinB` inside `dataBN` and framing
  `pendingGuard γA π q` untouched.
* `fresh_boot_to_narrow_sel`: composes `bornROpen_runName_fresh_sel` → `dataBorn_finalize_stage_sel` →
  `dataBorn_narrow_sel` from the post of `bornROpen_swap0`, producing `bootClosed g.γb`, `bornRunCode … (some ρ)`
  (compatible with `bornActive`), and framed `applyThreadQ γA (1/4) s`.
* `fresh_retire_quarter_sel`: connects the post of `fresh_boot_to_narrow_sel` directly into `writer_pending_sync`
  at the first live replacement, retiring `ρ` (`srvRetired ρ`) and recovering full `applyThread γA s` (`1/2`).

Defs tier: zero `proof`-tier or `linking`-tier imports; default callers untouched. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

/-! ### Part 1: Fresh selected-owner `.ropen (some ρ) → .running (some ρ)` (stage `< 3`, `bkPreImageU D`) -/

section freshRunSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem fresh_sel_handles_mask : (↑dataHNB : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataBN_dataHNB q ⟨hn, hq⟩⟩

private theorem fresh_sel_dir_mask : (↑snapDirN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h : (↑dataBN : CoPset) ## ↑snapDirN := by
    unfold dataBN snapDirN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

private theorem fresh_sel_sync_saved (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (d : DA)
    (eqD : backend.Data → backend.Data → Prop) (M : GMap w64 backend.Data) (E : GMap w64 Unit)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hmap : ∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
      ∃ (k : w64) (V : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some V ∧ eqD V D') :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) -∗ □ (∀ k, ⌜E !! k ≠ none⌝ → snapSaved c.γsd k) -∗
      [∗map] j ↦ D' ∈ d.snaps, ∃ (k : w64) (V : backend.Data),
        ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB (GF := GF) g k V := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hp #Hs
  iapply (BigSepM.bigSepM_forall (Φ := fun (j : Nat) (D' : backend.Data) =>
    iprop(∃ (k : w64) (V : backend.Data),
      ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB (GF := GF) g k V))).2
  iintro %j %D' %hj
  obtain ⟨k, V, hk, he, hm, hv⟩ := hmap j D' hj
  iexists k, V
  isplitr; · ipureintro; exact ⟨hk, fun D0 h => htrans _ _ _ h hv⟩
  isplitr; · iapply Hs $$ %k %he
  iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64) (V : backend.Data) =>
    imgPinB (GF := GF) g k V) hm) $$ Hp

private theorem fresh_sel_sync_register [FsNoErrAll] (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (R : Roots)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ Robust.dataPin g.γR R -∗ ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) -∗
      £ 1 -∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E
        ={⊤ \ ↑dataBN}=∗
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
      ∃ γk γl γh : GName, Robust.dataPinK g.γS (γk, γl, γh) ∗ token γk := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand #HpR #Hpins Hlc Hraw
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  imod inv_acc fresh_sel_handles_mask $$ Hinv with ⟨Hrb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK, HrS⟩
  icases imgPinsB_read img L g M $$ [HrI Hpins] with ⟨Hrd, #Himg⟩
  · iunfold imgRdB
    iframe HrI Hpins
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  ihave Hraw := (snapCrash.snapDirRawM_imgSplit R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E).2
    $$ [Hraw]
  · iframe Hraw Himg
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb)
    (rmTB γf WLb) M E $$ [] Hraw
  · iintro !> %k Hrm; iunfold rmTB; ileft; iexact Hrm
  ihave Hraw := (snapCrash.snapDirRaw_iff_M R (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb)).2 $$ [Hraw]
  · iexists M, E; iexact Hraw
  imod snapCrash.snapDirRaw_alloc (atCtxD L) R (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) _
    $$ Hraw Hos Hsh with ⟨Hkeep, Hpre⟩
  iunfold snapDirKeepR at Hkeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hsi, Htk, #Hacc⟩
  imod Robust.dataReg_add g.γS (dirHB c img L γf WLb) (γk, γl, γh) $$ [HrS] with ⟨HrS, #Hps⟩
  · iframe HrS; iunfold dirHB; iframe Hsi Hacc
  imod Hclose $$ [HrI HrO HrK HrS] with -
  · inext; iunfold dataHBB; iframe HrI HrO HrK HrS
  imod snapDirPre_open _ _ _ _ _ _ fresh_sel_dir_mask
    (by unfold snapTmpN dataBN snapDirN; exact ndot_sub_diff2 _ _ _ (by decide) (by decide))
    (by unfold Fs.osShN dataBN snapDirN; exact ndot_sub_diff2 _ _ _ (by decide) (by decide)) $$ Hpre
    with ⟨#Hdir, Htmp⟩
  imodintro
  iframe Htmp Hdir
  iexists γk, γl, γh
  iframe Hps Htk

private theorem fresh_sel_sync_durable (L : GooseLocalGS GF) (js i : Ino) (hs : NamesH) (nl n : Nat)
    (odb : Option backend.Data) (hp : dbPendB js hs nl (some i) (n = 0 ∧ odb = none)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ commitLbOr L nl -∗ (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗
      ∃ m, ⌜CrashLeaves hs js go!"db" (durNamed i) m⌝ ∗ commitLbOr L m := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hl (#Hdur | %hne)
  · iunfold nameCrash at Hdur
    icases Hdur with ⟨%m, #Hlb, %hc⟩
    iexists m
    isplitr; · ipureintro; exact hc
    iunfold commitLbOr; iright; iexact Hlb
  iexists nl
  iframe Hl
  ipureintro
  intro K hK
  rcases hp K (fun y e E hm hy => hK (y, e, E) hm hy) with h | h
  · exact h
  · exact absurd h.1.2 hne

private theorem fresh_sel_sync_name [FsNoErrAll] (sd : GoString) (L : GooseLocalGS GF) (js i : Ino) (odb : Option backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    iprop(onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
      (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) ⊢
    iprop(∃ hs : NamesH, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [onFs_eq, nameAtFQJD, nameAtFQJ, srvRowShare]
  iintro (⟨%R, %d, %b, %dq, %qc, %hs, %hp, #Ho, #Hsh, Hp, Hc, Hn, #Hd⟩ |
    ⟨%hne, %R, %d, %b, %dq, %qc, %hs, %hp, #Ho, #Hsh, Hp, Hc, Hn⟩)
  all_goals
    have hb : b = go!"db" := by
      have h := congrArg baseOf hp.1.symm
      rwa [Fs.baseOf_child' _ _ hp.2.1, Fs.baseOf_child' _ _ (by unfold NameOk; decide)] at h
    subst b
    iexists hs
    isplitr; · ipureintro; exact hp.2.2.1
    iframe Hn
    isplitr
    · first | (ileft; iexact Hd) | (iright; ipureintro; exact hne)
    iintro Hn
    iexists R, d, go!"db", dq, qc, hs
    iframe Ho Hsh Hp Hc Hn
    ipureintro; exact hp

/-- I-F, I-S, I-B, I-L. **Fresh selected-owner `.ropen (some ρ) → .running (some ρ)`** (stage `< 3`,
`bkPreImageU D`, no `bootClosed g.γb` required): uses `monoNatLbOwn_0` for the index-0 pre-image receipt
and transfers `ropenPinB … (some ρ)` + `£ 1` directly into `runPinB … (some ρ)` (holding `srvLive ρ` in `dataBN`). -/
theorem bornROpen_run_fresh_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (hs : NamesH)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hi : hs.cur !! go!"db" = some (.file i))
    (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
       monoNatLbOwn γf 0 ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 (γo, i, p, γc) false (some ρ))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Hpv Hlc HpinLc Hcode Hdur Hnc
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hstore, #Hhand, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  iunfold dataRepB at Hi
  icases Hi with ⟨%d, Hd, Hl1, Hl2, Hpv', Hrec, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpv Hpv' with %hpv
  obtain ⟨rfl, hD⟩ := Prod.mk.inj hpv
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R, %jd, %jm, %js0, %i0, %hd, %hm, %hs0, %D0, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok, Hc1, Hc2, Hc3,
    -, -, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, -, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  ihave %eh := osNames_agree (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) hs0 hs $$ Hdbn Hcode
  subst hs0
  rw [hi] at hi0
  cases hi0
  have eD : D0 = D := Option.some.inj (hdb.symm.trans hD.symm)
  subst D0
  have hD0 : uint.nat (metaIdx D) = 0 := by rw [bkPreImageU_metaIdx hpre]; rfl
  imod monoNatLbOwn_0 (GF := GF) γf with #H0
  ihave #Hfl' : □ (∀ D1 : backend.Data, ⌜d.db = some D1⌝ → monoNatLbOwn γf (uint.nat (metaIdx D1))) $$ []
  · iintro !> %D1 %h1
    rw [hD.symm] at h1; cases h1; rw [hD0]; iexact H0
  icases fresh_sel_sync_durable L js i hs nl n odb hpend $$ Hnl Hdur with ⟨%m, %hdur, #Hlb⟩
  icases snapCrash.snapDirRawM_savedE R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True))
    (rmLiveB γf WLb) M E $$ Hraw with ⟨Hraw, #Hsaved⟩
  ihave #Hsn := fresh_sel_sync_saved c L g d eqD M E htrans hmap $$ Hpins Hsaved
  imod fresh_sel_sync_register (G := G) c img L g γf WLb R M E
    $$ Hhand HpR Hpins Hlc Hraw with ⟨Htmp, #Hdir, %γk, %γl, %γh, #Hps, Htk⟩
  icases (osNames_halvesB L jm (.except [go!"snap"]) hm).1 $$ Hcm with ⟨Hcm, Hcm'⟩
  imod ghostVar_update_halves (BornPh.running none none 0 (γo, i, d.prov, γc) false (some ρ)) g.γv _ _
    $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hpv' Hrec Hn Hpf Hv' Htr Hcd Htd Hcm Hcm' Htm Hsc Hdbn Hpo HpinLc Htok Htk Hc1 Hc2 Hc3 Hfr Hroot] with -
  · inext
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv' Hrec
    iexists n
    iframe Hn Hpf
    iexists (BornPh.running none none 0 (γo, i, d.prov, γc) false (some ρ))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst]
    iframe Htr
    isimp only [bornModeB, BornPh.mode, dataBodyB]
    iframe Hsn Hfl'
    isplitr; · ipureintro; exact ⟨hpr.1, hpr.2, (fun _ h => by cases h), by simp [hpr.2]⟩
    iexists R, jd, jm, js, i, hd, hm, hs, γo, γk, γl, γh, γc, m
    isimp only [runMemberRest, hpr.2, runDbB, runLendB, lendBB]
    ihave Hpin : runPinB g γo i d.prov γc (some ρ) $$ [Hpo HpinLc]
    · isimp only [ropenPinB] at Hpo
      icases Hpo with ⟨Hl, #Hp⟩
      isimp only [runPinB]
      iframe Hl
      iexists D
      iframe Hp HpinLc
    icases runFileB_init g γo i d.prov γc ρ $$ [$Hpin $Htok] with ⟨Hpin, Htok⟩
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hcm' Htm Hsc Hdbn Hlb Hpin Hps Htok Htk Hc1 Hc2 Hc3 Hroot
    isplitr; · ipureintro; exact ⟨hR, hown, hdur, hi, rfl, fun h => hn1 h hpre⟩
    isplitl [Hfr]
    · rw [← hD0]; iexact Hfr
    iexists (d.prov, some D); iexact Hpv
  imodintro
  iframe Htmp Hnc Hcode H0 Hdir
  iexact Hv

/-- I-F, I-S, I-B, I-L. Name-claim wrapper for `bornROpen_run_fresh_sel`. -/
theorem bornROpen_runName_fresh_sel_ticket (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf 0 ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 (γo, i, p, γc) false (some ρ))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Hpv Hlc HpinLc Hname Hnc
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, %hstore, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  icases fresh_sel_sync_name sd L js i odb $$ Hname with ⟨%hs, %hi, Hn, Hdur, Hback⟩
  imod bornROpen_run_fresh_sel c img eqD L g γd γf WLb js i γo γc ρ p odb D hs htrans hi hpre
    $$ Hs Hv Hpv Hlc HpinLc Hn Hdur Hnc with ⟨Hnc, Htmp, Hn, Hrest⟩
  imodintro
  iframe Htmp Hnc Hrest
  iapply Hback $$ Hn

/-- Projection for callers without a defragmentation cell. -/
theorem bornROpen_runName_fresh_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf 0 ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 (γo, i, p, γc) false (some ρ))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hs Hv Hpv Hlc HpinLc Hname Hnc
  imod bornROpen_runName_fresh_sel_ticket c img eqD L g γd γf WLb js i γo γc ρ p odb D sd htrans hpre
    $$ Hs Hv Hpv Hlc HpinLc Hname Hnc with ⟨Hnc, -, Hrest⟩
  imodintro
  iframe Hnc Hrest

end freshRunSel

/-! ### Part 2: Selected-owner stage transitions (`Finalize` `< 2 → 2` and narrowing `2 → 3`) over `pendingKB` -/

section freshStageSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Credit-free `Finalize` stage transition (`< 2 → 2`) over `pendingKB` and `owner = some ρ`**:
opens `dataBN` at `BornPh.running none none u (γt, i0, r, γc) false (some ρ)`, borrows `srvLive ρ` from `runPinB`,
opens `cmtN` via `cmtInvKc_updKB_open`, refutes `srvRetired ρ` via `writer_current`, bumps stage `< 2 → 2` via
`kbStageB_finalize` while framing `pendingGuard γA π q` untouched, and mints `monoNatLbOwn g.γb 2`. -/
theorem dataBorn_finalize_stage_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (u : Nat)
    (γA : ApplyNames) (π : ApplyPhys) (qG : Qp)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (q : Qp) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, i0, r, γc) false (some ρ)) -∗
      cmtInvKc γB P W Pk (pendingKB c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk Pr -∗
      bOpen γB q -∗ token g.γpf -∗ notCrashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, i0, r, γc) false (some ρ)) ∗
      bOpen γB q ∗ notCrashed (hC := (atCtxD L).goose_crashGS) ∗ monoNatLbOwn g.γb 2 := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hci Ho Hpf0 Hnc
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
  · iexact Hbit
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
  icases Hbody with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk, %γl, %γh, %γc', %nl, %hf,
    #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpin, #Hps, Htok, Htk, Hc1, Hc2, Hc3,
    Hlend, Hfr, Hroot, Hpv2⟩, Hsn, Hfl⟩
  isimp only [runFileB] at Hpin
  icases Hpin with ⟨Hlive, HpinR⟩
  have hreq := hf.2.2.2.2.1
  obtain ⟨rfl, hprov, rfl⟩ : γt = γt' ∧ r = d.prov ∧ γc = γc' := by
    simp only [Prod.mk.injEq] at hreq; exact ⟨hreq.1, hreq.2.2.1, hreq.2.2.2⟩
  imod backend.cmtInvKc_updKB_open γB P W Pk i0 (pendingKB c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
      (pendingOut ρ γc) gic gout γt Hk Pr q
      (⊤ \ ↑dataBN) hsubCmt
      iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half n ∗ token g.γpf)
      iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ preFinB g.γpf g.γb 2 ∗ monoNatLbOwn g.γb 2)
      (fun Dl Dn => by
        iintro HK ⟨Hlive, Hbit, Hpf0⟩
        iunfold pendingKB at HK
        icases writer_current ρ iprop(pendingGuard γA π qG ∗ kbStageB c γc g.γb r Dl Dn)
          $$ [$Hlive $HK] with ⟨Hlive, HG, HK⟩
        imod kbStageB_finalize c γc g.γb g.γpf r Dl Dn n (by omega) $$ Hbit HK Hpf0 with ⟨Hbit, HK, Hpf2⟩
        ihave #Hlb2 : monoNatLbOwn g.γb 2 $$ [Hbit]
        · iapply monoNatLbOwn_get g.γb (1 : Qp).half 2 $$ Hbit
        imodintro
        isplitl [HG HK]
        · iunfold pendingKB; iright; iframe HG HK
        iframe Hlive Hbit Hpf2 Hlb2)
      $$ Hci Ho Hnc [Hlive Hbit Hpf0] with ⟨Ho, Hnc, Hlive, Hbit, Hpf2, #Hlb2⟩
  · iframe Hlive Hbit Hpf0
  imod Hclose $$ [Hw Hpv Hrow Hbit Hpf2 Hv2 Htr Hcd Htd Hcm Hmr Hsc Hdbn Hlive HpinR Htok Htk Hc1 Hc2 Hc3
      Hlend Hfr Hroot Hpv2 Hsn Hfl] with -
  · inext
    ileft
    iunfold dataRepB
    iexists d
    iframe Hw Hlr Hlp Hpv Hrow
    iexists 2
    iframe Hbit Hpf2
    iexists (BornPh.running none none u (γt, i0, r, γc) false (some ρ))
    isimp only [bornModeB, BornPh.mode, dataBodyB]
    iframe Hv2 Htr Hsn Hfl
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i0', hd, hm, hs, γt, γk, γl, γh, γc, nl
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
    isplitr
    · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by rw [hprov]; rfl, by decide⟩
    isimp only [runFileB]; iframe Hlive HpinR
  imodintro
  iframe Hv Ho Hnc Hlb2

/-- I-B, I-L, I-S. **Credit-free narrowing (`2 → 3`, minting `bootClosed g.γb`) over `pendingKB` and `owner = some ρ`**:
opens `dataBN` at `BornPh.running none none u (γt, i0, r, γc) false (some ρ)`, borrows `srvLive ρ` from `runPinB`,
opens `cmtN` via `cmtInvKc_updKB_open`, refutes `srvRetired ρ` via `writer_current`, runs `hobs` and
`kbStageB_narrow` while framing `pendingGuard γA π q` untouched, and mints `bootClosed g.γb`. -/
theorem dataBorn_narrow_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (u : Nat)
    (γA : ApplyNames) (π : ApplyPhys) (qG : Qp)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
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
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, i0, r, γc) false (some ρ)) -∗
      monoNatLbOwn g.γb 2 -∗
      cmtInvKc γB P W Pk (pendingKB c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk Pr -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ R ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, i0, r, γc) false (some ρ)) ∗
      bOpen γB q ∗ notCrashed (hC := (atCtxD L).goose_crashGS) ∗ R ∗ bootClosed g.γb := by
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
    isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
    icases Hbody with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk, %γl, %γh, %γc', %nl, %hf,
      #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpin, #Hps, Htok, Htk, Hc1, Hc2, Hc3,
      Hlend, Hfr, Hroot, Hpv2⟩, Hsn, Hfl⟩
    isimp only [runFileB] at Hpin
    icases Hpin with ⟨Hlive, HpinR⟩
    have hreq := hf.2.2.2.2.1
    obtain ⟨rfl, hprov, rfl⟩ : γt = γt' ∧ r = d.prov ∧ γc = γc' := by
      simp only [Prod.mk.injEq] at hreq; exact ⟨hreq.1, hreq.2.2.1, hreq.2.2.2⟩
    imod backend.cmtInvKc_updKB_open γB P W Pk i0 (pendingKB c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk Pr q
        (⊤ \ ↑dataBN) hsubCmt
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ R)
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 3 ∗ R ∗ bootClosed g.γb)
        (fun Dl Dn => by
          iintro HK ⟨Hlive, Hbit, HR⟩
          iunfold pendingKB at HK
          icases writer_current ρ iprop(pendingGuard γA π qG ∗ kbStageB c γc g.γb r Dl Dn)
            $$ [$Hlive $HK] with ⟨Hlive, HG, HK⟩
          imod hobs Dl Dn $$ HK HR with ⟨HK, HR, #Hil, #Hin⟩
          imod kbStageB_narrow c γc g.γb r Dl Dn $$ Hbit HK Hil Hin with ⟨Hbit, HK, #Hcl⟩
          imodintro
          isplitl [HG HK]
          · iunfold pendingKB; iright; iframe HG HK
          iframe Hlive Hbit HR Hcl)
        $$ Hci Ho Hnc [Hlive Hbit HR] with ⟨Ho, Hnc, Hlive, Hbit, HR, #Hcl⟩
    · iframe Hlive Hbit HR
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
      iexists (BornPh.running none none u (γt, i0, r, γc) false (some ρ))
      isimp only [bornModeB, BornPh.mode, dataBodyB]
      iframe Hv2 Htr Hsn Hfl
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, js, i0', hd, hm, hs, γt, γk, γl, γh, γc, nl
      iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by rw [hprov]; rfl, by decide⟩
      isimp only [runFileB]; iframe Hlive HpinR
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
      iexists (BornPh.running none none u (γt, i0, r, γc) false (some ρ))
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hv Ho Hnc HR Hcl

end freshStageSel

/-! ### Part 3: Smallest end-to-end producer-consumer connection (fresh deposit → narrow → first retirement) -/

section producerConsumer
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-F. **Fresh producer chain (post-`bornROpen_swap0` through `Finalize` and narrowing `2 → 3`)**:
starting from the selected-owner post of `bornROpen_swap0` (with `applyThreadQ γA (1/4) s` held by apply and
`ghostVar γA.cur (1/4) γA.ph` deposited in `pendingKB`), runs `bornROpen_runName_fresh_sel`,
`dataBorn_finalize_stage_sel` (`< 2 → 2`), and `dataBorn_narrow_sel` (`2 → 3`), returning `bootClosed g.γb`,
`bornRunCode … (some ρ)` (compatible with `bornActive`), and the same `applyThreadQ γA (1/4) s` ready for `Start`. -/
theorem fresh_boot_to_narrow_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (sd : GoString)
    (γA : ApplyNames) (s : ApplyState) (γB : BNames) (P : BParams) (W Pk : IProp GF)
    (gic gout : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (qB : Qp) (R : IProp GF)
    (hg : gnAtB g γf) (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hpre : bkPreImageU D)
    (hobs : ∀ Dl Dn : backend.Data,
      letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ⊢ kbStageB c γc g.γb p Dl Dn -∗ R ={((⊤ \ ↑dataBN) \ ↑cmtN)}=∗
        kbStageB c γc g.γb p Dl Dn ∗ R ∗ srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗
      cmtInvKc γB P W Pk (pendingKB c γc g.γb ρ p γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γo Hk Pr -∗
      bOpen γB qB -∗ token g.γpf -∗ R -∗ applyThreadQ γA (1 : Qp).half.half s -∗
      |NC={⊤}=>
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
        monoNatLbOwn γf 0 ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        bOpen γB qB ∗ R ∗ bootClosed g.γb ∗ applyThreadQ γA (1 : Qp).half.half s ∗
        bornRunCode c img eqD L γd γf WLb γB i (W64 0) (some ρ) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Hpv Hlc HpinLc Hname #Hci Ho Hpf HR Hth Hnc
  imod bornROpen_runName_fresh_sel c img eqD L g γd γf WLb js i γo γc ρ p odb D sd htrans hpre
    $$ Hs Hv Hpv Hlc HpinLc Hname Hnc with ⟨Hnc, Hname, #Hfl0, #Hdir, Hv⟩
  imod dataBorn_finalize_stage_sel c img eqD L γd γf γc ρ g 0 γA γA.ph (1 : Qp).half.half WLb
      γB P W Pk i p gic gout γo Hk Pr qB $$ Hs Hv Hci Ho Hpf Hnc with ⟨Hv, Ho, Hnc, #Hlb2⟩
  imod dataBorn_narrow_sel c img eqD L γd γf γc ρ g 0 γA γA.ph (1 : Qp).half.half WLb
      γB P W Pk i p gic gout γo Hk Pr qB R hobs $$ Hs Hv Hlb2 Hci Ho Hnc HR with ⟨Hv, Ho, Hnc, HR, #Hcl⟩
  imodintro
  iframe Hnc Hname Hfl0 Hdir Ho HR Hcl Hth
  iunfold bornRunCode
  iexists g, 0, (γo, i, p, γc)
  isplitr; · ipureintro; exact ⟨hg, rfl, Nat.zero_le _⟩
  iframe Hs Hv
  isimp only [runWriterB]
  iexists P, W, Pk, Pk, (pendingGuard γA γA.ph (1 : Qp).half.half), Pr, (kbStageIC c g.γb), Hk, gic, gout
  isplitr; · ipureintro; infer_instance
  iExactEq Hci; rfl

/-- I-B, I-L, I-S. **Fresh consumer connection at first live retirement**: given the fresh backend's
`cmtInvKc` (at `pendingKB c γc g.γb ρ r γA γA.ph (1/4)`), `bootClosed g.γb` (from `dataBorn_narrow_sel`),
and the apply thread's `applyThreadQ γA (1/4) s`, borrowing `srvLive ρ ∗ token γo ∗ floorCeilB γf γc 0`
from `dataBN`'s `BornPh.running … (some ρ)` invokes `writer_pending_sync` to retire `ρ` (`srvRetired ρ`),
refute the unselected arm via `writer_pending_current_false`, and recover full `applyThread γA s` (`1/2`)
alongside the replacement backend's `srvLive ρ' ∗ kbStageB c γc' g.γb (some j) D D ∗ floorCeilB γf γc' j`. -/
theorem fresh_retire_quarter_sel (c : DataNU) (L : GooseLocalGS GF) (γf γc γb ρ ρ' γc' : GName) (r : Option Nat)
    (γA : ApplyNames) (s : ApplyState) (Lk : TLink GF)
    (γB : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Ino)
    (gic gout γo : GName) (Hk : Data → IProp GF)
    (D : Data) (j : Nat) (hj : uint.nat (metaIdx D) = j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    inv applyN (consInv γA TRow.triv Lk) ∗
      applyThreadQ γA (1 : Qp).half.half s ∗
      cmtInvKc γB P W Pk (pendingKB c γc γb ρ r γA γA.ph (1 : Qp).half.half) (kbStageIC c γb)
        (pendingOut ρ γc) gic gout γo Hk Pr ∗
      token γo ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc 0 ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γo ∗ notCrashed ∗ applyThread γA s ∗ srvRetired ρ ∗
        ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hinv, Hth, #Hci, Htok, Hnc, Hlive, Hfl, #Hcl, #Hcert, Hlive', Hcap', #Hnz⟩
  iunfold applyThreadQ at Hth
  icases Hth with ⟨Hst, Hcu⟩
  iapply writer_pending_sync c γf γc γb ρ ρ' γc' r γA s TRow.triv Lk γB P W Pk Pk Pr i0
      (kbStageIC c γb) (pendingOut ρ γc) gic gout γo Hk D 0 j (Nat.zero_le j) hj
  iframe Hinv Hst Hcu Htok Hnc Hlive Hfl Hcl Hcert Hlive' Hcap' Hnz
  iExactEq Hci; rfl

end producerConsumer

end Skel
end etcd_dist
end EtcdGrove
end Perennial
