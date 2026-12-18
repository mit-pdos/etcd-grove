/- Lean-first (no Rocq counterpart).

**Milestone 1, row D3: the store's side of `bootstrapBackend`'s open, the `dataDirs` arm** (etcd-grove-d4 hSC, sub-helper
D3b, 2026-12-11; `robust/BtFOpenC.lean`'s `btfOpenGlue` on `d4-hsc-integ` without the overlay: no member invariant,
lifecycle, payload pair `γdb`/`γdt`, retirement, take or key marks).

`dataOpenGlueU`: code's inputs (`dataOpenInU`: the store's handle, code's halves of the view, the backend file's
one-shot `γk`, the row state `γdr`, `Finalize`'s stage whole, the commit invariant's token `g.γct`, three later credits,
the snapshot directory's pin and the client's update `d ↦ openStep d`) give the open's update `dataOpenUpdC` at the
boot-stage mode `mfU g` (I-B: the staged payload `KBp`, every backend a boot stage and, until `Finalize`, a pre-image; D3-16). It is opened at `notCrashed` inside the
crash-mode `Open`'s update (`OpenBackend`, `bootstrap.go:326` at the fork `ffcd2bf6`): the store's invariant, the body at
`first` (code's `γk` half refutes `opened`/`moved`; the pin refutes `bootstrapSnapshot`'s window; code's half of `γwin`
refutes `removeBackendDurably`'s window, D3-9), the row state code's `x`; then the client's update (I-F; its mask
`dataMU` lies below the open's, D3-11). The body lends the file as the crash leaves it (`dbKeepFS`, I-B) and its half
of the claim on `member/snap/db`. The commit, the open's first use of the file or its create (I-F: the name stays
pending until `syncBackendDir`, `bootstrap.go:332-340`), registers the record (a credit), moves the views to `opened`,
shoots `γk`, moves the row state to the outcome's history (`crOutHA`) and the record's data `D0`, commits the client's
`openStep` and closes the body at `opened` (`dataDbOpened`: two credits and the token `g.γct`).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpenNew

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (DataPh dataDirs dataDbFirst dataDbOpened dataSnapsB dataView dataFirstTie
  dataGoneTie dataMkDur dataSubRowA dataMsTie dataMsTie_hs dataReg dataReg_add dataPinK dataView_update dataView_agree
  dataFPn dataBkPath dataN dataHN dataN_osN dataN_osShN dataN_dataHN dataDbGoneK dataMkDur_mono)

/-! ## Pure facts -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]

/-- `openStep` keeps the facts of the store's abstract state (I-B, I-F): the new backend is `∅`, a boot stage. -/
theorem dataAbsOkU_openStep {d : DA} (h : dataAbsOkU d) : dataAbsOkU (openStep d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun D hD => ?_, ?_, ?_, ?_⟩
  · rcases hdb : d.db with _ | D'
    · simp only [openStep, hdb, DA.dbOut] at hD
      rcases hD with hD | hD
      · simp only [Option.some.injEq] at hD; subst hD; exact bootStageB_empty
      · exact h1 D (.inr hD)
    · simp only [openStep, hdb] at hD
      exact h1 D hD
  · unfold openStep; split <;> simpa
  · unfold openStep; split <;> simpa
  · unfold openStep; split <;> simpa

theorem openStep_getD (d : DA) : (openStep d).db.getD ∅ = d.db.getD ∅ := by
  unfold openStep; split <;> simp_all

theorem openStep_pend (d : DA) : (openStep d).pend = d.pend := by
  unfold openStep; split <;> rfl

/-- The row's data is a boot stage (`dataFirstTie` at the abstract state, `dataAbsOkU`). -/
theorem bootStage_of_firstTie {d : DA} {Dd : backend.Data} (hok : dataAbsOkU d) (ht : dataFirstTie d.toAbs Dd) :
    bootStageB Dd := by
  rcases ht with ⟨h1, -⟩ | ⟨-, h2⟩
  · rcases hdb : d.db with _ | D
    · simp only [DA.toAbs, hdb, Option.getD_none] at h1; subst h1; exact bootStageB_empty
    · simp only [DA.toAbs, hdb, Option.getD_some] at h1; subst h1; exact hok.1 _ (.inl hdb)
  · exact hok.1 _ (.inr h2)

/-- `opened`'s tie of the record pair to the abstract state after `openStep`. -/
theorem dataDbTie_openStep (d : DA) :
    ∃ Dl Dc, Robust.dataDbTie (openStep d).toAbs Dl Dc := by
  rcases hp : (openStep d).pend with _ | Dc
  · refine ⟨(openStep d).db.getD ∅, (openStep d).db.getD ∅, ?_, .inl ⟨hp, rfl⟩⟩
    have := openStep_db d
    simp only [DA.toAbs]
    rcases h : (openStep d).db with _ | D
    · exact absurd h this
    · rfl
  · refine ⟨(openStep d).db.getD ∅, Dc, ?_, .inr hp⟩
    have := openStep_db d
    simp only [DA.toAbs]
    rcases h : (openStep d).db with _ | D
    · exact absurd h this
    · rfl

end pure

/-! ## Masks -/

section masks
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

theorem dataN_sub_openMaskU (p : GoString) :
    (↑dataN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN := by
  have h0 : (↑dataN : CoPset) ## ↑(dbNs p) := by
    unfold dataN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩

theorem dataHN_sub_openMaskU (p : GoString) :
    (↑dataHN : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN := by
  have h0 : (↑dataHN : CoPset) ## ↑(dbNs p) := by
    unfold dataHN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑dataHN : CoPset) ## ↑Fs.osN := by unfold dataHN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataHN : CoPset) ## ↑Fs.osShN := by unfold dataHN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 := dataN_dataHN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

/-- (D3-11) **The client's mask lies below the open's update mask**: `dataMU` leaves out every backend's namespace
(`dbNs p` is below `etcdBackendDb`), so the client's update is committed inside the crash-mode `Open`'s commit. -/
theorem dataMU_sub_openU (p : GoString) :
    dataMU ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN := by
  intro q hq
  obtain ⟨hq1, hdb⟩ := Iris.Std.LawfulSet.mem_diff.1 hq
  obtain ⟨hq2, hdn⟩ := Iris.Std.LawfulSet.mem_diff.1 hq1
  obtain ⟨hq3, hsh⟩ := Iris.Std.LawfulSet.mem_diff.1 hq2
  obtain ⟨-, hos⟩ := Iris.Std.LawfulSet.mem_diff.1 hq3
  have hsub : (↑(dbNs p) : CoPset) ⊆ ↑(ndot nroot "etcdBackendDb") := by
    unfold dbNs; exact nclose_subseteq _ _
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hdb (hsub q hn)⟩, hos⟩, hsh⟩, hdn⟩

end masks

/-! ## The glue -/

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- `crOut` at `.only [db]` is the claim at `crOutHA`, `db` absent before a create (`BtFOpenC.lean`'s `crOut_dbA`). -/
theorem crOut_dbU (J : Ino) (h : NamesH) (q : DFrac) (oc : Option (Nat × Nat × Ino)) :
    crOut (GF := GF) J (.only [go!"db"]) go!"db" h q oc ⊢
      ⌜∀ x s i, oc = some (x, s, i) → h.cur !! go!"db" = none⌝ ∗
        Fs.osNames J (.only [go!"db"]) q (crOutHA J h oc) := by
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [crOut, crOutHA]
    iintro H
    iframe H
    ipureintro; intro x s i hc; cases hc
  · simp only [crOut, crOutHA]
    iintro ⟨%hc, -, H⟩
    iframe H
    ipureintro; intro x s' i' _; exact hc.1

/-- **The row's file as the open takes it, at the open's data `D0`**: at an absent name nothing (`D0 = ∅`, the row kept
whole for the abort); at a file, the row's file at `D0 = Dd` (`dbKeepFS_lendO`). -/
theorem dbKeepFS_lendD0 (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (Dd D0 : bbolt.Data)
    (hcoh : HistCoh hs js (.only [go!"db"]))
    (hfile : hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))
    (hD0n : hs.cur !! go!"db" = none → D0 = ∅) (hD0f : (∃ i, hs.cur !! go!"db" = some (.file i)) → D0 = Dd) :
    Robust.dbKeepFS (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank Dd ⊢
      bbolt.openFileC (hG := hG) hs go!"db" D0 ∗
      (bbolt.openFileC (hG := hG) hs go!"db" D0 ==∗
        Robust.dbKeepFS (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank Dd) := by
  rcases hfile with hn | hf
  · have h0 := hD0n hn
    subst h0
    simp only [bbolt.openFileC, hn]
    iintro H
    isplitr
    · ipureintro; trivial
    iintro -
    imodintro; iexact H
  · have h0 := hD0f hf
    subst h0
    obtain ⟨i, hi⟩ := hf
    exact dbKeepFS_lendO (G := hG.goose_globalGS) hG.goose_localGS js hs n blank D0 hcoh (.inr ⟨i, hi⟩)
      (fun hn => by rw [hi] at hn; cases hn)

/-- **What code brings into the open's update** (`dataFOpenIn` without the overlay): the store's handle, code's halves
of the view at `first`, of `γk` (unshot) and of the row state `x`, half of the window flag `γwin` at `false` (`dataCodePreU`'s, D3-9),
the commit invariant's crashed-side token `g.γct` (the mode `mfU g`'s), three later credits, the snapshot directory's
pin (`snapU`'s), and the client's update `d ↦ openStep d` (I-B, I-F; `bootstrap.go:322-345`), whose opening also
gives the client's fact `Pα d` on the state (D3-13: `bkPreImageU` of the held backend). -/
def dataOpenInU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (x : Ino × DirCl × DataSub × backend.Data) (J0 i1 : Ino) (γk0 : GName) (Pα : DA → Prop)
    (Q : DA → Unit → IProp GF) : IProp GF :=
  iprop(dataStoreInvU c img g γd ∗ dataView g.toG (.first, J0, i1) ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γdr (1 : Qp).half x ∗
    ghostVar g.γwin ((1 : Qp).half) false ∗ token g.γct ∗ token g.γcq ∗ £ 3 ∗
    Robust.dataPin g.γps γk0 ∗
    osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
      (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU)

/-- **Code's witness after the open's commit** (I-B): the store's handle, code's halves of the view at
`(opened, J, i0)` and of the row state at `x'`, `γk` shot at `i0`, the window flag's half, the client's `Q`. -/
def dataOpenWU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (x' : Ino × DirCl × DataSub × backend.Data) (J i0 : Ino) (Q : DA → Unit → IProp GF) : IProp GF :=
  iprop(dataStoreInvU c img g γd ∗ dataView g.toG (.opened, J, i0) ∗ dghostVar g.γk DFrac.discard (some i0) ∗
    ghostVar g.γdr (1 : Qp).half x' ∗ ghostVar g.γwin ((1 : Qp).half) false ∗ ∃ d, Q d ())

/-- **The open's update at the store** (see the file header). -/
theorem dataOpenGlueU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName) (x : Ino × DirCl × DataSub × backend.Data)
    (J J0 i1 : Ino) (jm : Ino) (cm : DirCl) (h0 : NamesH) (D0 : backend.Data) (Pα : DA → Prop) (Q : DA → Unit → IProp GF)
    (hx : x.2.2.1 = some (jm, cm, some (J, h0))) (hcd : ∀ h, x.2.1 ≠ DirCl.whole h)
    (hfile : h0.cur !! go!"db" = none ∨ ∃ i, h0.cur !! go!"db" = some (.file i))
    (hD0n : h0.cur !! go!"db" = none → D0 = ∅) (hD0f : (∃ i, h0.cur !! go!"db" = some (.file i)) → D0 = x.2.2.2)
    (hpre0 : bkPreImageU D0) (hfs : ∃ cf, theFs GF = some cf) (Qu : Option (Nat × Nat × Ino) × Ino → IProp GF)
    (hQu : ∀ (y : Option (Nat × Nat × Ino) × Ino) (x' : Ino × DirCl × DataSub × backend.Data),
      dataOpenWU c img g γd x' J y.2 Q ⊢ Qu y) :
    dataOpenInU c img g γd x J0 i1 γk0 Pα Q ⊢
      dataOpenUpdC (dataBkPath cfg) J h0 D0 (KBp g.γpf) (ICp g.γpf) (Outp g.γpf) g.γgic g.γgout g.γct g.γcq Qu (dataFPn J) := by
  obtain ⟨cf, hcf0⟩ := hfs
  -- the program's instances are the ones in scope (`FsCtx` is a subsingleton)
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  simp only [dataOpenUpdC, onFs_eq]
  iintro Hin %P %W %Pk HPn
  iunfold dataFPn at HPn
  icases HPn with ⟨%hcoh, %n', #Hcl, %hwb⟩
  iapply Fs.osAUnc_coiter _ _ _ (dataOpenInU c img g γd x J0 i1 γk0 Pα Q) _ $$ [] Hin
  iintro !> Hin
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold dataOpenInU at Hin
  icases Hin with ⟨#Hs, Hvw, Hk, Hdr, Hwin0, Ht, Htq, Hlc, #Hpin, Hau⟩
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨#Hinv, #HH, -, -⟩
  ihave %hfs : ⌜∃ cx, theFs GF = some cx⌝ $$ [HH]
  · iunfold dataHU at HH; icases HH with ⟨-, -, -, -, -, -, %h⟩; ipureintro; exact h
  imod inv_acc (E := ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN))
    (dataN_sub_openMaskU _) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  -- the phase: `first` (code's unshot `γk` half refutes `opened` and `moved`)
  rcases ph with _ | _ | _ | _ | _ | _ | _
  rotate_left
  · simp only [dataBodyU]
    icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩ |
      ⟨%jdS, %jmS, %jsS, %hdS, %hmS, %hsS, %n, %i0, %D, %Dl, %Dc, -, -, -, -, -, -, -, -, -, Hop, -⟩)
    · rcases ms with _ | ⟨jm', cm', _ | ⟨js', hs'⟩⟩
      · simp only [dataDbOpened]; iexfalso; iexact Hop
      · simp only [dataDbOpened]; iexfalso; iexact Hop
      · simp only [dataDbOpened]
        icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
        icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
        cases he
    · simp only [dataDbOpened]
      icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
      icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
      cases he
  · simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J', %i0, %Dl, %Dc, -, -, -, -, -, -, Hk', -⟩
    icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
    cases he
  all_goals try (simp only [dataBodyU]; iexfalso; iexact Hb)
  simp only [dataBodyU]
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdbf, Hsn, Hau', Hwin⟩ | HL)
  rotate_left
  · -- the spine arm holds the row state at a whole data-directory claim
    iunfold dataFirstLeftU at HL
    icases HL with ⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %DdL, -, -, -, -, -, -, -, -, -,
      ⟨%jmL, %hdL, %hmL, -, -, -, -, -, Hx2⟩⟩
    icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx2 with %he
    exfalso; apply hcd hs; rw [he]; rfl
  obtain ⟨ha, hft, hgone, hmk⟩ := htie
  -- `bootstrapSnapshot`'s window: refuted by the pin
  rcases w with _ | _
  rotate_left
  · iexfalso
    isimp only [dataSnapsWU, ↓reduceIte] at Hsn
    iapply dataPinQU_pinned g.γps γk0
    iframe Hpin Hsn
  isimp only [dataSnapsWU, dataSnapAuthWU, Bool.false_eq_true, ↓reduceIte] at Hsn Hau'
  ihave Hdirs := (dataDirsFU_false (c.toN g.R) g.toG blank jd cd ms n Dd).1 $$ Hdirs
  isimp only [dataDbFirstFU_false] at Hdbf
  -- `removeBackendDurably`'s window: refuted by code's half of `γwin` at `false` (D3-9)
  iunfold dataWinU at Hwin
  icases Hwin with ⟨%wf, Hwb, %hwf⟩
  icases ghostVar_agree g.γwin _ _ _ _ $$ Hwin0 Hwb with %hwe
  subst hwe
  have haa := hwf rfl
  subst haa
  -- the row state: code's `x`
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hcn, Hdr2, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  subst hxe
  have hms : ms = some (jm, cm, some (J, h0)) := hx
  subst hms
  isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte] at Hsr
  icases Hsr with ⟨Hcm, Hn2⟩
  isimp only [dataDbFirst] at Hdbf
  icases Hdbf with ⟨%hdur, Hkf, Hγk, %Jv, %iv, Hvb⟩
  -- the client's update, opened inside
  imod (fupd_mask_subseteq (dataMU_sub_openU (dataBkPath cfg))) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ dataMU $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%d0, ⟨Hα, %hpα⟩, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hw with %hd0
  subst hd0
  -- the row's file, lent; the payload `KBp` at `D0` (a boot stage and a pre-image)
  icases dbKeepFS_lendD0 J h0 n blank Dd D0 hcoh hfile hD0n hD0f $$ Hkf with ⟨Hf, Hback⟩
  have hbs : bootStageB D0 := by
    rcases hfile with hn | hf
    · rw [hD0n hn]; exact bootStageB_empty
    · rw [hD0f hf]; exact bootStage_of_firstTie hok hft
  imodintro
  isplitl [Hn2 Hf]
  · iframe Hn2 Hf
    iunfold KBp
    isplitr; · ipureintro; exact ⟨hbs, hbs⟩
    iright; ipureintro; exact ⟨hpre0, hpre0⟩
  iframe Hnc
  isplit
  · -- abort: everything back
    iintro ⟨Hn2, Hf, -⟩
    imod Hback $$ Hf with Hkf
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [Hα] with Hau
    · try simp only
      isplitl [Hα]; · iexact Hα
      ipureintro; exact hpα
    imod Hmc with -
    imod Hclose $$ [Hw Hrm Hcd Hcm Hn2 Hdr2 Hkf Hγk Hvb Hsn Hau' Hwb] with -
    · inext; ileft
      iunfold dataRepU; iexists d0; iframe Hw
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      iframe Hrm
      iexists DataPh.first
      simp only [dataBodyU]
      ileft
      iexists blank, jd, cd, (some (jm, cm, some (J, h0)) : DataSub), n, Dd, d0.toAbs, false
      isplitr; · ipureintro; exact ⟨ha, hft, hgone, hmk⟩
      isplitl [Hcd Hcm Hn2 Hdr2]
      · iapply (dataDirsFU_false (c.toN g.R) g.toG blank jd cd _ n _).2
        iunfold dataDirs
        isplitr; · ipureintro; exact hdirs
        iframe Hcd Hcn Hdr2
        isplitl [Hcm Hn2]
        · isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          iframe Hcm Hn2
        · ipureintro; exact hmt
      isplitl [Hkf Hγk Hvb]
      · rw [dataDbFirstFU_false]
        isimp only [dataDbFirst]
        iframe Hkf Hγk
        isplitr; · ipureintro; exact hdur
        iexists Jv, iv; iexact Hvb
      isimp only [dataSnapsWU, dataSnapAuthWU, Bool.false_eq_true, ↓reduceIte]
      iframe Hsn Hau'
      iunfold dataWinU; iexists false; iframe Hwb; ipureintro; intro _; rfl
    imodintro
    iunfold dataOpenInU
    iframe Hs Hvw Hk Hdr Hwin0 Ht Htq Hlc Hpin Hau
  · -- commit: the record registered, the body at `opened`, the client's `openStep`
    iintro %xx
    rcases xx with ⟨oc, i'⟩
    iintro ⟨%hcr, #Hrec, Hout⟩
    icases crOut_dbU J h0 _ oc $$ Hout with ⟨%hnone', Hn⟩
    -- the abstract state and the client
    iunfold dataAbsU at Hα Hw
    imod ghostVar_update_halves (openStep d0) γd _ _ $$ Hα Hw with ⟨Hα, Hw⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %() [Hα] with HQ
    · iunfold dataAbsU; iexact Hα
    imod Hmc with -
    -- the record, in the registry
    icases Hlc with ⟨Hl1, Hl2, Hl3⟩
    ihave #Hreg : inv dataHN (dataHBU c img g) $$ [HH]
    · iunfold dataHU at HH; icases HH with ⟨-, -, -, Hr, -⟩; iexact Hr
    imod inv_acc (E := (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN))
      (dataHN_sub_openMaskU _) $$ Hreg with ⟨Hrb, Hclose2⟩
    imod lc_fupd_elim_later $$ Hl1 Hrb with Hrb
    iunfold dataHBU at Hrb
    icases Hrb with ⟨Hps, Hpr, Hpk⟩
    imod dataReg_add g.γpr (recHandleU g.γpf) (i', D0, g.γct, g.toG.o) $$ [Hpr] with ⟨Hpr, #Hpk0⟩
    · iframe Hpr
      iunfold recHandleU
      iexists KBp g.γpf, ICp g.γpf, Outp g.γpf, g.γgic, g.γgout, P, W, Pk
      isplitr; · ipureintro; rfl
      iexact Hrec
    imod Hclose2 $$ [Hps Hpr Hpk] with -
    · inext; iunfold dataHBU; iframe Hps Hpr Hpk
    -- the views at `opened`, `γk` shot, the row state at the outcome
    imod dataView_update g.toG _ _ (DataPh.opened, J, i') $$ Hvw Hvb with ⟨Hvw, Hvb⟩
    imod dghostVar_update_halves (some i' : Option Ino) g.γk _ _ $$ Hk Hγk with ⟨-, Hγk⟩
    imod dghostVar_persist g.γk _ (some i' : Option Ino) $$ Hγk with #Hγk
    imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (J, crOutHA J h0 oc)) : DataSub), D0) :
      Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    -- the crash facts at the outcome's history and the bound `max n n'`
    have hN : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ (crOutHA J h0 oc).ents → y < max n n' → K y) →
        pendNamed i' ((crOutHA J h0 oc).valAfter J K go!"db") := fun K hK =>
      crOutHA_pend J h0 n' oc i' hcoh hwb hcr hnone' K
        (fun y e E hm hy => hK y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_right n n')))
    have hmk' : dataMkDur jd cd (some (jm, cm, some (J, crOutHA J h0 oc))) (max n n') := by
      intro K hK jm0 cm0 js0 hs0 he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      refine hmk rfl rfl K (fun c hc y e E hm hy => ?_) jm cm J h0 rfl
      simp only [dataHs, List.mem_append, List.mem_singleton] at hc
      have hy' := Nat.lt_of_lt_of_le hy (Nat.le_max_left n n')
      rcases hc with (hc | hc) | hc
      · exact hK c (by simp [dataHs, hc]) y e E hm hy'
      · exact hK c (by simp [dataHs, hc]) y e E hm hy'
      · rw [hc] at hm
        exact hK _ (by simp [dataHs]) y e E (crOutHA_ents J h0 oc _ hm) hy'
    have hgone' : dataGoneTie jd cd (some (jm, cm, some (J, crOutHA J h0 oc))) (max n n') (openStep d0).toAbs := by
      intro K hK hg
      simp only [DA.toAbs]
      rw [openStep_getD, openStep_pend]
      by_cases hc0 : h0.cur !! go!"db" = none
      · -- the name absent before the open: the crash keeping every entry finds no `db`
        have hv : h0.valAfter J (fun _ => True) go!"db" = none := by
          rw [hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"db" (by simp [NameSet.Mem])]; exact hc0
        exact hgone (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (.inr (.inr hv))
      · have hoc : oc = none := by
          rcases oc with _ | ⟨y, s', i⟩
          · rfl
          · exact absurd (hnone' y s' i rfl) hc0
        subst hoc
        exact hgone K (fun c hc y e E hm hy => hK c (by simpa [crOutHA] using hc) y e E hm
          (Nat.lt_of_lt_of_le hy (Nat.le_max_left n n'))) (by simpa [crOutHA] using hg)
    ihave Hcn' : iprop(osCommitLb (max n n')) $$ [Hcn]
    · rcases Nat.le_total n n' with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hcl
      · rw [Nat.max_eq_left hle]; iexact Hcn
    obtain ⟨Dl, Dc, hdt⟩ := dataDbTie_openStep d0
    imod Hclose $$ [Hw Hrm Hcd Hcm Hn Hcn' Hdr2 Hvb Ht Htq Hl2 Hl3 Hsn] with -
    · inext; ileft
      iunfold dataRepU; iexists openStep d0
      isplitl [Hw]; · iunfold dataAbsU; iexact Hw
      iunfold dataRestU
      isplitr; · ipureintro; exact dataAbsOkU_openStep hok
      iframe Hrm
      iexists DataPh.opened
      simp only [dataBodyU]
      ileft
      iexists blank, jd, cd, (some (jm, cm, some (J, crOutHA J h0 oc)) : DataSub), max n n', D0, i', Dl, Dc
      isplitr; · ipureintro; exact ⟨hdt, hgone', hmk'⟩
      isplitl [Hcd Hcm Hn Hcn' Hdr2]
      · iunfold dataDirs
        isplitr
        · ipureintro
          obtain ⟨d1, d2, d3, d4, d5⟩ := hdirs
          exact ⟨d1, d2, d3, d4, dataLeftHA_mono jd cd _ n (max n n') blank (Nat.le_max_left n n')
            (dataLeftHA_crOut jd cd jm cm J h0 n blank oc d5)⟩
        iframe Hcd Hcn' Hdr2
        isplitl [Hcm Hn]
        · isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          iframe Hcm Hn
        · ipureintro; exact dataMsTie_hs hmt
      isplitl [Hvb Ht Hl2 Hl3]
      · isimp only [dataDbOpened]
        isplitr
        · ipureintro; exact ⟨hfs, hN⟩
        iexists g.γct
        iframe Hpk0 Ht Hl2 Hl3 Hγk
        iexists J; iexact Hvb
      · simp only [Robust.DataSub.snapMade]
        iframe Htq
        iexact Hsn
    imodintro
    iapply hQu (oc, i') ((jd, cd, (some (jm, cm, some (J, crOutHA J h0 oc)) : DataSub), D0) :
      Ino × DirCl × DataSub × backend.Data)
    iunfold dataOpenWU
    iframe Hs Hvw Hγk Hdr Hwin0
    iexists d0; iexact HQ

/-- **The entry facts of the open, read off the body** (`bootstrapBackend`'s entry, `bootstrap.go:322`, after
`bootstrapSnapshot`, `:69`): with code's unshot `γk` half, row state `x` and the snapshot directory's pin (`snapU`'s), the body is at `first` in the `dataDirs` arm and its row is
`x`: the row names `member/snap` (an unset pin is refuted by `snapU`'s), the data directory is a root of `R` at a clean
path, and the row's `db` entry, at the crash keeping everything, is nothing or a file (`dataLeftHA`, `dataMsTie`).
Read only. -/
theorem dataOpenEntryU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (x : Ino × DirCl × DataSub × backend.Data) (J0 i1 : Ino) :
    ⊢ dataStoreInvU c img g γd -∗ Robust.dataPin g.γps γk0 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, J0, i1) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ ghostVar g.γdr (1 : Qp).half x ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, J0, i1) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ⌜(c.dd, x.1) ∈ g.R ∧ cleanAbsPath c.dd ∧ ∃ (jm : Ino) (cm : DirCl) (J : Ino) (h0 : NamesH),
        x.2.2.1 = some (jm, cm, some (J, h0)) ∧
        (h0.valAfter J (fun _ => True) go!"db" = none ∨ ∃ i, h0.valAfter J (fun _ => True) go!"db" = some (.file i))⌝ := by
  iintro #Hs #Hpin Hnc Hvw Hk Hdr
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨#Hinv, -, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  rcases ph with _ | _ | _ | _ | _ | _ | _
  rotate_left
  · simp only [dataBodyU]
    icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩ |
      ⟨%jdS, %jmS, %jsS, %hdS, %hmS, %hsS, %n, %i0, %D, %Dl, %Dc, -, -, -, -, -, -, -, -, -, Hop, -⟩)
    · rcases ms with _ | ⟨jm', cm', _ | ⟨js', hs'⟩⟩
      · simp only [dataDbOpened]; iexfalso; iexact Hop
      · simp only [dataDbOpened]; iexfalso; iexact Hop
      · simp only [dataDbOpened]
        icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
        icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
        cases he
    · simp only [dataDbOpened]
      icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
      icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
      cases he
  · simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J', %i0, %Dl, %Dc, -, -, -, -, -, -, Hk', -⟩
    icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
    cases he
  all_goals try (simp only [dataBodyU]; iexfalso; iexact Hb)
  simp only [dataBodyU]
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdbf, Hsn, Hau', Hwin⟩ | HL)
  rotate_left
  · iexfalso
    iunfold dataFirstLeftU at HL
    icases HL with ⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %DdL, -, -, -, -, -, -, -, ⟨%J, %i0, Hv⟩, -⟩
    icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
    simp at hv
  rcases w with _ | _
  rotate_left
  · iexfalso
    isimp only [dataSnapsWU, ↓reduceIte] at Hsn
    iapply dataPinQU_pinned g.γps γk0
    iframe Hpin Hsn
  iunfold dataDirsFU at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hcn, Hdr2, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  -- the row names `member/snap`: an unset pin (`dataSnapsB false`) is refuted by `snapU`'s
  rcases hsm : Robust.DataSub.snapMade ms with _ | _
  · iexfalso
    isimp only [dataSnapsWU, Bool.false_eq_true, ↓reduceIte, hsm, dataSnapsB, Robust.dataPinNone] at Hsn
    iunfold Robust.dataPin at Hpin
    icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hsn with %he
    cases he
  rcases ms with _ | ⟨jm, cm, _ | ⟨J, h0⟩⟩
  · simp [Robust.DataSub.snapMade] at hsm
  · simp [Robust.DataSub.snapMade] at hsm
  have hL := hdirs.2.2.2.2.1 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  have hm := hmt jm cm (some (J, h0)) rfl
  have hpure : h0.valAfter J (fun _ => True) go!"db" = none ∨
      ∃ i, h0.valAfter J (fun _ => True) go!"db" = some (.file i) := by
    obtain ⟨-, -, h3⟩ := hL
    rcases h3 with ⟨h3, -⟩ | ⟨jm', cm', ss, hms, -, -, -, h6⟩
    · rw [hm.1] at h3; cases h3
    simp only [Option.some.injEq, Prod.mk.injEq] at hms
    obtain ⟨rfl, rfl, rfl⟩ := hms
    rcases h6 with ⟨h6, -⟩ | ⟨js', hs', hss, -, h9⟩
    · rw [hm.2 J h0 rfl] at h6; cases h6
    simp only [Option.some.injEq, Prod.mk.injEq] at hss
    obtain ⟨rfl, rfl⟩ := hss
    exact h9
  imod Hclose $$ [Hw Hrm Hcd Hsr Hdr2 Hdbf Hsn Hau' Hwin] with -
  · inext; ileft
    iunfold dataRepU; iexists d; iframe Hw
    iunfold dataRestU
    isplitr; · ipureintro; exact hok
    iframe Hrm
    iexists DataPh.first
    simp only [dataBodyU]
    ileft
    iexists blank, jd, cd, (some (jm, cm, some (J, h0)) : DataSub), n, Dd, a, false
    isplitr; · ipureintro; exact htie
    simp only [Robust.DataSub.snapMade]
    iframe Hdbf Hsn Hau' Hwin
    iunfold dataDirsFU
    iframe Hcd Hsr Hcn Hdr2
    ipureintro; exact ⟨hdirs, hmt⟩
  imodintro
  iframe Hnc Hvw Hk Hdr
  ipureintro
  subst hxe
  exact ⟨hdirs.1, hdirs.2.2.1, jm, cm, J, h0, rfl, hpure⟩

end glue

end Skel
end etcd_dist
end EtcdGrove
end Perennial
