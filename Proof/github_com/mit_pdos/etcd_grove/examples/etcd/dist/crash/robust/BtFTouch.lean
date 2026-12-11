/- Lean-first (no Rocq counterpart).

**The data side's two `TouchDirAll`s at the first start** (#92, the d4-hSC lead's plan of 2026-12-10; etcd-grove-d4 hSC
helper btfs): `hTD` (`TouchDirAll(cfg.DataDir)`, `bootFirstG.touchD.law`) and `hTM` (`TouchDirAll(cfg.MemberDir())`,
`bootFirstG.touchM.law`) on code's side at `first` (`dataCodeFx`, the non-spine arm of `dataCodeF`).
- `btfFdX`: the store and `dataCodeF`'s first arm, code's side at some row state `x` (`dataCodeFx`) with what it
  carries besides (`dataCodeFxE`, P15 (ii) and P19: the first open's token and saved predicates, and the leftover probe
  files `.touch` of the data directory and of `member`, whole: a crash between `IsDirWriteable`'s `WriteFile` and
  `Remove`, client/pkg/fileutil/fileutil.go:36-45, leaves either).
- `dataProbeLendD`: the store lends its half of the data directory's claim on `.touch` to `TouchDirAll`'s probe,
  as `dataProbeLend` (`DataTouchM.lean`) lends `member`'s; a probe step keeps the `.first` body's crash facts
  (`dataTouchD_step`).
- `btfTouchD_holds` (hTD) over `fileutil.TouchDirAll.spec` at `.dir jd`; `btfTouchM_holds` (hTM) from
  `dataTouchM_holds`, over any frame `Fa`: the program's `osInv ∗ osAboveInv` the touches take are `dataCodeFxE`'s
  (P23, approved by E, #92 7609028534: `compDiskF` carries them to `dataBootF`), so the instance's `Fd` is `btfFdX`
  and a rest (`btfDataC_hTD`/`btfDataC_hTM`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFInst
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataTouchM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataSnapLend

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

/-! ## The pure carries of a probe step on the data directory's claim -/

section pure
variable [GooseExts]

/-- `dataLeftHA` across a step of the data directory's claims writing only `.touch`, with no directory there. -/
theorem dataLeftHA_touchD {jd : Fs.Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat} {blank : Bool}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (hV2 : ∀ K, cd'.val jd K go!".touch" = cd.val jd K go!".touch" ∨ touchP (cd'.val jd K))
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cd'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataLeftHA jd cd ms n blank) : dataLeftHA jd cd' ms n blank := by
  intro K hK
  have hcd := hH K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  have H0 := H K (fun c hc => by
    rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h)
  obtain ⟨h1, h2, h3⟩ := H0
  have hm : (go!"member" : GoString) ≠ go!".touch" := by decide
  refine ⟨fun b hb => ?_, ?_, ?_⟩
  · by_cases hbt : b = go!".touch"
    · subst hbt; simp
    · rw [hV1 K b hbt] at hb; exact h1 b hb
  · rcases hV2 K with e | e
    · unfold touchP at h2 ⊢
      rw [e]; exact h2
    · exact e
  · rw [hV1 K _ hm]; exact h3

/-- `dataGoneTie` across such a step. -/
theorem dataGoneTie_touchD {jd : Fs.Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat} {d : DataAbs}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cd'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataGoneTie jd cd ms n d) : dataGoneTie jd cd' ms n d := by
  intro K hK hg
  have hcd := hH K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  refine H K (fun c hc => ?_) ?_
  · rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h
  · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · exact True.intro
    · exact True.intro
    · simp only [dataDbGoneK] at hg ⊢
      rw [← hV1 K go!"member" (by decide)]
      exact hg

/-- (window) `dataWinH` across such a step: it reads the data directory's claims only in its premise. -/
theorem dataWinH_touchD {jd : Fs.Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cd'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataWinH jd cd ms n) : dataWinH jd cd' ms n := by
  intro K hK jm cm js hs he hm
  have hcd := hH K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  exact H K (fun c hc => by
    rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h) jm cm js hs he (by rw [← hV1 K go!"member" (by decide)]; exact hm)

/-- `dataMsTie` across such a step. -/
theorem dataMsTie_touchD {jd : Fs.Ino} {cd cd' : DirCl} {ms : DataSub}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (H : dataMsTie jd cd ms) : dataMsTie jd cd' ms := by
  intro jm cm ss he
  obtain ⟨h1, h2⟩ := H jm cm ss he
  exact ⟨(hV1 _ _ (by decide)).trans h1, h2⟩

/-- ((b′), d26b × bss 2026-12-11) `dataMkDur` across the data directory's probe step (`member` unchanged). -/
theorem dataMkDur_touchD {jd : Fs.Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cd'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataMkDur jd cd ms n) : dataMkDur jd cd' ms n := by
  intro K hK jm cm js hs he
  have hcd := hH K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  obtain ⟨h1, h2⟩ := H K (fun c hc => by
    rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h) jm cm js hs he
  exact ⟨(hV1 _ _ (by decide)).trans h1, h2⟩

/-- ((b′)) `dataMkDur` at the probe's step (`dataTouchD_step`'s hypotheses). -/
theorem dataTouchD_mkdur {jd : Fs.Ino} {cd0 : DirCl} {ms : DataSub} {n : Nat} {h h' : Fs.NamesH}
    (hok : touchOk jd h h') (H : dataMkDur jd (cd0.setTouch h) ms n) : dataMkDur jd (cd0.setTouch h') ms n := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, -⟩
  · rw [hh]; exact H
  subst hh
  refine dataMkDur_touchD (fun K b hb => DirCl.setTouch_val_ne jd K cd0 h _ b hb
      (valAfter_log_nw h jd K b x e c (fun hw => hb (hwr b hw)))) ?_ H
  intro K hK c' hc' y e' E hy hyn
  obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cd0 h (h.log x e c)
    (fun y hy => by simp [Fs.NamesH.log, hy]) c' hc'
  exact hK c'' hc'' y e' E (hsub _ hy) hyn

/-- **A lent probe step on the data directory's claim** (`touchOk`) keeps the `.first` body's crash facts. -/
theorem dataTouchD_step {jd : Fs.Ino} {cd0 : DirCl} {ms : DataSub} {n : Nat} {blank : Bool}
    {d : DataAbs} {h h' : Fs.NamesH} {w : Bool} (hok : touchOk jd h h')
    (H : dataGoneTie jd (cd0.setTouch h) ms n d ∧ dataLeftHA jd (cd0.setTouch h) ms n blank ∧
      dataMsTie jd (cd0.setTouch h) ms ∧ (w = true → dataWinH jd (cd0.setTouch h) ms n)) :
    dataGoneTie jd (cd0.setTouch h') ms n d ∧ dataLeftHA jd (cd0.setTouch h') ms n blank ∧
      dataMsTie jd (cd0.setTouch h') ms ∧ (w = true → dataWinH jd (cd0.setTouch h') ms n) := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, hnd⟩
  · rw [hh]; exact H
  subst hh
  have hV1 : ∀ K b, b ≠ go!".touch" →
      (cd0.setTouch (h.log x e c)).val jd K b = (cd0.setTouch h).val jd K b :=
    fun K b hb => DirCl.setTouch_val_ne jd K cd0 h _ b hb
      (valAfter_log_nw h jd K b x e c (fun hw => hb (hwr b hw)))
  have hV2 : ∀ K, (cd0.setTouch (h.log x e c)).val jd K go!".touch" = (cd0.setTouch h).val jd K go!".touch" ∨
      touchP ((cd0.setTouch (h.log x e c)).val jd K) := by
    intro K
    unfold touchP
    rw [DirCl.setTouch_val_touch, DirCl.setTouch_val_touch]
    rcases valAfter_log_or h jd K go!".touch" x e c with hv | hv
    · exact .inl hv
    · right
      rw [hv]
      rcases hc : c !! go!".touch" with _ | nd
      · exact .inl rfl
      · cases nd with
        | file i => exact .inr ⟨i, rfl⟩
        | dir J' => exact absurd hc (hnd J')
  have hH : ∀ K : Nat → Prop,
      (∀ c' ∈ (cd0.setTouch (h.log x e c)).hs, ∀ y e' E, (y, e', E) ∈ c'.ents → y < n → K y) →
      ∀ c' ∈ (cd0.setTouch h).hs, ∀ y e' E, (y, e', E) ∈ c'.ents → y < n → K y := by
    intro K hK c' hc' y e' E hy hyn
    obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cd0 h (h.log x e c)
      (fun y hy => by simp [Fs.NamesH.log, hy]) c' hc'
    exact hK c'' hc'' y e' E (hsub _ hy) hyn
  exact ⟨dataGoneTie_touchD hV1 hH H.1, dataLeftHA_touchD hV1 hV2 hH H.2.1, dataMsTie_touchD hV1 H.2.2.1,
    fun hw => dataWinH_touchD (jd := jd) hV1 hH (H.2.2.2 hw)⟩

end pure

/-! ## The store's lend of the data directory's `.touch`, and the two laws -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-- **The data directory's probe lender's token**: code's half of the row state at the data directory's claims
`cd0.setTouch h` (the probe's claim at `h`), and code's half of the view at `.first`. -/
def dataLdD (g : DataG) (jd : Fs.Ino) (cd0 : DirCl) (ms : DataSub) (Dd : backend.Data) (Jv iv : Fs.Ino)
    (h : Fs.NamesH) : IProp GF :=
  iprop(ghostVar g.γdr (1 : Qp).half ((jd, cd0.setTouch h, ms, Dd) : Fs.Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv))

/-- **The store lends its half of the data directory's claim on `.touch` to a probe** (`touchOk`): per step, the store
opened, the token's row agreed with the body's, the body's half given; at the commit the row state moves to the step's
history on both halves, the crash facts carried (`dataTouchD_step`). -/
theorem dataProbeLendD (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (jd : Fs.Ino) (cd0 : DirCl)
    (ms : DataSub) (Dd : backend.Data) (Jv iv : Fs.Ino)
    (hcd : ∀ y h1 h2, cd0 = DirCl.split y h1 h2 → y = go!".touch" → DataSub.snapMade ms = false) :
    isDataStore c cl g γt ⊢ osNamesLend jd cd0.touchN (1 : Qp).half (touchOk jd) (dataLdD g jd cd0 ms Dd Jv iv) := by
  iintro #Hs
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iunfold dataLdD at HLd
  icases HLd with ⟨Hdr, Hvw⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
      ((jd, cd0.setTouch h, ms, Dd) : Fs.Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
  rotate_left
  · iframe Hdr Hvw
  iintro !> ⟨Hdr, Hvw⟩
  unfold Fs.osAUncPre
  iintro Hnc
  imod dataFirstAcc c cl g γt Fs.osAuMask dataN_sub_osAuMaskT Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW, hmk⟩ := hp
  icases dataRowOwn_lendT ms jd cd0 h hcd $$ Hcdb with ⟨Hn, Hrest⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn]
  · iexact Hn
  iframe Hnc
  isplit
  · -- abort: the body as it was
    iintro Hn
    imod Hmcl with -
    ihave Hcd := Hrest $$ %h Hn
    have hp' : dataGoneTie jd (cd0.setTouch h) ms n d ∧ dataLeftHA jd (cd0.setTouch h) ms n blank ∧
        dataMsTie jd (cd0.setTouch h) ms ∧ (w = true → dataWinH jd (cd0.setTouch h) ms n) := ⟨hgone, hL, hmt, hW⟩
    ihave Hbody := Hback $$ %(cd0.setTouch h) %ms %hp' %hmk Hcd Hsr Hdr2 Hdbf Hsnaps
    imod Hcl $$ Hbody with -
    imodintro
    try dsimp only
    iframe Hdr Hvw
  · -- commit: the row at the step's history
    iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod ghostVar_update_halves
      ((jd, cd0.setTouch (hn o), ms, Dd) : Fs.Ino × DirCl × DataSub × backend.Data)
      g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod Hmcl with -
    have hp' := dataTouchD_step (cd0 := cd0) (ms := ms) hok ⟨hgone, hL, hmt, hW⟩
    ihave Hcd := Hrest $$ %(hn o) Hn
    ihave Hdbf := dataDbFirstF_cd w c g blank jd (cd0.setTouch h) (cd0.setTouch (hn o)) ms n Dd
      (fun _ => dataWinK_stepD hok) $$ Hdbf
    ihave Hbody := Hback $$ %(cd0.setTouch (hn o)) %ms %hp' %(fun hw hs => dataTouchD_mkdur hok (hmk hw hs))
      Hcd Hsr Hdr2 Hdbf Hsnaps
    imod Hcl $$ Hbody with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdD
    iframe Hdr Hvw

/-- **The store's pure facts at a step** (`notCrashed`): the data directory a root, a clean absolute path in bounds. -/
theorem dataFirstFacts (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (Jv iv : Fs.Ino)
    (x : Fs.Ino × DirCl × DataSub × backend.Data) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half x ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ⌜(c.dd, x.1) ∈ c.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ := by
  iintro #Hs Hnc Hvw Hdr
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d x $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  obtain ⟨hgone, hL, hmt, hR, hcl, hlen, hW, hmk⟩ := hp
  have hp' : dataGoneTie jdb cdb msb n d ∧ dataLeftHA jdb cdb msb n blank ∧ dataMsTie jdb cdb msb ∧
      (w = true → dataWinH jdb cdb msb n) :=
    ⟨hgone, hL, hmt, hW⟩
  ihave Hbody := Hback $$ %cdb %msb %hp' %hmk Hcdb Hsr Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw Hdr
  ipureintro
  subst hxe
  exact ⟨hR, hcl, hlen⟩

/-- **Code's side at `first`** (`Fd`'s core, `dataCodeF`'s first arm): the store and code's side at some row state `x`
(`dataCodeFx`) with what it carries besides (`dataCodeFxE`: the first open's token and saved predicates, the leftover
probe files of the data directory and of `member`). -/
def btfFdX (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFx c g d x ∗
    dataCodeFxE cl g x)

/-- (X3) **Code's side at `first` after `TouchDirAll(cfg.DataDir)`** (`Fd'`'s core): `btfFdX` with the data
directory's probe name `.touch` absent at the row (the call's success post, TouchDirAll.lean:102). -/
def btfFdT (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFx c g d x ∗
    dataCodeFxE cl g x ∗ ⌜x.2.1.val x.1 (fun _ => True) go!".touch" = none⌝)

theorem btfFdT_X (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    btfFdT c cl g γt d ⊢ btfFdX c cl g γt d := by
  unfold btfFdT btfFdX
  iintro ⟨#Hs, %x, Hc, HE, -⟩
  iframe Hs
  iexists x
  iframe Hc HE

/-- `btfFdX` is the store beside `dataCodeF`'s first arm. -/
theorem btfFdX_intro (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    isDataStore c cl g γt ∗ (∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFx c g d x ∗ dataCodeFxE cl g x) ⊢
      btfFdX c cl g γt d := by
  unfold btfFdX; exact .rfl

/-- **The first open's token** (`dataCodeFxE`'s; #92 D28 (2): the saved predicates are the open's inputs), which the touches pass on to the
open (`hOpen`). -/
def dataOpenTok (cl : DataCl GF) (g : DataG) : IProp GF :=
  iprop(token g.γfo)

theorem dataMTouch_sub (x : Fs.Ino × DirCl × DataSub × backend.Data) : dataMTouch x = dataSubTouch x.2.2.1 := by
  obtain ⟨_, _, ms, _⟩ := x
  rcases ms with _ | ⟨jm, cm, ss⟩ <;> rfl

/-- **hTD** (`bootFirstG.touchD.law`) from `fileutil.TouchDirAll.spec` at `.dir jd`: the data directory exists (code's
path to it), its probe runs under the store's lend of its claim on `.touch` (`dataProbeLendD`), the leftover read at
the claim's current entries (its coherence), and after it code's side is at the row state with that claim's new
history, the probe's leftover (`.touch` absent on success) given back. -/
theorem btfTouchD_holds (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (Fa : IProp GF) (hdd : c.dd = cfg.DataDir') :
    bootFirstG.touchD.law cfg iprop(Fa ∗ btfFdX c cl g γt d) iprop(Fa ∗ btfFdT c cl g γt d) := by
  intro lg
  iintro %Φ ⟨#Hpkg, #Hlg, HFa, HF⟩ HΦ
  iunfold btfFdX at HF
  icases HF with ⟨#Hs, %x, Hc, HE⟩
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  obtain ⟨jx, cd, ms, Dd⟩ := x
  iunfold dataCodeFx at Hc
  icases Hc with ⟨Ha, %jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hx, Hdr, Hrc⟩
  obtain ⟨hjs, hjd, hsm⟩ := hx
  dsimp only at hjd hsm
  subst jx
  iunfold dataCodeFxE at HE
  icases HE with ⟨#Hos, #Hab, Hfo, HtD, HtM⟩
  iunfold dataRowC at Hrc
  icases Hrc with ⟨Hcd, Hms⟩
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod dataFirstFacts c cl g γt Jv iv _ $$ Hs Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %hfacts⟩
  obtain ⟨-, -, hlen⟩ := hfacts
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  rw [← hdd]
  have hlen' : c.dd.length < 2 ^ 60 := by omega
  icases (DirCl.own_touch jd _ cd).1 $$ Hcd with ⟨Hn, Hrest⟩
  -- the leftover at the claim's current entries
  imod Fs.osNames_histCoh c.R jd cd.touchN _ cd.touchH CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hv : cd.val jd (fun _ => True) go!".touch" = cd.touchH.cur !! go!".touch" := by
    rw [DirCl.val_touch]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cd)
  dsimp only
  rw [hv]
  ihave #HL := dataProbeLendD c cl g γt jd cd ms Dd Jv iv (fun _ _ _ _ _ => hsm) $$ Hs
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg c.R c.dd (.dir jd 0) (DFrac.own 1) 1 cd.touchN (1 : Qp).half (1 : Qp).half cd.touchH
    (dataLdD g jd cd ms Dd Jv iv) (fun _ _ => iprop(True)) hlen' (Qp.half_add_half 1) (DirCl.touchN_mem cd)
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hT1 $$ [Hp Hcp Hn Hdr Hvw HtD] as %terr ⟨#Hfe, Hp, Hcp, %h', Hn, HLd, Htd', %hpo, -⟩
  · iframe Hp Hcp Hn HtD
    iframe #
    iunfold dataLdD
    rw [DirCl.setTouch_touchH]
    iframe Hdr Hvw
  cases terr with
  | ok e =>
    iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    iintro Hnc
    imod Fs.osNames_histCoh c.R jd cd.touchN _ h' CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh'⟩
    have hv' : (cd.setTouch h').val jd (fun _ => True) go!".touch" = h'.cur !! go!".touch" := by
      rw [DirCl.setTouch_val_touch]
      exact hcoh'.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cd)
    iunfold dataLdD at HLd
    icases HLd with ⟨Hdr, Hvw⟩
    ihave Hcd := (DirCl.own_setTouch jd _ cd h').2 $$ [Hn Hrest]
    · iframe Hn Hrest
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iframe HFa
    iunfold btfFdT
    iframe Hs
    iexists ((jd, cd.setTouch h', ms, Dd) : Fs.Ino × DirCl × DataSub × backend.Data)
    isplitr [Hos Hab Hfo Htd' HtM]
    rotate_left
    · iunfold dataCodeFxE
      dsimp only
      rw [hv']
      iframe Hos Hab Hfo Htd' HtM
      ipureintro; exact hpo.1 rfl
    · iunfold dataCodeFx
      iframe Ha
      iexists jd, Jv, iv
      iframe Hvw Hp Hcp Hk Hdr
      isplitr
      · ipureintro
        exact ⟨fun jm cm js hs hx => hjs jm cm js hs hx, rfl, hsm⟩
      iunfold dataRowC
      dsimp only
      iframe Hcd Hms

/-- **hTM** (`bootFirstG.touchM.law`) on `btfFdT` (X3: the data directory's `.touch` absent, for `dataFsnM`): `dataTouchM_holds`, the data directory's leftover dropped, the first
open's token and saved predicates passed on beside the snapshot's input. -/
theorem btfTouchM_holds (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (Fa : IProp GF) (hdd : c.dd = cfg.DataDir') :
    bootFirstG.touchM.law cfg iprop(Fa ∗ btfFdT c cl g γt d) Fa
      iprop(dataFsnM c cl g γt d ∗ dataOpenTok cl g ∗ (Fs.osInv ∗ Fs.osAboveInv)) := by
  intro lg
  iintro %Φ ⟨#Hpkg, #Hlg, HFa, HF⟩ HΦ
  iunfold btfFdT at HF
  icases HF with ⟨#Hs, %x, Hc, HE, %htd⟩
  iunfold dataCodeFxE at HE
  icases HE with ⟨#Hos, #Hab, Hfo, -, HtM⟩
  have hFa : iprop(Fa ∗ Fs.osInv ∗ Fs.osAboveInv) ⊢ iprop(Fa ∗ Fs.osInv ∗ Fs.osAboveInv) ∗ Fs.osInv ∗ Fs.osAboveInv := by
    iintro ⟨HFa, #Ho, #Hb⟩
    iframe HFa Ho Hb
  wp_apply (dataTouchM_holds hT cfg c cl g γt d iprop(Fa ∗ Fs.osInv ∗ Fs.osAboveInv) hFa hdd lg)
    $$ [HFa Hc HtM] as %err Hq
  · iframe HFa Hos Hab Hs Hlg
    iexists x
    rw [dataMTouch_sub]
    iframe Hc HtM
    ipureintro; exact htd
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, ⟨Hw, -, -⟩, Hsn⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright
    iframe Hw Hsn
    isplitr
    · ipureintro; exact Heq
    iunfold dataOpenTok
    iframe Hfo Hos Hab

/-- `touchD.law` along an equivalence of its resource. -/
theorem bootFirstG.touchD.iff (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 F1 F0' F1' : IProp GF)
    (he : F0 ⊣⊢ F1) (he' : F0' ⊣⊢ F1') (h : bootFirstG.touchD.law cfg F1 F1') : bootFirstG.touchD.law cfg F0 F0' := by
  intro lg
  iintro %Φ ⟨Hp, Hz, H0⟩ HΦ
  ihave H1 := he.1 $$ H0
  wp_apply (h lg) $$ [Hp Hz H1] as %err Hq
  · iframe Hp Hz H1
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, H1⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright
    ihave H0 := he'.2 $$ H1
    iframe H0; ipureintro; exact Heq

/-- `touchM.law` along entailments of its input and its outputs. -/
theorem bootFirstG.touchM.conseq (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 F1 Fw Fw' Fsn Fsn' : IProp GF)
    (hpre : F0 ⊢ F1) (hpost : Fw' ∗ Fsn' ⊢ Fw ∗ Fsn) (h : bootFirstG.touchM.law cfg F1 Fw' Fsn') :
    bootFirstG.touchM.law cfg F0 Fw Fsn := by
  intro lg
  iintro %Φ ⟨Hp, Hz, H0⟩ HΦ
  ihave H1 := hpre $$ H0
  wp_apply (h lg) $$ [Hp Hz H1] as %err Hq
  · iframe Hp Hz H1
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hw, Hsn⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright
    ihave Hr := hpost $$ [Hw Hsn]
    · iframe Hw Hsn
    iframe Hr; ipureintro; exact Heq

open Fs in
/-- (item 4, #92 hFd's spine arm) **Code's spine side after `TouchDirAll(cfg.DataDir)`** (`Fd'`'s spine arm):
`dataCodeFS` with the data directory's probe name `.touch` naming nothing (the call's success post, TouchDirAll.lean:102;
its leftover taken), `member`'s probe as before. -/
def dataCodeFSd (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Ino), dataView g (.first, J, i0) ∗ osPathS c.R c.dd (DFrac.own 1) jd ∗
      (∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js) ∗ (∃ q : Qp, osCallPerm (callKey c.R c.dd) q) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      snapDirPre (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
      osInv ∗ osAboveInv ∗ token g.γfo ∗
      ∃ (jm : Ino) (hd hm : NamesH), ⌜namesIn hd [go!".touch", go!"member"] ∧ namesIn hm [go!".touch", go!"snap"] ∧
          hd.cur !! go!".touch" = none⌝ ∗
        osSpineDur jd [go!"member"] jm ∗ osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
        osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗ WalFs.tmpEnt (hm.cur !! go!".touch"))

/-- (item 4) **`Fd`'s spine arm**: the store beside `dataCodeF`'s spine arm. -/
def btfFdS (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataCodeFS c cl g d)

/-- (item 4) **`Fd'`'s spine arm**: the store beside `dataCodeFSd`. -/
def btfFdST (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataCodeFSd c cl g d)

/-- (item 4) **`Fsn`'s spine arm**: the store beside `dataCodeFSt` (`DataSnapLend.lean`, what `dataSnapStepSS` takes). -/
def btfFsnS (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataCodeFSt c cl g d)

/-- `touchD.law` by cases on its input. -/
theorem bootFirstG.touchD.or (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 F0' G0 G0' : IProp GF)
    (hF : bootFirstG.touchD.law cfg F0 F0') (hG : bootFirstG.touchD.law cfg G0 G0') :
    bootFirstG.touchD.law cfg iprop(F0 ∨ G0) iprop(F0' ∨ G0') := by
  intro lg
  iintro %Φ ⟨Hp, Hz, (H0 | H0)⟩ HΦ
  · wp_apply (hF lg) $$ [Hp Hz H0] as %err Hq
    · iframe Hp Hz H0
    iapply HΦ
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, H1⟩)
    · ileft; iframe Hf; ipureintro; exact Hne
    · iright; isplitr
      · ipureintro; exact Heq
      ileft; iexact H1
  · wp_apply (hG lg) $$ [Hp Hz H0] as %err Hq
    · iframe Hp Hz H0
    iapply HΦ
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, H1⟩)
    · ileft; iframe Hf; ipureintro; exact Hne
    · iright; isplitr
      · ipureintro; exact Heq
      iright; iexact H1

/-- `touchM.law` by cases on its input, at a common `Fw`. -/
theorem bootFirstG.touchM.or (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 G0 Fw Fsn Gsn : IProp GF)
    (hF : bootFirstG.touchM.law cfg F0 Fw Fsn) (hG : bootFirstG.touchM.law cfg G0 Fw Gsn) :
    bootFirstG.touchM.law cfg iprop(F0 ∨ G0) Fw iprop(Fsn ∨ Gsn) := by
  intro lg
  iintro %Φ ⟨Hp, Hz, (H0 | H0)⟩ HΦ
  · wp_apply (hF lg) $$ [Hp Hz H0] as %err Hq
    · iframe Hp Hz H0
    iapply HΦ
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hw, Hsn⟩)
    · ileft; iframe Hf; ipureintro; exact Hne
    · iright; iframe Hw; isplitr
      · ipureintro; exact Heq
      ileft; iexact Hsn
  · wp_apply (hG lg) $$ [Hp Hz H0] as %err Hq
    · iframe Hp Hz H0
    iapply HΦ
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hw, Hsn⟩)
    · ileft; iframe Hf; ipureintro; exact Hne
    · iright; iframe Hw; isplitr
      · ipureintro; exact Heq
      iright; iexact Hsn

/-- **hTD at the instance**: `Fd` is `btfFdX` or its spine arm `btfFdS`, beside a rest `E` (what the later laws read,
carried through the touch); the first arm by `btfTouchD_holds`, the spine arm by `hTDs` (item 4: the spine touch's
lend from the leftover body waits on the arm discrimination, hss7's design batch). -/
theorem btfDataC_hTD (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG)) (P : BtFDataP GF)
    (E : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF)
    (hTDs : ∀ cfg (c : DataN) cl g γt d (Fa : IProp GF), c.dd = cfg.DataDir' →
      bootFirstG.touchD.law cfg iprop(Fa ∗ btfFdS c cl g γt d) iprop(Fa ∗ btfFdST c cl g γt d))
    (hFd : ∀ cfg dc cl g γt d, P.Fd cfg dc cl g γt d =
      iprop((btfFdX dc cl g γt d ∨ btfFdS dc cl g γt d) ∗ E cfg dc cl g γt d))
    (hFd' : ∀ cfg dc cl g γt d, P.Fd' cfg dc cl g γt d =
      iprop((btfFdT dc cl g γt d ∨ btfFdST dc cl g γt d) ∗ E cfg dc cl g γt d)) :
    ∀ cfg dc cl g γt (a : WalA GF) (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.touchD.law cfg iprop(compLeftAK a dc.dd ∗ (btfDataC P).Fd cfg dc cl g γt d)
        iprop(compLeftAK a dc.dd ∗ (btfDataC P).Fd' cfg dc cl g γt d) := by
  intro cfg dc cl g γt a d hdd
  simp only [btfDataC, hFd, hFd']
  refine bootFirstG.touchD.iff cfg _
    iprop(((compLeftAK a dc.dd ∗ E cfg dc cl g γt d) ∗ btfFdX dc cl g γt d) ∨
      ((compLeftAK a dc.dd ∗ E cfg dc cl g γt d) ∗ btfFdS dc cl g γt d)) _
    iprop(((compLeftAK a dc.dd ∗ E cfg dc cl g γt d) ∗ btfFdT dc cl g γt d) ∨
      ((compLeftAK a dc.dd ∗ E cfg dc cl g γt d) ∗ btfFdST dc cl g γt d)) ?_ ?_
    (bootFirstG.touchD.or cfg _ _ _ _ (btfTouchD_holds hT cfg dc cl g γt d _ hdd) (hTDs cfg dc cl g γt d _ hdd))
  · constructor
    · iintro ⟨Ha, (HF | HF), HE⟩
      · ileft; iframe Ha HF HE
      · iright; iframe Ha HF HE
    · iintro (⟨⟨Ha, HE⟩, HF⟩ | ⟨⟨Ha, HE⟩, HF⟩)
      · iframe Ha HE; ileft; iexact HF
      · iframe Ha HE; iright; iexact HF
  · constructor
    · iintro ⟨Ha, (HF | HF), HE⟩
      · ileft; iframe Ha HF HE
      · iright; iframe Ha HF HE
    · iintro (⟨⟨Ha, HE⟩, HF⟩ | ⟨⟨Ha, HE⟩, HF⟩)
      · iframe Ha HE; ileft; iexact HF
      · iframe Ha HE; iright; iexact HF

/-- **hTM at the instance**: `Fd'` as `btfDataC_hTD` leaves it; `Fsn` the first arm's output (`dataFsnM`, the first
open's token, the file-system invariants) or the spine arm's `btfFsnS`, beside the rest `E`; the spine arm by `hTMs`
(item 4, as `hTDs`). -/
theorem btfDataC_hTM (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG)) (P : BtFDataP GF)
    (E : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF)
    (hTMs : ∀ cfg (c : DataN) cl g γt d (Fa : IProp GF), c.dd = cfg.DataDir' →
      bootFirstG.touchM.law cfg iprop(Fa ∗ btfFdST c cl g γt d) Fa (btfFsnS c cl g γt d))
    (hFd' : ∀ cfg dc cl g γt d, P.Fd' cfg dc cl g γt d =
      iprop((btfFdT dc cl g γt d ∨ btfFdST dc cl g γt d) ∗ E cfg dc cl g γt d))
    (hFsn : ∀ cfg dc cl g γt d, P.Fsn cfg dc cl g γt d =
      iprop(((dataFsnM dc cl g γt d ∗ dataOpenTok cl g ∗ (Fs.osInv ∗ Fs.osAboveInv)) ∨ btfFsnS dc cl g γt d) ∗
        E cfg dc cl g γt d)) :
    ∀ cfg dc cl g γt (a : WalA GF) (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.touchM.law cfg iprop(compLeftAK a dc.dd ∗ (btfDataC P).Fd' cfg dc cl g γt d) (compLeftAK a dc.dd)
        ((btfDataC P).Fsn cfg dc cl g γt d) := by
  intro cfg dc cl g γt a d hdd
  simp only [btfDataC, hFd', hFsn]
  refine bootFirstG.touchM.conseq cfg _
    iprop(((compLeftAK a dc.dd ∗ E cfg dc cl g γt d) ∗ btfFdT dc cl g γt d) ∨
      ((compLeftAK a dc.dd ∗ E cfg dc cl g γt d) ∗ btfFdST dc cl g γt d)) _
    iprop(compLeftAK a dc.dd ∗ E cfg dc cl g γt d) _
    iprop((dataFsnM dc cl g γt d ∗ dataOpenTok cl g ∗ (Fs.osInv ∗ Fs.osAboveInv)) ∨ btfFsnS dc cl g γt d) ?_ ?_
    (bootFirstG.touchM.or cfg _ _ _ _ _ (btfTouchM_holds hT cfg dc cl g γt d _ hdd) (hTMs cfg dc cl g γt d _ hdd))
  · iintro ⟨Ha, (HF | HF), HE⟩
    · ileft; iframe Ha HF HE
    · iright; iframe Ha HF HE
  · iintro ⟨⟨Ha, HE⟩, Hsn⟩
    iframe Ha Hsn HE

end iris

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
