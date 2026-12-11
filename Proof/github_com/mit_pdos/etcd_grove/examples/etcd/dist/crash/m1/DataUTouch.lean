/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: `TouchDirAll(cfg.DataDir)` at a first start, over the boot-stage data store (`DataU.lean`).**
Go (fork `ffcd2bf6e`): `bootstrap.go:63` calls `fileutil.TouchDirAll(cfg.Logger, cfg.DataDir)`
(`client/pkg/fileutil/fileutil.go:49-84`). The data directory exists (code holds its path, a root), so the call is
`TouchDirAll.spec`'s `.dir jd` case: `Exist` answers `true`, the parent's `syncDir`, then the probe
`IsDirWriteable(dd)` (`:36-45`) writes and removes `dd/.touch`. The probe runs on the data directory's claim that holds
`.touch` (`DirCl.touchN`), code's half with the store's half lent per step (`dataProbeLendDU`, the old
`dataProbeLendD` of `robust/BtFTouch.lean` on the archive `d4-hsc-integ`, without the overlay). A step writes only
`.touch` and keeps the `first` body's crash facts (`dataTouchD_stepU`). On an error (`fileutil.go:61, :84`) the claim is
back at its new history (`.touch` nothing or the probe file), so the store is given back on both arms.

Premises on the body that `DataU.lean` is to provide (findings F-D4-4, accepted 2026-12-11; stated as hypotheses
until the body's sha lands): the store's persistent part gives `osInv ∗ osAboveInv` (`hOs`).

Defs tier: lemmas; the Go call's theorem is `DataUTouchD.lean`'s. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataTouchM

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

/-! ## The pure carries of a probe step on the data directory's claim -/

section pure
variable [GooseExts]

theorem dataLeftHA_touchDU {jd : Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat} {blank : Bool}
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

theorem dataGoneTie_touchDU {jd : Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat} {d : DataAbs}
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

theorem dataMsTie_touchDU {jd : Ino} {cd cd' : DirCl} {ms : DataSub}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (H : dataMsTie jd cd ms) : dataMsTie jd cd' ms := by
  intro jm cm ss he
  obtain ⟨h1, h2⟩ := H jm cm ss he
  exact ⟨(hV1 _ _ (by decide)).trans h1, h2⟩

theorem dataMkDur_touchDU {jd : Ino} {cd cd' : DirCl} {ms : DataSub} {n : Nat}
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

/-- **A lent probe step on the data directory's claim** (`touchOk`) keeps the `first` body's crash facts. -/
theorem dataTouchD_stepU {jd : Ino} {cd0 : DirCl} {ms : DataSub} {n : Nat} {blank : Bool}
    {d : DataAbs} {h h' : NamesH} (hok : touchOk jd h h')
    (H : dataGoneTie jd (cd0.setTouch h) ms n d ∧ dataLeftHA jd (cd0.setTouch h) ms n blank ∧
      dataMsTie jd (cd0.setTouch h) ms ∧ (DataSub.snapMade ms = true → dataMkDur jd (cd0.setTouch h) ms n)) :
    dataGoneTie jd (cd0.setTouch h') ms n d ∧ dataLeftHA jd (cd0.setTouch h') ms n blank ∧
      dataMsTie jd (cd0.setTouch h') ms ∧
      (DataSub.snapMade ms = true → dataMkDur jd (cd0.setTouch h') ms n) := by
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
      (fun y hy => by simp [NamesH.log, hy]) c' hc'
    exact hK c'' hc'' y e' E (hsub _ hy) hyn
  exact ⟨dataGoneTie_touchDU hV1 hH H.1, dataLeftHA_touchDU hV1 hV2 hH H.2.1, dataMsTie_touchDU hV1 H.2.2.1,
    fun hs => dataMkDur_touchDU hV1 hH (H.2.2.2 hs)⟩

end pure

/-! ## The store opened at `first` -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The spine arm holds the row state whole: code's half refutes it. -/
theorem dataFirstLeftU_rowC (c : DataNU) (g : DataGU) (d : DA) (x : Ino × DirCl × DataSub × backend.Data) :
    dataFirstLeftU (GF := GF) c g d ∗ ghostVar g.γdr (1 : Qp).half x ⊢ False := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js, %hs, %a, %n, %hs0, -, -, -, -, -, -, ⟨%y, H1⟩, -⟩, H2⟩
  ihave %h := ghostVar_valid_2 g.γdr y 1 x (1 : Qp).half $$ H1 H2
  exfalso
  have h1 := h.1
  rw [Qp.le_iff] at h1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one] at h1
  grind

/-- **The store at `first`, opened at a step, with code's row** (`notCrashed` refutes the crashed side; code's view
at `first` refutes `opened`/`moved`, its half of the row state the spine arm): the body's row is code's `x`, with its
crash facts, the body's half of the data directory's claims and of the row state; closed at new claims of the data
directory `cd'` keeping the facts, the rest of the body as it was. -/
theorem dataFirstAccDU (c : DataNU) (g : DataGU) (γd : GName) (E : CoPset) (hE : ↑dataN ⊆ E) (Jv iv : Ino)
    (x : Ino × DirCl × DataSub × backend.Data) :
    ⊢ dataStoreInvU c g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗ ghostVar g.γdr (1 : Qp).half x ={E, E \ ↑dataN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half x ∗
      ∃ (blank : Bool) (n : Nat) (a : DataAbs),
        ⌜dataGoneTie x.1 x.2.1 x.2.2.1 n a ∧ dataLeftHA x.1 x.2.1 x.2.2.1 n blank ∧ dataMsTie x.1 x.2.1 x.2.2.1 ∧
          (DataSub.snapMade x.2.2.1 = true → dataMkDur x.1 x.2.1 x.2.2.1 n)⌝ ∗
        x.2.1.own x.1 (1 : Qp).half ∗ ghostVar g.γdr (1 : Qp).half x ∗
        (∀ cd' : DirCl,
          ⌜dataGoneTie x.1 cd' x.2.2.1 n a ∧ dataLeftHA x.1 cd' x.2.2.1 n blank ∧ dataMsTie x.1 cd' x.2.2.1 ∧
            (DataSub.snapMade x.2.2.1 = true → dataMkDur x.1 cd' x.2.2.1 n)⌝ -∗
          cd'.own x.1 (1 : Qp).half -∗ ghostVar g.γdr (1 : Qp).half (x.1, cd', x.2.2.1, x.2.2.2) ={E \ ↑dataN, E}=∗
          True) := by
  iintro #Hs Hnc Hvw Hx
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, %ph, Hb⟩
  rcases ph with _ | _ | _ | _ | _ | _ | _
  rotate_left
  · -- opened
    simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · iunfold dataDbOpened at Hop; iexfalso; iexact Hop
    · iunfold dataDbOpened at Hop; iexfalso; iexact Hop
    · iunfold dataDbOpened at Hop
      icases Hop with ⟨-, %γo, -, -, -, -, -, %J, Hv⟩
      icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
      simp at hv
  · -- moved
    simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, -, -, -, Hnv, -⟩
    iunfold dataDbNameV at Hnv
    icases Hnv with ⟨-, Hv⟩
    icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
    simp at hv
  · simp only [dataBodyU]; iexfalso; iexact Hb
  · simp only [dataBodyU]; iexfalso; iexact Hb
  · simp only [dataBodyU]; iexfalso; iexact Hb
  · simp only [dataBodyU]; iexfalso; iexact Hb
  -- first
  simp only [dataBodyU]
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsnaps, Hauth⟩ | HL)
  rotate_left
  · iexfalso; iapply dataFirstLeftU_rowC c g d x
    iframe HL Hx
  obtain ⟨ha, hft, hgone, hmk⟩ := htie
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL⟩ := hdirs
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst hxe
  imodintro
  iframe Hnc Hvw Hx
  iexists blank, n, a
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hmk⟩
  iframe Hcd Hdr
  iintro %cd' %hp Hcd Hdr
  obtain ⟨hg', hL', hmt', hmk'⟩ := hp
  iapply Hclose
  inext
  ileft
  iunfold dataRepU
  iexists d
  iframe Hw
  iunfold dataRestU
  isplitr
  · ipureintro; exact hok
  iexists DataPh.first
  simp only [dataBodyU]
  ileft
  iexists blank, jd, cd', ms, n, Dd, a
  isplitr
  · ipureintro; exact ⟨ha, hft, hg', hmk'⟩
  iframe Hdbf Hsnaps Hauth
  iunfold dataDirs
  isplitr
  · ipureintro; exact ⟨hR, hrw, hcl, hlen, hL'⟩
  iframe Hcd Hsr Hcn Hdr
  ipureintro; exact hmt'

/-- **The data directory's probe lender's token**: code's half of the row state at the data directory's claims
`cd0.setTouch h` (the probe's claim at `h`), and code's half of the view at `first`. -/
def dataLdDU (g : DataGU) (jd : Ino) (cd0 : DirCl) (ms : DataSub) (Dd : backend.Data) (Jv iv : Ino)
    (h : NamesH) : IProp GF :=
  iprop(ghostVar g.γdr (1 : Qp).half ((jd, cd0.setTouch h, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv))

theorem dataN_sub_osAuMaskU : (↑dataN : CoPset) ⊆ Fs.osAuMask := by
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

/-- **The store lends its half of the data directory's claim on `.touch` to a probe** (`touchOk`): per step, the store
opened (`dataFirstAccDU`), the body's half of that claim given; at the commit the row state moves to the step's
history on both halves, the crash facts carried (`dataTouchD_stepU`). -/
theorem dataProbeLendDU (c : DataNU) (g : DataGU) (γd : GName) (jd : Ino) (cd0 : DirCl)
    (ms : DataSub) (Dd : backend.Data) (Jv iv : Ino) :
    dataStoreInvU (GF := GF) c g γd ⊢
      osNamesLend jd cd0.touchN (1 : Qp).half (touchOk jd) (dataLdDU g jd cd0 ms Dd Jv iv) := by
  iintro #Hs
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iunfold dataLdDU at HLd
  icases HLd with ⟨Hdr, Hvw⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
      ((jd, cd0.setTouch h, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
  rotate_left
  · iframe Hdr Hvw
  iintro !> ⟨Hdr, Hvw⟩
  unfold Fs.osAUncPre
  iintro Hnc
  imod dataFirstAccDU (GF := GF) c g γd Fs.osAuMask dataN_sub_osAuMaskU Jv iv
    ((jd, cd0.setTouch h, ms, Dd) : Ino × DirCl × DataSub × backend.Data) $$ Hs Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcd, Hdr2, Hback⟩
  dsimp only at hp
  icases (DirCl.own_setTouch (GF := GF) jd (1 : Qp).half cd0 h).1 $$ Hcd with ⟨Hn, Hrest⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn]
  · iexact Hn
  iframe Hnc
  isplit
  · -- abort: the body as it was
    iintro Hn
    imod Hmcl with -
    ihave Hcd := (DirCl.own_setTouch (GF := GF) jd (1 : Qp).half cd0 h).2 $$ [Hn Hrest]
    · iframe Hn Hrest
    imod Hback $$ %(cd0.setTouch h) %hp Hcd Hdr2 with -
    imodintro
    try dsimp only
    iframe Hdr Hvw
  · -- commit: the row at the step's history
    iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod ghostVar_update_halves
      ((jd, cd0.setTouch (hn o), ms, Dd) : Ino × DirCl × DataSub × backend.Data)
      g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod Hmcl with -
    have hp' := dataTouchD_stepU (cd0 := cd0) (ms := ms) hok hp
    ihave Hcd := (DirCl.own_setTouch (GF := GF) jd (1 : Qp).half cd0 (hn o)).2 $$ [Hn Hrest]
    · iframe Hn Hrest
    imod Hback $$ %(cd0.setTouch (hn o)) %hp' Hcd Hdr2 with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdDU
    iframe Hdr Hvw

end iris

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`TouchDirAll(cfg.Logger, cfg.DataDir)` on code's side at a first start's row `x`** (`dataCodeFxU`; D4, the
dataDirs arm): `TouchDirAll.spec` at `.dir jd` (the data directory exists: code's path to the root `jd`), its probe on
the claim of `jd` holding `.touch` under the store's lend (`dataProbeLendDU`), the leftover probe file read at the
claim's current entries (its coherence). On both arms (`fileutil.go:61, :84` errors; batch 3's error arm) code's
side comes back at the row whose claim is at the call's last history, `.touch` nothing or the probe file; the row's
naming tie read from the body after the call. `hOs`: the store's persistent part gives `osInv ∗ osAboveInv`
(F-D4-4, accepted; a premise until the body lands). -/
theorem dataU.touchData_first (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (c : DataNU) (hOs : ∀ g γd, dataStoreInvU (GF := GF) c g γd ⊢ osInv ∗ osAboveInv)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (g : DataGU) (γd : GName) (x : Ino × DirCl × DataSub × backend.Data) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c g γd ∗ dataCodeFxU c g x }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∗
        ∃ x' : Ino × DirCl × DataSub × backend.Data, dataCodeFxU c g x' }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, #Hs, Hc⟩ HΦ
  ihave HO := hOs g γd $$ Hs
  icases HO with ⟨#Hos, #Hab⟩
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfs⟩
  iunfold dataHU at HH
  icases HH with ⟨#Hsi, -⟩
  obtain ⟨jx, cd, ms, Dd⟩ := x
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hx, Hnc0, Hdr, Hrc, Hdbc, HtD, HtM⟩
  obtain ⟨hjd, hmt⟩ := hx
  dsimp only at hjd hmt
  subst jx
  iunfold dataRowC at Hrc
  icases Hrc with ⟨Hcd, Hms⟩
  have hlen' : c.dd.length < 2 ^ 60 := by have := hfs.2.1; omega
  rw [← hdd]
  icases (DirCl.own_touch (GF := GF) jd (1 : Qp).half cd).1 $$ Hcd with ⟨Hn, Hrest⟩
  imod Fs.osNames_histCoh g.R jd cd.touchN _ cd.touchH CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hv : cd.val jd (fun _ => True) go!".touch" = cd.touchH.cur !! go!".touch" := by
    rw [DirCl.val_touch]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cd)
  dsimp only
  rw [hv]
  ihave #HL := dataProbeLendDU (GF := GF) c g γd jd cd ms Dd Jv iv $$ Hs
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT cfg.Logger' g.R c.dd (.dir jd 0) (DFrac.own 1) 1 cd.touchN (1 : Qp).half (1 : Qp).half cd.touchH
    (dataLdDU g jd cd ms Dd Jv iv) (fun _ _ => iprop(True)) hlen' (Qp.half_add_half 1) (DirCl.touchN_mem cd)
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hT1 $$ [Hp Hcp Hn Hdr Hvw HtD] as %terr ⟨#Hfe, Hp, Hcp, %h', Hn, HLd, Htd', %hpo, -⟩
  · iframe Hp Hcp Hn HtD
    iframe #
    iunfold dataLdDU
    rw [DirCl.setTouch_touchH]
    iframe Hdr Hvw
  iintro Hnc
  imod Fs.osNames_histCoh g.R jd cd.touchN _ h' CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh'⟩
  have hv' : (cd.setTouch h').val jd (fun _ => True) go!".touch" = h'.cur !! go!".touch" := by
    rw [DirCl.setTouch_val_touch]
    exact hcoh'.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cd)
  iunfold dataLdDU at HLd
  icases HLd with ⟨Hdr, Hvw⟩
  -- the row's naming tie, read from the body (the lend kept it at each step)
  imod dataFirstAccDU (GF := GF) c g γd ⊤ CoPset.subseteq_top Jv iv
    ((jd, cd.setTouch h', ms, Dd) : Ino × DirCl × DataSub × backend.Data) $$ Hs Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcd2, Hdr2, Hback⟩
  imod Hback $$ %(cd.setTouch h') %hp Hcd2 Hdr2 with -
  have hmt' : dataMsTie jd (cd.setTouch h') ms := hp.2.2.1
  ihave Hcd := (DirCl.own_setTouch (GF := GF) jd (1 : Qp).half cd h').2 $$ [Hn Hrest]
  · iframe Hn Hrest
  imodintro
  iframe Hnc
  iapply HΦ
  isplitl []
  · cases terr with
    | ok e =>
      iright
      isplitr
      · ipureintro; intro hc; cases hc
      iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
    | nil =>
      ileft; ipureintro; rfl
  iexists ((jd, cd.setTouch h', ms, Dd) : Ino × DirCl × DataSub × backend.Data)
  iunfold dataCodeFxU
  iexists jd, Jv, iv
  iframe Hvw Hp Hcp Hk Hdr Hdbc HtM
  isplitr
  · ipureintro; exact ⟨rfl, hmt'⟩
  isplitl [Hnc0]
  · icases Hnc0 with ⟨%nc, Hlb, %hjs⟩
    iexists nc
    iframe Hlb
    ipureintro; exact hjs
  isplitl [Hcd Hms]
  · iunfold dataRowC
    iframe Hcd Hms
  dsimp only
  rw [hv']
  iexact Htd'

end wp

end Skel
end etcd_dist
end EtcdGrove
end Perennial
