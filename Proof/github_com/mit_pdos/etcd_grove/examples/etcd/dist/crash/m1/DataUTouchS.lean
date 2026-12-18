/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4b: the two `TouchDirAll`s over a crashed first start's spine, and `dataU.touchData` /
`dataU.touchMember` at the realization `FDU`.** Go (fork `ffcd2bf6e`): `bootstrap.go:63-68` calls
`fileutil.TouchDirAll(cfg.Logger, cfg.DataDir)` and `TouchDirAll(cfg.Logger, cfg.MemberDir())`
(`client/pkg/fileutil/fileutil.go:49-84`); over directories a crashed first start left, each finds the directory
(`Exist`), syncs its parent (`:61`) and probes it (`IsDirWriteable`, `:36-45`: writes and removes `.touch`).

The developer-level fact: over an existing data or member directory, `TouchDirAll` changes nothing but the probe
name `.touch` of that directory, whose crash leaves it absent or an empty file. The mechanism: code's half of the
directory's claim off the spine (`dataCodeFSU`) with the spine body's half (`dataFirstLeftU`) lent per probe step,
the two halves' histories agreed through the spine row state (`spineRowU`, F-D4-10), the body's crash fact
`touchAllU` kept by each `.touch`-only step (`touchOk`).

Defs tier: lemmas and the realization's specs; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemove
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBoot

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (DataPh dataView osPathS_cleanAbsT nameOk_memberT)

section pure
variable [GooseExts]

/-- **A probe step keeps every crash's `.touch` absent or a file** (`touchOk`: the step writes only `.touch`, a file
or nothing). -/
theorem touchAllU_step {j : Ino} {h h' : NamesH} (hok : touchOk j h h') (ha : touchAllU j h) : touchAllU j h' := by
  intro K
  obtain ⟨-, hv2, -⟩ := jsStep_val hok
  rcases hv2 K with e | e
  · have := ha K
    unfold touchP at this ⊢
    rw [e]
    exact this
  · exact e

/-- (OPEN2-1) **A probe step on the data directory keeps `dataLeftNamesU`** (`touchOk`: only `.touch` written). -/
theorem dataLeftNamesU_stepD {jd jm : Ino} {hd hd' hm : NamesH} (hok : touchOk jd hd hd')
    (hL : dataLeftNamesU jd jm hd hm) : dataLeftNamesU jd jm hd' hm := by
  intro K
  refine ⟨fun b hb => ?_, (hL K).2⟩
  by_cases e : b = go!".touch"
  · subst e; simp
  · rw [(jsStep_val hok).1 K b e] at hb; exact (hL K).1 b hb

/-- (OPEN2-1) **A probe step on the member directory keeps `dataLeftNamesU`**. -/
theorem dataLeftNamesU_stepM {jd jm : Ino} {hd hm hm' : NamesH} (hok : touchOk jm hm hm')
    (hL : dataLeftNamesU jd jm hd hm) : dataLeftNamesU jd jm hd hm' := by
  intro K
  refine ⟨(hL K).1, fun b hb => ?_⟩
  by_cases e : b = go!".touch"
  · subst e; simp
  · rw [(jsStep_val hok).1 K b e] at hb; exact (hL K).2 b hb

end pure

section body
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- A probe leftover as `tmpEnt` (`DataUAlloc.touchLeft_tmp`'s statement, without its shape). -/
theorem touchLeft_tmpS (h : NamesH) :
    touchLeft (GF := GF) h ⊢ ⌜True⌝ ∗ WalFs.tmpEnt (h.cur !! go!".touch") := by
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, Hf⟩)
  · rw [h0]
    simp only [WalFs.tmpEnt]
    isplitr; · ipureintro; trivial
    iempintro
  · rw [hi]
    simp only [WalFs.tmpEnt]
    isplitr; · ipureintro; trivial
    iexact Hf

/-- A probe leftover, whole, is `touchLeft` (`tmpEnt` holds no directory). -/
theorem tmp_touchLeftU (h : NamesH) : WalFs.tmpEnt (GF := GF) (h.cur !! go!".touch") ⊢ touchLeft h := by
  unfold touchLeft
  cases hc : h.cur !! go!".touch" with
  | none =>
    simp only [WalFs.tmpEnt]
    iintro -
    ileft; ipureintro; trivial
  | some nd =>
    cases nd with
    | file i =>
      simp only [WalFs.tmpEnt]
      iintro H
      iright; iexists i; iframe H; ipureintro; first | rfl | trivial
    | dir J =>
      simp only [WalFs.tmpEnt]
      iintro H
      iexfalso; iexact H

/-- The spine `jd [member] jm` as its claim on `member`. -/
theorem spineMember1U (jd jm : Ino) :
    osSpineDur (GF := GF) jd [go!"member"] jm ⊢
      ∃ h1 : NamesH, osNames jd (.only [go!"member"]) DFrac.discard h1 ∗
        ⌜h1.cur !! go!"member" = some (.dir jm)⌝ := by
  rw [osSpineDur_cons]
  simp only [osSpineDur_nil]
  iintro ⟨%h1, %J1, #Hn, %hc, -, %hJ⟩
  subst hJ
  iexists h1
  iframe Hn
  ipureintro; exact hc

/-- **The spine body lends its half of `(jd, .except [member])`** (one probe step of `TouchDirAll(cfg.DataDir)`):
code's row state at the history `h` agrees the body's half with it; the abort gives the body back, the commit moves
both halves of the row state to the step's history, `touchAllU` kept. -/
theorem dataLeftU_dLend (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (h : NamesH) (Dd : backend.Data) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd h Dd) ⊢
      osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h ∗
      ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd h Dd) ∗
      ((osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h -∗ dataFirstLeftU c img g d) ∧
       (∀ h' : NamesH, ⌜touchOk jd h h'⌝ -∗ osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h' -∗
          ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd h Dd) ==∗
          dataFirstLeftU c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd h' Dd))) := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd', %js', %hs', %a, %n, %hs0, %Dd', %hp, #Hn, Hw, #Hsp, Hcl, Hidle, Hk, Hv, Hsn,
    %jm', %hd', %hm', %hta, #HsM, #HsS, Hed, Hem, Hdr⟩, Hx⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx with %he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := spineRowU_inj he
  subst e1 e2 e3 e4 e5 e6 e7
  obtain ⟨ta1, ta2, tln⟩ := hta
  isplitl [Hed]; · iexact Hed
  isplitl [Hx]; · iexact Hx
  isplit
  · iintro Hed
    iexists blank, jd', js', hs', a, n, hs0, Dd'
    iframe Hn Hw Hsp Hcl Hidle Hk Hv Hsn
    isplitr; · ipureintro; exact hp
    iexists jm', hd', hm'
    iframe HsM HsS Hed Hem Hdr
    ipureintro; exact ⟨ta1, ta2, tln⟩
  · iintro %h' %hok Hed Hx
    imod ghostVar_update_halves (spineRowU js' hs' jm' hm' jd' h' Dd') g.γdr _ _ $$ Hdr Hx with ⟨Hdr, Hx⟩
    imodintro
    isplitr [Hx]
    · iexists blank, jd', js', hs', a, n, hs0, Dd'
      iframe Hn Hw Hsp Hcl Hidle Hk Hv Hsn
      isplitr; · ipureintro; exact hp
      iexists jm', h', hm'
      iframe HsM HsS Hed Hem Hdr
      ipureintro; exact ⟨touchAllU_step hok ta1, ta2, dataLeftNamesU_stepD hok tln⟩
    · iexact Hx

/-- **The spine body lends its half of `(jm, .except [snap])`** (one probe step of `TouchDirAll(cfg.MemberDir())`),
as `dataLeftU_dLend`. -/
theorem dataLeftU_mLend (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (js : Ino) (hs : NamesH) (jm : Ino) (h : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm h jd hd Dd) ⊢
      osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h ∗
      ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm h jd hd Dd) ∗
      ((osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h -∗ dataFirstLeftU c img g d) ∧
       (∀ h' : NamesH, ⌜touchOk jm h h'⌝ -∗ osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h' -∗
          ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm h jd hd Dd) ==∗
          dataFirstLeftU c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm h' jd hd Dd))) := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd', %js', %hs', %a, %n, %hs0, %Dd', %hp, #Hn, Hw, #Hsp, Hcl, Hidle, Hk, Hv, Hsn,
    %jm', %hd', %hm', %hta, #HsM, #HsS, Hed, Hem, Hdr⟩, Hx⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx with %he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := spineRowU_inj he
  subst e1 e2 e3 e4 e5 e6 e7
  obtain ⟨ta1, ta2, tln⟩ := hta
  isplitl [Hem]; · iexact Hem
  isplitl [Hx]; · iexact Hx
  isplit
  · iintro Hem
    iexists blank, jd', js', hs', a, n, hs0, Dd'
    iframe Hn Hw Hsp Hcl Hidle Hk Hv Hsn
    isplitr; · ipureintro; exact hp
    iexists jm', hd', hm'
    iframe HsM HsS Hed Hem Hdr
    ipureintro; exact ⟨ta1, ta2, tln⟩
  · iintro %h' %hok Hem Hx
    imod ghostVar_update_halves (spineRowU js' hs' jm' h' jd' hd' Dd') g.γdr _ _ $$ Hdr Hx with ⟨Hdr, Hx⟩
    imodintro
    isplitr [Hx]
    · iexists blank, jd', js', hs', a, n, hs0, Dd'
      iframe Hn Hw Hsp Hcl Hidle Hk Hv Hsn
      isplitr; · ipureintro; exact hp
      iexists jm', hd', h'
      iframe HsM HsS Hed Hem Hdr
      ipureintro; exact ⟨ta1, touchAllU_step hok ta2, dataLeftNamesU_stepM hok tln⟩
    · iexact Hx

/-- **The spine body's data directory is a root** (read, the body kept): code's row state names `jd`. -/
theorem dataLeftU_root (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ⊢
      ⌜(c.dd, jd) ∈ g.R⌝ ∗ dataFirstLeftU c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd', %js', %hs', %a, %n, %hs0, %Dd', %hp, #Hn, Hw, #Hsp, Hcl, Hidle, Hk, Hv, Hsn,
    %jm', %hd', %hm', %hta, #HsM, #HsS, Hed, Hem, Hdr⟩, Hx⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx with %he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := spineRowU_inj he
  subst e1 e2 e3 e4 e5 e6 e7
  isplitr; · ipureintro; exact hp.2.1
  isplitr [Hx]
  rotate_left
  · iexact Hx
  iexists blank, jd', js', hs', a, n, hs0, Dd'
  iframe Hn Hw Hsp Hcl Hidle Hk Hv Hsn
  isplitr; · ipureintro; exact hp
  iexists jm', hd', hm'
  iframe HsM HsS Hed Hem Hdr
  ipureintro; exact hta

end body

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- Code's token for the spine arm's lends: half of the row state, half of `γk` unshot, the view at the spine marker. -/
def dataLdSpU (g : DataGU) (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i0 : Ino) :
    IProp GF :=
  iprop(ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ dataView g.toG (.run false, J0, i0))

/-- The store opened at the spine arm (`dataRmAUFS`'s opening): the body is `dataFirstLeftU`. -/
theorem dataSpineAccU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName) (E : CoPset)
    (hE : ↑Robust.dataN ⊆ E) (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i0 : Ino) :
    ⊢ dataStoreInvU (GF := GF) c img g γd -∗ Robust.dataPin g.γps γk0 -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ dataLdSpU g js hs jm hm jd hd Dd J0 i0 ={E, E \ ↑Robust.dataN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      dataView g.toG (.run false, J0, i0) ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
      ∃ d : DA, dataFirstLeftU c img g d ∗
        (dataFirstLeftU c img g d ={E \ ↑Robust.dataN, E}=∗ True) := by
  iintro #Hs #Hpin Hnc HLd
  iunfold dataLdSpU at HLd
  icases HLd with ⟨Hx, Hk, Hv⟩
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d γk0 $$ [Hb]
  · iframe Hb Hpin
  icases dataBodyU_first_spine c img g d J0 i0 $$ [Hb Hv] with ⟨Hb, Hv⟩
  · iframe Hb Hv
  imodintro
  iframe Hnc Hk Hv Hx
  iexists d
  iframe Hb
  iintro Hb
  iapply Hcl
  inext
  ileft
  iunfold dataRepU; iexists d; iframe Hd
  iunfold dataRestU
  isplitr; · ipureintro; exact hok
  isplitl [Hrm]; · iexact Hrm
  iexists DataPh.first
  iapply dataBodyU_of_first0
  iunfold dataBodyFirst0U
  iright; iexact Hb

/-- **The spine body's lender of `(jd, .except [member])`** for `TouchDirAll(cfg.DataDir)`'s probe. -/
theorem dataSpineLendDU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (Dd : backend.Data) (J0 i0 : Ino) :
    dataStoreInvU (GF := GF) c img g γd ∗ Robust.dataPin g.γps γk0 ⊢
      osNamesLend jd (.except [go!"member"]) (1 : Qp).half (touchOk jd)
        (fun h => dataLdSpU g js hs jm hm jd h Dd J0 i0) := by
  iintro ⟨#Hs, #Hpin⟩
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iapply osAUnc_coiter _ _ _ (dataLdSpU g js hs jm hm jd h Dd J0 i0) osAuMask $$ [] [HLd]
  rotate_left
  · iexact HLd
  iintro !> HLd
  unfold osAUncPre
  iintro Hnc
  imod dataSpineAccU c img g γd γk0 osAuMask dataN_sub_osAu js hs jm hm jd h Dd J0 i0 $$ Hs Hpin Hnc HLd with
    ⟨Hnc, Hk, Hv, Hx, %d, Hb, Hcl⟩
  icases dataLeftU_dLend c img g d js hs jm hm jd h Dd $$ [Hb Hx] with ⟨Hsr, Hx, Hback⟩
  · iframe Hb Hx
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask \ ↑Robust.dataN from Iris.Std.LawfulSet.empty_subset))
    with Hmcl
  imodintro
  isplitl [Hsr]; · iexact Hsr
  iframe Hnc
  isplit
  · iintro Hsr
    icases Hback with ⟨Hab, -⟩
    imod Hmcl with -
    ihave Hb := Hab $$ Hsr
    imod Hcl $$ Hb with -
    imodintro
    try dsimp only
    iunfold dataLdSpU
    iframe Hx Hk Hv
  · iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    icases Hback with ⟨-, Hco⟩
    imod Hmcl with -
    imod Hco $$ %(hn o) %hok Hn Hx with ⟨Hb, Hx⟩
    imod Hcl $$ Hb with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdSpU
    iframe Hx Hk Hv

/-- **The spine body's lender of `(jm, .except [snap])`** for `TouchDirAll(cfg.MemberDir())`'s probe. -/
theorem dataSpineLendMU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (js : Ino) (hs : NamesH) (jm jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i0 : Ino) :
    dataStoreInvU (GF := GF) c img g γd ∗ Robust.dataPin g.γps γk0 ⊢
      osNamesLend jm (.except [go!"snap"]) (1 : Qp).half (touchOk jm)
        (fun h => dataLdSpU g js hs jm h jd hd Dd J0 i0) := by
  iintro ⟨#Hs, #Hpin⟩
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iapply osAUnc_coiter _ _ _ (dataLdSpU g js hs jm h jd hd Dd J0 i0) osAuMask $$ [] [HLd]
  rotate_left
  · iexact HLd
  iintro !> HLd
  unfold osAUncPre
  iintro Hnc
  imod dataSpineAccU c img g γd γk0 osAuMask dataN_sub_osAu js hs jm h jd hd Dd J0 i0 $$ Hs Hpin Hnc HLd with
    ⟨Hnc, Hk, Hv, Hx, %d, Hb, Hcl⟩
  icases dataLeftU_mLend c img g d js hs jm h jd hd Dd $$ [Hb Hx] with ⟨Hsr, Hx, Hback⟩
  · iframe Hb Hx
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask \ ↑Robust.dataN from Iris.Std.LawfulSet.empty_subset))
    with Hmcl
  imodintro
  isplitl [Hsr]; · iexact Hsr
  iframe Hnc
  isplit
  · iintro Hsr
    icases Hback with ⟨Hab, -⟩
    imod Hmcl with -
    ihave Hb := Hab $$ Hsr
    imod Hcl $$ Hb with -
    imodintro
    try dsimp only
    iunfold dataLdSpU
    iframe Hx Hk Hv
  · iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    icases Hback with ⟨-, Hco⟩
    imod Hmcl with -
    imod Hco $$ %(hn o) %hok Hn Hx with ⟨Hb, Hx⟩
    imod Hcl $$ Hb with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdSpU
    iframe Hx Hk Hv

/-- The spine body's data directory is a root (the store opened to read it). -/
theorem dataSpineRootU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i0 : Ino) :
    ⊢ dataStoreInvU (GF := GF) c img g γd -∗ Robust.dataPin g.γps γk0 -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ dataLdSpU g js hs jm hm jd hd Dd J0 i0 ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataLdSpU g js hs jm hm jd hd Dd J0 i0 ∗ ⌜(c.dd, jd) ∈ g.R⌝ := by
  iintro #Hs #Hpin Hnc HLd
  imod dataSpineAccU c img g γd γk0 ⊤ CoPset.subseteq_top js hs jm hm jd hd Dd J0 i0 $$ Hs Hpin Hnc HLd with
    ⟨Hnc, Hk, Hv, Hx, %d, Hb, Hcl⟩
  icases dataLeftU_root c img g d js hs jm hm jd hd Dd $$ [Hb Hx] with ⟨%hR, Hb, Hx⟩
  · iframe Hb Hx
  imod Hcl $$ Hb with -
  imodintro
  iframe Hnc
  isplitl [Hx Hk Hv]
  · iunfold dataLdSpU; iframe Hx Hk Hv
  ipureintro; exact hR

end lend

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`TouchDirAll(cfg.DataDir)` over a crashed first start's spine** (`bootstrap.go:63`): the data directory exists
(`.dir jd`), code's half of `(jd, .except [member])` with the spine body's half lent (`dataSpineLendDU`). -/
theorem dataU.touchData_spine (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (g : DataGU) (γd : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗ dataCodeFSU c img g }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; (⌜err = GoInterface.nil⌝ ∗ dataCodeFSUT c img g (dataFSTouchUD c img g)) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, #Hs, Hc⟩ HΦ
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfs⟩
  iunfold dataHU at HH
  icases HH with ⟨#Hos, #Hab, #Hsi, -⟩
  iunfold dataCodeFSU at Hc; iunfold dataCodeFSUT at Hc
  icases Hc with ⟨%jd, %J0, %i0, Hv, Hp, ⟨%jm, %js, %hd, %hm, %hs, %Dd, #Hsp, #HsM, Hed, Hem, Hdb, Hdr, Hnc0, HT⟩,
    ⟨%q, Hcp⟩, Hk, #Hph⟩
  ihave #Hph' := Hph
  icases Hph' with ⟨%γk0, #Hpin, -⟩
  have hlen' : c.dd.length < 2 ^ 60 := by have := hfs.2.1; omega
  rw [← hdd]
  -- the probe state: the snapshot directory's prefix and the two leftovers
  iunfold dataFSTouchU at HT
  icases HT with ⟨Hsd, Htd, Htm⟩
  icases touchLeft_tmpS hd $$ Htd with ⟨-, Htd⟩
  ihave #HL := dataSpineLendDU c img g γd γk0 js hs jm hm jd Dd J0 i0 $$ [Hs Hpin]
  · iframe Hs Hpin
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT cfg.Logger' g.R c.dd (.dir jd 0) (DFrac.own 1) q (.except [go!"member"]) (1 : Qp).half
    (1 : Qp).half hd (fun h => dataLdSpU g js hs jm hm jd h Dd J0 i0) (fun _ _ => iprop(True)) hlen'
    (Qp.half_add_half 1) (by simp [NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  wp_apply hT1 $$ [Hp Hcp Hed Hdr Hk Hv Htd] as %terr ⟨#Hfe, Hp, Hcp, %h', Hed, HLd, Htd', %hpo, -⟩
  · iframe Hp Hcp Hed Htd
    iframe #
    iunfold dataLdSpU
    iframe Hdr Hk Hv
  iunfold dataLdSpU at HLd
  icases HLd with ⟨Hdr, Hk, Hv⟩
  iapply HΦ
  cases terr with
  | ok e =>
    iright
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
  ileft
  isplitr; · ipureintro; rfl
  iunfold dataCodeFSUT
  iexists jd, J0, i0
  iframe Hv Hp Hk Hph
  isplitl [Hed Hsd Hem Htm Hdb Hdr Hnc0]
  · iexists jm, js, h', hm, hs, Dd
    iframe Hsp HsM Hed Hem Hdb Hdr Hnc0
    iunfold dataFSTouchUD
    iframe Hsd Htm
    ipureintro; exact hpo.1 rfl
  iexists q; iexact Hcp

/-- **`TouchDirAll(cfg.MemberDir())` over a crashed first start's spine** (`bootstrap.go:67-68`): the member directory
exists (`.dir jm`, the spine's `member`, F-D4-9), its path from the data directory's (a root, the body's fact) and the
spine's claim on `member`; code's half of `(jm, .except [snap])` with the spine body's half lent (`dataSpineLendMU`). -/
theorem dataU.touchMember_spine (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (g : DataGU) (γd : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗ dataCodeFSUT c img g (dataFSTouchUD c img g) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #(path.joinModel [cfg.DataDir', go!"member"])))
    {{ (err : GoInterface), RET #err; (⌜err = GoInterface.nil⌝ ∗ dataCodeFSUT c img g (dataFSTouchUM c img g)) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, #Hs, Hc⟩ HΦ
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfs⟩
  iunfold dataHU at HH
  icases HH with ⟨#Hos, #Hab, #Hsi, -⟩
  iunfold dataCodeFSUT at Hc
  icases Hc with ⟨%jd, %J0, %i0, Hv, Hp, ⟨%jm, %js, %hd, %hm, %hs, %Dd, #Hsp, #HsM, Hed, Hem, Hdb, Hdr, Hnc0, HT⟩,
    ⟨%q, Hcp⟩, Hk, #Hph⟩
  iunfold dataFSTouchUD at HT
  icases HT with ⟨Hsd, %htd, Htm⟩
  ihave #Hph' := Hph
  icases Hph' with ⟨%γk0, #Hpin, -⟩
  -- the data directory is a root (the body's fact), so its path at `discard` beside code's
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod dataSpineRootU c img g γd γk0 js hs jm hm jd hd Dd J0 i0 $$ Hs Hpin Hnc [Hdr Hk Hv] with ⟨Hnc, HLd, %hR⟩
  · iunfold dataLdSpU; iframe Hdr Hk Hv
  imodintro
  isplitl [Hnc]; · iexact Hnc
  icases rootPathDiscardU g.R c.dd _ jd hR $$ Hp with ⟨Hp, #HpD⟩
  icases osPathS_cleanAbsT g.R c.dd _ jd $$ Hp with ⟨Hp, %hclA⟩
  icases spineMember1U jd jm $$ HsM with ⟨%h1, #Hm1, %hm1⟩
  ihave #HpM := Fs.osPathS_child g.R c.dd go!"member" DFrac.discard jd jm h1 nameOk_memberT hm1 $$ HpD Hm1
  icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd q $$ HpD Hcp with ⟨-, Hcp⟩
  rw [← hdd, WalFs.join_child hclA nameOk_memberT]
  have hlen' : (child c.dd go!"member").length < 2 ^ 60 := by
    have h6 : (go!"member" : GoString).length = 6 := by decide
    have := hfs.2.1
    simp only [child, List.length_append, List.length_cons, h6]
    omega
  icases touchLeft_tmpS hm $$ Htm with ⟨-, Htm⟩
  ihave #HL := dataSpineLendMU c img g γd γk0 js hs jm jd hd Dd J0 i0 $$ [Hs Hpin]
  · iframe Hs Hpin
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT cfg.Logger' g.R (child c.dd go!"member") (.dir jm 0) DFrac.discard q (.except [go!"snap"])
    (1 : Qp).half (1 : Qp).half hm (fun h => dataLdSpU g js hs jm h jd hd Dd J0 i0) (fun _ _ => iprop(True)) hlen'
    (Qp.half_add_half 1) (by simp [NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  wp_apply hT1 $$ [Hcp Hem HLd Htm] as %terr ⟨#Hfe, -, Hcp, %h', Hem, HLd, Htm', %hpo, -⟩
  · iframe Hcp Hem HLd Htm
    iframe #
  iunfold dataLdSpU at HLd
  icases HLd with ⟨Hdr, Hk, Hv⟩
  icases Fs.osCallPerm_unchild g.R c.dd go!"member" _ jd q $$ HpD Hcp with ⟨-, Hcp⟩
  iapply HΦ
  cases terr with
  | ok e =>
    iright
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
  ileft
  isplitr; · ipureintro; rfl
  iunfold dataCodeFSUT
  iexists jd, J0, i0
  iframe Hv Hp Hk Hph
  isplitl [Hed Hsd Hem Hdb Hdr Hnc0]
  · iexists jm, js, hd, h', hs, Dd
    iframe Hsp HsM Hed Hem Hdb Hdr Hnc0
    iunfold dataFSTouchUM
    iframe Hsd
    ipureintro; exact ⟨htd, hpo.1 rfl⟩
  iexists q; iexact Hcp

end wp

section top
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`dataU.touchData.spec` at the realization `FDU`** (row D4; `bootstrap.go:63`): code's side in the first arm
(`dataU.touchData_first`) or the spine arm (`dataU.touchData_spine`); the store's handle back on both arms of the
result. -/
theorem dataU.touchData_holds [go.BasicIntoValInj] (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir')
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.touchData.spec (FDU c imgF p lim L) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd
  simp only [FDU]
  generalize imgF L = img
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreU at Hst
  icases Hst with ⟨%g, %hg, #Hs, Hpre⟩
  iunfold dataCodePreU at Hpre
  icases Hpre with ⟨(⟨%x, %hsm, Hfx⟩ | Hfs), Hfin, Hct, Hcq, Hrm⟩
  · wp_apply (dataU.touchData_first hT c img cfg hdd g γd x) $$ [Hfx] as %err Her
    · iframe Hz Hs Hfx
    iapply HΦ
    icases Her with (⟨%he, %x', %hD, Hfx'⟩ | ⟨%he, Hfe⟩)
    · ileft
      isplitr; · ipureintro; exact he
      iunfold isDataStoreUD; iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs; iunfold dataCodePreUD; iframe Hfin Hct Hcq Hrm
      ileft; iexists x'; iframe Hfx'; ipureintro; exact ⟨hD.1, hD.2.trans hsm⟩
    · iright
      isplitr; · ipureintro; exact he
      iframe Hfe
  · wp_apply (dataU.touchData_spine hT c img cfg hdd g γd) $$ [Hfs] as %err Her
    · iframe Hz Hs Hfs
    iapply HΦ
    icases Her with (⟨%he, Hfs'⟩ | ⟨%he, Hfe⟩)
    · ileft
      isplitr; · ipureintro; exact he
      iunfold isDataStoreUD; iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs; iunfold dataCodePreUD; iframe Hfin Hct Hcq Hrm
      iright; iexact Hfs'
    · iright
      isplitr; · ipureintro; exact he
      iframe Hfe

/-- **`dataU.touchMember.spec` at the realization `FDU`** (row D4; `bootstrap.go:67-68`): code's side in the first arm
(`dataU.touchMember_first`: on success the row names `member`, `isDataStoreUM`) or the spine arm
(`dataU.touchMember_spine`, which `isDataStoreUM` admits). -/
theorem dataU.touchMember_holds [go.BasicIntoValInj] (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir')
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.touchMember.spec (FDU c imgF p lim L) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd
  simp only [FDU]
  generalize imgF L = img
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreUD at Hst
  icases Hst with ⟨%g, %hg, #Hs, Hpre⟩
  iunfold dataCodePreUD at Hpre
  icases Hpre with ⟨(⟨%x, %hD, Hfx⟩ | Hfs), Hfin, Hct, Hcq, Hrm⟩
  · wp_apply (dataU.touchMember_first hT c img cfg hdd g γd x hD.1) $$ [Hfx] as %err Her
    · iframe Hz Hs Hfx
    iapply HΦ
    icases Her with (⟨%he, %x', %hx', Hfx'⟩ | ⟨%he, Hfe⟩)
    · ileft
      isplitr; · ipureintro; exact he
      iunfold isDataStoreUM; iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs; iunfold dataCodePreUM; iframe Hfin Hct Hcq Hrm
      ileft; iexists x'; iframe Hfx'; ipureintro
      exact ⟨hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2.trans hD.2⟩
    · iright
      isplitr; · ipureintro; exact he
      iframe Hfe
  · wp_apply (dataU.touchMember_spine hT c img cfg hdd g γd) $$ [Hfs] as %err Her
    · iframe Hz Hs Hfs
    iapply HΦ
    icases Her with (⟨%he, Hfs'⟩ | ⟨%he, Hfe⟩)
    · ileft
      isplitr; · ipureintro; exact he
      iunfold isDataStoreUM; iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs; iunfold dataCodePreUM; iframe Hfin Hct Hcq Hrm
      iright; iexact Hfs'
    · iright
      isplitr; · ipureintro; exact he
      iframe Hfe

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
