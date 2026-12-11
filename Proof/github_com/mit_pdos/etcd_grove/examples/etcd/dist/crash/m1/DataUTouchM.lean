/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: `TouchDirAll(cfg.MemberDir())` at a first start, over the boot-stage data store (`DataU.lean`).**
Go (fork `ffcd2bf6e`): `bootstrap.go:67` calls `fileutil.TouchDirAll(cfg.Logger, cfg.MemberDir())`
(`client/pkg/fileutil/fileutil.go:49-84`). The port of `robust/DataTouchM.lean`'s lends (`dataPrepM`, `dataMkLendM`,
`dataProbeLend`, `dataAgreeM`) to the new store, without the overlay. The prep splits the data directory's claims at
`member` on both halves (`dirCl_toNameU`). If the row has no member directory (`ms = none`: `member` absent in the
claim, `dataLeftHA` with the claim's coherence), the call is `TouchDirAll.spec`'s `.absent` case: the store lends its
half of `(jd, .only [member])` to the `mkdir` and the new directory's half to its probe; at the `mkdir`'s commit the
row names the new directory, its whole claim half the body's and half code's. Else (`.dir jm`, a member directory a
crashed start left) the probe runs on `member`'s claim holding `.touch`, under the store's probe lend, through a spine
`dd → member` out of shares of code's path and claim. On every arm (the error arms, `fileutil.go:49-84`, included)
code's side is rebuilt at the row the call leaves: after an error of the `.absent` case, `member` names nothing (the row
as before) or a directory of files (`tmpSubQ`), the new directory's row, code's half of its claim from the lend.

Defs tier: lemmas; the theorem over the Go call is a triple on the store's parts (`dataU.touchMember_first`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen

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

section pure
variable [GooseExts]

theorem splitM_val_touch (j : Ino) (K : Nat → Prop) (h1 h2 : NamesH) :
    (DirCl.split go!"member" h1 h2).val j K go!".touch" = h2.valAfter j K go!".touch" := by
  simp only [DirCl.val]
  exact if_neg (by decide)

/-- `dataJsTouchOrRmBelow` holds of a row with no snapshot directory. -/
theorem dataJsTouchOrRmBelow_noSnap (jd jm : Ino) (cd cm : DirCl) (Dd : backend.Data) (nc : Nat) :
    dataJsTouchOrRmBelow ((jd, cd, (some (jm, cm, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) nc := by
  intro jm0 cm0 js hs hx
  simp at hx

theorem dataJsTouchOrRmBelow_none (jd : Ino) (cd : DirCl) (Dd : backend.Data) (nc : Nat) :
    dataJsTouchOrRmBelow ((jd, cd, (none : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) nc := by
  intro jm0 cm0 js hs hx
  simp at hx

end pure

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- `dataFirstAccDU2` at a row given by its parts. -/
theorem dataFirstAccDU3 (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (E : CoPset)
    (hE : ↑dataN ⊆ E) (Jv iv : Ino) (jd : Ino) (cd : DirCl) (ms : DataSub) (Dd : backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ dataPinCU g ms -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ={E, E \ ↑dataN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      ∃ (blank : Bool) (n : Nat) (a : DataAbs),
        ⌜dataGoneTie jd cd ms n a ∧ dataLeftHA jd cd ms n blank ∧ dataMsTie jd cd ms ∧
          (DataSub.snapMade ms = true → dataMkDur jd cd ms n) ∧
          (c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ ∗
        cd.own jd (1 : Qp).half ∗ dataSubRowA false (1 : Qp).half (1 : Qp).half ms ∗ osCommitLb n ∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
        dataDbFirst (c.toN g.R) g.toG blank ms n Dd ∗
        dataSnapsB (c.toN g.R) g.toG (DataSub.snapMade ms) ∗ dataSnapAuthU c img ms ∗
        (∀ (cd' : DirCl) (ms' : DataSub) (n' : Nat),
          ⌜dataGoneTie jd cd' ms' n' a ∧ dataLeftHA jd cd' ms' n' blank ∧ dataMsTie jd cd' ms' ∧
            (DataSub.snapMade ms' = true → dataMkDur jd cd' ms' n')⌝ -∗
          cd'.own jd (1 : Qp).half -∗ dataSubRowA false (1 : Qp).half (1 : Qp).half ms' -∗ osCommitLb n' -∗
          ghostVar g.γdr (1 : Qp).half ((jd, cd', ms', Dd) : Ino × DirCl × DataSub × backend.Data) -∗
          dataDbFirst (c.toN g.R) g.toG blank ms' n' Dd -∗ dataSnapsB (c.toN g.R) g.toG (DataSub.snapMade ms') -∗
          dataSnapAuthU c img ms' ={E \ ↑dataN, E}=∗ True) :=
  dataFirstAccDU2 c img g γd E hE Jv iv (jd, cd, ms, Dd)

/-- The store's shared invariant. -/
theorem dataStoreInvU_si (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) :
    dataStoreInvU (GF := GF) c img g γd ⊢ osSharedInv g.R := by
  iintro #Hs
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨-, #HH, -, -⟩
  iunfold dataHU at HH
  icases HH with ⟨-, -, #Hsi, -⟩
  iexact Hsi

/-- **The row's directories, read from the body** (`dataMsTie`): the store opened and closed as it was. -/
theorem dataMsTieReadU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Jv iv : Ino)
    (jd : Ino) (cd : DirCl) (ms : DataSub) (Dd : backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ dataPinCU g ms -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      ⌜dataMsTie jd cd ms ∧ (c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ := by
  iintro #Hs #Hpin Hnc Hvw Hdr
  imod dataFirstAccDU3 c img g γd ⊤ CoPset.subseteq_top Jv iv jd cd ms Dd $$ Hs Hpin Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, hR, hcl, hlen⟩ := hp
  imod Hback $$ %cd %ms %n %(And.intro hgone (And.intro hL (And.intro hmt hmk))) Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  imodintro
  iframe Hnc Hvw Hdr
  ipureintro; exact ⟨hmt, hR, hcl, hlen⟩

/-- **The prep** (before `TouchDirAll(member)`; the old `dataPrepM`): the store opened, code's row state agreed with the
body's, the data directory's claims split at `member` on both halves, the row state updated on both halves; `member`
absent in code's claim when the row has no member directory, else the row's directory. -/
theorem dataPrepMU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Jv iv : Ino)
    (jd : Ino) (cd : DirCl) (ms : DataSub) (Dd : backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ dataPinCU g ms -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      cd.own jd (1 : Qp).half ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗ ∃ hm h2 : NamesH,
        ghostVar g.γdr (1 : Qp).half ((jd, DirCl.split go!"member" hm h2, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
        osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ∗
        osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h2 ∗
        ⌜(c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
          (ms = none → hm.cur !! go!"member" = none) ∧
          (∀ jm cm ss, ms = some (jm, cm, ss) → hm.cur !! go!"member" = some (.dir jm)) ∧
          (∀ K b, (DirCl.split go!"member" hm h2).val jd K b = cd.val jd K b)⌝ := by
  iintro #Hs #Hpin Hnc Hvw Hdr Hcd
  ihave #Hsi := dataStoreInvU_si c img g γd $$ Hs
  imod dataFirstAccDU3 c img g γd ⊤ CoPset.subseteq_top Jv iv jd cd ms Dd $$ Hs Hpin Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, hR, hcl, hlen⟩ := hp
  imod dirCl_toNameU g.R jd go!"member" cd osShN_sub_noDataT $$ Hsi Hcdb Hcd with ⟨%hm, %h2, Hcdb, Hm, He, %hS⟩
  imod Fs.osNames_histCoh g.R jd (.only [go!"member"]) _ hm osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
  imod ghostVar_update_halves ((jd, DirCl.split go!"member" hm h2, ms, Dd) : Ino × DirCl × DataSub × backend.Data)
    g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS' := hS n
  have hp' : dataGoneTie jd (DirCl.split go!"member" hm h2) ms n a ∧
      dataLeftHA jd (DirCl.split go!"member" hm h2) ms n blank ∧ dataMsTie jd (DirCl.split go!"member" hm h2) ms ∧
      (DataSub.snapMade ms = true → dataMkDur jd (DirCl.split go!"member" hm h2) ms n) :=
    ⟨dataGoneTie_cd hS' hgone, dataLeftHA_cd hS' hL, dataMsTie_cd hS' hmt, fun h => dataMkDur_cd hS' (hmk h)⟩
  have hval : (DirCl.split go!"member" hm h2).val jd (fun _ => True) go!"member" = hm.cur !! go!"member" := by
    simp only [DirCl.val, ↓reduceIte]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"member" (by simp [NameSet.Mem])
  imod Hback $$ %(DirCl.split go!"member" hm h2) %ms %n %hp' Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  imodintro
  iframe Hnc Hvw
  iexists hm, h2
  iframe Hdr Hm He
  ipureintro
  refine ⟨hR, hcl, hlen, ?_, ?_, fun K b => hS'.1 K b⟩
  · intro hms
    subst hms
    obtain ⟨-, -, h3⟩ := hp'.2.1 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    rcases h3 with ⟨h3, -⟩ | ⟨_, _, _, he, -⟩
    · rw [← hval]; exact h3
    · cases he
  · intro jm cm ss hms
    obtain ⟨h1, -⟩ := hp'.2.2.1 jm cm ss hms
    rw [← hval]; exact h1

/-- **The probe lender's token** (`dataLdP` at `g`): code's half of the row state at the row naming `member`'s claims
`cm0.setTouch h`, the data directory's claims some `cd'` with `P cd'`, and code's half of the view at `first`. -/
def dataLdPU (g : DataGU) (jd : Ino) (Dd : backend.Data) (jm : Ino) (cm0 : DirCl) (ss : Option (Ino × NamesH))
    (P : DirCl → Prop) (Jv iv : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ cd' : DirCl, ghostVar g.γdr (1 : Qp).half
      ((jd, cd', (some (jm, cm0.setTouch h, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv) ∗ ⌜P cd'⌝)

/-- **The `mkdir` lender's token** (`dataLdM` at `g`). -/
def dataLdMU (g : DataGU) (jd : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) (h : NamesH) : IProp GF :=
  iprop((ghostVar g.γdr (1 : Qp).half
      ((jd, DirCl.split go!"member" h h2, (none : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv)) ∨ ⌜∃ J, h.cur !! go!"member" = some (.dir J)⌝)

/-- **The new directory's lender token** (`dataLdJM` at `g`). -/
abbrev dataLdJMU (g : DataGU) (jd : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) (J : Ino) :
    NamesH → IProp GF :=
  dataLdPU g jd Dd J (.whole dataNh0) none
    (fun cd' => ∃ hm, cd' = DirCl.split go!"member" hm h2 ∧ hm.cur !! go!"member" = some (.dir J)) Jv iv

theorem dataDbClaimCU_cm (jm : Ino) (cm cm' : DirCl) (ss : Option (Ino × NamesH)) :
    dataDbClaimCU (GF := GF) (some (jm, cm, ss)) ⊢ dataDbClaimCU (some (jm, cm', ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> exact .rfl

/-- **The store lends its half of a claim of `member` to a probe** (`touchOk`; the old `dataProbeLend`): per step, the
store opened (`dataFirstAccDU3`), the body's half given; at the commit the row state moves to the step's history on
both halves, the crash facts carried (`dataTouch_step`, `dataMkDur_step`). -/
theorem dataProbeLendMU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (jd : Ino)
    (Dd : backend.Data) (jm : Ino) (cm0 : DirCl) (ss : Option (Ino × NamesH)) (P : DirCl → Prop) (Jv iv : Ino)
    (N : NameSet) (hN : cm0.touchN = N) :
    dataStoreInvU (GF := GF) c img g γd ∗ dataPinCU g (some (jm, cm0, ss)) ⊢
      osNamesLend jm N (1 : Qp).half (touchOk jm) (dataLdPU g jd Dd jm cm0 ss P Jv iv) := by
  subst hN
  iintro ⟨#Hs, #Hpin0⟩
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iunfold dataLdPU at HLd
  icases HLd with ⟨%cd0, Hdr, Hvw, %hP⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
      ((jd, cd0, (some (jm, cm0.setTouch h, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
  rotate_left
  · iframe Hdr Hvw
  iintro !> ⟨Hdr, Hvw⟩
  unfold Fs.osAUncPre
  iintro Hnc
  ihave #Hpin := dataPinCU_cm g jm cm0 (cm0.setTouch h) ss $$ Hpin0
  imod dataFirstAccDU3 c img g γd Fs.osAuMask dataN_sub_osAuMaskU Jv iv jd cd0 (some (jm, cm0.setTouch h, ss)) Dd
    $$ Hs Hpin Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, -, -, -⟩ := hp
  icases dataSubRowA_take false _ _ jm (cm0.setTouch h) ss $$ Hsr with ⟨Hcm, Hss⟩
  icases (DirCl.own_setTouch jm _ cm0 h).1 $$ Hcm with ⟨Hn, Hrest⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn]
  · iexact Hn
  iframe Hnc
  isplit
  · -- abort: the body as it was
    iintro Hn
    imod Hmcl with -
    ihave Hcm := (DirCl.own_setTouch jm _ cm0 h).2 $$ [Hn Hrest]
    · iframe Hn Hrest
    ihave Hsr := Hss $$ %(cm0.setTouch h) Hcm
    imod Hback $$ %cd0 %(some (jm, cm0.setTouch h, ss)) %n %(And.intro hgone (And.intro hL (And.intro hmt hmk))) Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth
      with -
    imodintro
    try dsimp only
    iframe Hdr Hvw
  · -- commit: the row at the step's history
    iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod ghostVar_update_halves
      ((jd, cd0, (some (jm, cm0.setTouch (hn o), ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
      g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod Hmcl with -
    have hp' := dataTouch_step (cm0 := cm0) (ss := ss) hok ⟨hgone, hL, hmt⟩
    have hsm := DataSub.snapMade_cm jm (cm0.setTouch h) (cm0.setTouch (hn o)) ss
    ihave Hcm := (DirCl.own_setTouch jm _ cm0 (hn o)).2 $$ [Hn Hrest]
    · iframe Hn Hrest
    ihave Hsr := Hss $$ %(cm0.setTouch (hn o)) Hcm
    ihave Hdbf := dataDbFirst_cm (c.toN g.R) g.toG blank jm (cm0.setTouch h) (cm0.setTouch (hn o)) ss n Dd $$ Hdbf
    ihave Hsnaps := dataSnapsBU_eq c g hsm $$ Hsnaps
    ihave Hauth := dataSnapAuthU_eq c img hsm $$ Hauth
    have hp2 : dataGoneTie jd cd0 (some (jm, cm0.setTouch (hn o), ss)) n a ∧
        dataLeftHA jd cd0 (some (jm, cm0.setTouch (hn o), ss)) n blank ∧
        dataMsTie jd cd0 (some (jm, cm0.setTouch (hn o), ss)) ∧
        (DataSub.snapMade (some (jm, cm0.setTouch (hn o), ss)) = true →
          dataMkDur jd cd0 (some (jm, cm0.setTouch (hn o), ss)) n) :=
      ⟨hp'.1, hp'.2.1, hp'.2.2, fun h' => dataMkDur_step (cm0 := cm0) (ss := ss) hok (hmk (hsm.trans h'))⟩
    imod Hback $$ %cd0 %(some (jm, cm0.setTouch (hn o), ss)) %n %hp2
      Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdPU
    iexists cd0
    iframe Hdr Hvw
    ipureintro; exact hP

/-- **The store lends its half of `(jd, .only [member])` to the `mkdir` of `member`** (`osNamesLendMk`; the old
`dataMkLendM`), and the new directory's half to its probe (`dataProbeLendMU`). At the commit of a `mkdir` of `J` the
body's row moves to `member` naming `J` with its whole new claim (half the body's, half code's through `mkHalf`), code's
half of the row state with it into `dataLdJMU`; the crash facts by `mkNew`'s crash value. -/
theorem dataMkLendMU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (jd : Ino)
    (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) :
    dataStoreInvU (GF := GF) c img g γd ⊢ osNamesLendMk jd (.only [go!"member"]) (1 : Qp).half go!"member"
      (dataLdMU g jd h2 Dd Jv iv) (dataLdJMU g jd h2 Dd Jv iv) := by
  iintro #Hs
  ihave #Hp0 : dataPinCU (GF := GF) g (none : DataSub) $$ []
  · iapply dataPinCU_noSnap g none rfl
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hnone HLd
    iunfold dataLdMU at HLd
    icases HLd with (⟨Hdr, Hvw⟩ | %hdir)
    rotate_left
    · iexfalso; ipureintro
      obtain ⟨J, hJ⟩ := hdir
      rw [hnone] at hJ
      cases hJ
    iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
        ((jd, DirCl.split go!"member" h h2, (none : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      dataView g.toG (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
    rotate_left
    · iframe Hdr Hvw
    iintro !> ⟨Hdr, Hvw⟩
    unfold Fs.osAUncPre
    iintro Hnc
    imod dataFirstAccDU3 c img g γd Fs.osAuMask dataN_sub_osAuMaskU Jv iv jd (DirCl.split go!"member" h h2) none Dd
      $$ Hs Hp0 Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
    obtain ⟨hgone, hL, hmt, hmk, -, -, -⟩ := hp
    icases (DirCl.own_splitT jd _ go!"member" h h2).1 $$ Hcdb with ⟨Hm, He⟩
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
    imodintro
    isplitl [Hm]
    · iexact Hm
    iframe Hnc
    isplit
    · -- abort: the body as it was
      iintro Hm
      imod Hmcl with -
      ihave Hcdb := (DirCl.own_splitT jd _ go!"member" h h2).2 $$ [Hm He]
      · iframe Hm He
      imod Hback $$ %(DirCl.split go!"member" h h2) %none %n %(And.intro hgone (And.intro hL (And.intro hmt hmk))) Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth
        with -
      imodintro
      try dsimp only
      iframe Hdr Hvw
    · iintro %o ⟨Ho, Hn⟩
      rcases o with _ | ⟨x, s, J⟩
      · -- nothing made: the body as it was, the token unchanged
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        imod Hmcl with -
        ihave Hcdb := (DirCl.own_splitT jd _ go!"member" h h2).2 $$ [Ho He]
        · iframe Ho He
        imod Hback $$ %(DirCl.split go!"member" h h2) %none %n %(And.intro hgone (And.intro hL (And.intro hmt hmk))) Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps
          Hauth with -
        imodintro
        isplitl [Hdr Hvw]
        · iunfold dataLdMU
          ileft
          iframe Hdr Hvw
        · iempintro
      · -- `member` made at `J`: the new row, code's halves into `dataLdJMU`
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJc⟩
        obtain ⟨hJcur, hJnext, hJv⟩ := hJc
        icases (Fs.osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).2 $$ HJ with ⟨HJ1, HJ2⟩
        imod ghostVar_update_halves
          ((jd, DirCl.split go!"member" (mkMemberH jd J s x h) h2, (some (J, DirCl.whole hJ, none) : DataSub), Dd) :
            Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
        imod Hmcl with -
        have hp1 : dataGoneTie jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2)
              (some (J, DirCl.whole hJ, none)) n a ∧
            dataLeftHA jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) n blank ∧
            dataMsTie jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) ∧
            (DataSub.snapMade (some (J, DirCl.whole hJ, none)) = true →
              dataMkDur jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) n) :=
          ⟨dataGoneTie_mkdirM jd J _ _ hJ n a hgone, dataLeftHA_mkdirM jd J h h2 hJ n x s blank hL hJv,
            dataMsTie_mkdirM jd J h h2 hJ x s, by intro h; cases h⟩
        have hmcur : (mkMemberH jd J s x h).cur !! go!"member" = some (.dir J) := by
          dsimp only [mkMemberH, NamesH.log]
          rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
          simp
        ihave Hcdb := (DirCl.own_splitT jd _ go!"member" (mkMemberH jd J s x h) h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hsr := dataSubRowA_mk false (1 : Qp).half (1 : Qp).half J (DirCl.whole hJ) $$ [HJ1]
        · iapply (DirCl.own_whole J _ hJ).2
          iexact HJ1
        ihave Hdbf := dataDbFirst_mk (c.toN g.R) g.toG blank J (DirCl.whole hJ) n Dd $$ Hdbf
        ihave Hsnaps := dataSnapsBU_eq c g (m1 := DataSub.snapMade (none : DataSub))
          (m2 := DataSub.snapMade (some (J, DirCl.whole hJ, none))) rfl $$ Hsnaps
        ihave Hauth := dataSnapAuthU_eq c img (ms := (none : DataSub)) (ms' := some (J, DirCl.whole hJ, none)) rfl
          $$ Hauth
        imod Hback $$ %(DirCl.split go!"member" (mkMemberH jd J s x h) h2) %(some (J, DirCl.whole hJ, none)) %n %hp1
          Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
        imodintro
        isplitl []
        · iunfold dataLdMU
          iright
          ipureintro
          exact ⟨J, by simp [NamesH.log]⟩
        · iexists hJ
          iframe HJ2
          isplitl [Hdr Hvw]
          · unfold dataLdJMU dataLdPU
            iexists (DirCl.split go!"member" (mkMemberH jd J s x h) h2)
            simp only [DirCl.setTouch]
            iframe Hdr Hvw
            ipureintro
            exact ⟨mkMemberH jd J s x h, rfl, hmcur⟩
          · ipureintro
            exact ⟨hJcur, hJnext⟩
  · iintro !> %J
    ihave H := dataProbeLendMU c img g γd jd Dd J (DirCl.whole dataNh0) none
      (fun cd' => ∃ hm, cd' = DirCl.split go!"member" hm h2 ∧ hm.cur !! go!"member" = some (.dir J)) Jv iv
      (.except []) rfl $$ [Hs]
    · iframe Hs; iapply dataPinCU_noSnap g _ rfl
    iexact H

/-- **Code's claim on `member` is the body's** (the old `dataAgreeM`). -/
theorem dataAgreeMU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Jv iv jd : Ino)
    (cd : DirCl) (ms : DataSub) (Dd : backend.Data) (hm : NamesH) :
    ⊢ dataStoreInvU c img g γd -∗ dataPinCU g ms -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (DataPh.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (DataPh.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ∗
      ⌜dataMsTie jd cd ms ∧ ∀ h1 h2, cd = DirCl.split go!"member" h1 h2 → h1 = hm⌝ := by
  iintro #Hs #Hpin Hnc Hvw Hdr Hm
  imod dataFirstAccDU3 c img g γd ⊤ CoPset.subseteq_top Jv iv jd cd ms Dd $$ Hs Hpin Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, -, -, -⟩ := hp
  ihave Hag := dirCl_agreeM jd cd hm $$ [Hcdb Hm]
  · iframe Hcdb Hm
  icases Hag with ⟨Hcdb, Hm, %hag⟩
  imod Hback $$ %cd %ms %n %(And.intro hgone (And.intro hL (And.intro hmt hmk))) Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  imodintro
  iframe Hnc Hvw Hdr Hm
  ipureintro; exact ⟨hmt, hag⟩

/-- The spine's first component: the discarded claim on `member` and the directory it names. -/
theorem spineMemberU (jd js : Ino) :
    osSpineDur (GF := GF) jd [go!"member", go!"snap"] js ⊢
      ∃ (h1 : NamesH) (J1 : Ino), osNames jd (.only [go!"member"]) DFrac.discard h1 ∗
        ⌜h1.cur !! go!"member" = some (.dir J1)⌝ := by
  rw [osSpineDur_cons]
  iintro ⟨%h1, %J1, #Hn, %hc, -⟩
  iexists h1, J1
  iframe Hn
  ipureintro; exact hc

/-- A root's path at `DFrac.discard`, beside any path to it (as `spinePathsU`). -/
theorem rootPathDiscardU (R : Roots) (dd : GoString) (dq : DFrac) (jd : Ino) (hr : (dd, jd) ∈ R) :
    osPathS (GF := GF) R dd dq jd ⊢ osPathS R dd dq jd ∗ osPathS R dd DFrac.discard jd := by
  iintro Hp
  iunfold osPathS at Hp
  icases Hp with ⟨%r, %j0, %cs, %hp, Hsp⟩
  have hR := hp.1
  isplitl [Hsp]
  · iunfold osPathS; iexists r, j0, cs; iframe Hsp; ipureintro; exact hp
  unfold osPathS
  iexists dd, jd, []
  rw [osSpine_nil]
  ipureintro
  exact ⟨⟨hR, hr, by simp, by simp [joinPath]⟩, rfl⟩

/-- **At a made row, the spine's claim on `member` is the row's** (the body's half of the data directory's claim on
`member` agrees with the spine's discarded one), with the root and the path's shape. The store opened and closed as it
was. -/
theorem dataMadeMemberU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Jv iv : Ino)
    (jd : Ino) (h1 hd : NamesH) (ms : DataSub) (Dd : backend.Data) (h1s : NamesH) :
    ⊢ dataStoreInvU c img g γd -∗ dataPinCU g ms -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, DirCl.split go!"member" h1 hd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      osNames jd (.only [go!"member"]) DFrac.discard h1s ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half ((jd, DirCl.split go!"member" h1 hd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      ⌜h1 = h1s ∧ (c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ := by
  iintro #Hs #Hpin Hnc Hvw Hdr #Hn
  imod dataFirstAccDU3 c img g γd ⊤ CoPset.subseteq_top Jv iv jd (DirCl.split go!"member" h1 hd) ms Dd
    $$ Hs Hpin Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, hR, hcl, hlen⟩ := hp
  icases (DirCl.own_splitT jd _ go!"member" h1 hd).1 $$ Hcdb with ⟨Hm, He⟩
  icases Fs.osNames_agree jd (.only [go!"member"]) _ _ h1 h1s $$ Hm Hn with %heq
  ihave Hcdb := (DirCl.own_splitT jd _ go!"member" h1 hd).2 $$ [Hm He]
  · iframe Hm He
  imod Hback $$ %(DirCl.split go!"member" h1 hd) %ms %n %(And.intro hgone (And.intro hL (And.intro hmt hmk)))
    Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  imodintro
  iframe Hnc Hvw Hdr
  ipureintro; exact ⟨heq, hR, hcl, hlen⟩

/-- **Code's side at the new member directory `J`** (after the `mkdir` of `member`, on success or on an error that
left a directory of files): the probe token `dataLdJMU` agreed with code's claim on `member` (`dataAgreeMU`), code's
half of `J`'s whole claim, and its leftover probe file read at the claim's current entries. -/
theorem dataCodeAtJU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Jv iv jd : Ino)
    (h2 : NamesH) (Dd : backend.Data) (J : Ino) (hJ h' : NamesH) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataLdJMU g jd h2 Dd Jv iv J hJ -∗ osNames J (.except []) (DFrac.own (1 : Qp).half) hJ -∗
      WalFs.tmpEnt (hJ.cur !! go!".touch") -∗
      osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h' -∗
      osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h2 -∗
      osPathS g.R c.dd (DFrac.own 1) jd -∗ osCallPerm (callKey g.R c.dd) 1 -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ (∃ nc : Nat, osCommitLb nc) -∗
      WalFs.tmpEnt (h2.valAfter jd (fun _ => True) go!".touch") ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      dataCodeFxU c img g ((jd, DirCl.split go!"member" h' h2, (some (J, DirCl.whole hJ, none) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) := by
  iintro #Hs Hnc HLdJ HJ HtJ Hm He Hp Hcp Hk Hnc0 HtD
  ihave #Hp0 : dataPinCU (GF := GF) g (some (J, DirCl.whole hJ, none) : DataSub) $$ []
  · iapply dataPinCU_noSnap g _ rfl
  ihave #Hsi := dataStoreInvU_si c img g γd $$ Hs
  unfold dataLdJMU dataLdPU
  icases HLdJ with ⟨%cd', Hdr, Hvw, %hP⟩
  obtain ⟨hm', hcd', -⟩ := hP
  subst hcd'
  simp only [DirCl.setTouch]
  imod dataAgreeMU c img g γd Jv iv jd (DirCl.split go!"member" hm' h2) (some (J, DirCl.whole hJ, none)) Dd h'
    $$ Hs Hp0 Hnc Hvw Hdr Hm with ⟨Hnc, Hvw, Hdr, Hm, %hag⟩
  obtain ⟨hmt, hag⟩ := hag
  have hmh : hm' = h' := hag hm' h2 rfl
  subst hmh
  imod Fs.osNames_histCoh g.R J (.except []) _ hJ CoPset.subseteq_top $$ Hsi HJ with ⟨HJ, %hcoh⟩
  have hvJ : hJ.valAfter J (fun _ => True) go!".touch" = hJ.cur !! go!".touch" :=
    hcoh.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (by simp [NameSet.Mem])
  imodintro
  iframe Hnc
  iunfold dataCodeFxU
  iexists jd, Jv, iv
  ihave Hcp := (dataCallCU_noSnap g c (some (J, DirCl.whole hJ, none) : DataSub) rfl).2 $$ Hcp
  iframe Hvw Hp Hcp Hk Hdr
  isplitr
  · ipureintro; exact ⟨rfl, hmt⟩
  isplitl [Hnc0]
  · icases Hnc0 with ⟨%nc, Hlb⟩
    iexists nc
    iframe Hlb
    ipureintro; exact dataJsTouchOrRmBelow_noSnap _ _ _ _ _ _
  isplitl [Hm He HJ]
  · iapply (dataRowCU_noSnap ((jd, DirCl.split go!"member" hm' h2, (some (J, DirCl.whole hJ, none) : DataSub), Dd) :
      Ino × DirCl × DataSub × backend.Data) rfl).2
    iunfold dataRowC
    dsimp only
    isplitl [Hm He]
    · iapply (DirCl.own_splitT jd _ go!"member" hm' h2).2
      iframe Hm He
    · iapply (DirCl.own_whole J _ hJ).2
      iexact HJ
  isplitl []
  · iempintro
  dsimp only [dataMTouchU]
  rw [splitM_val_touch]
  simp only [DirCl.val]
  rw [hvJ]
  iframe HtD HtJ
  iapply dataSnapInvCU_noSnap c img g _ rfl

end iris

/-! ## The call -/

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`TouchDirAll(cfg.Logger, cfg.MemberDir())` on code's side at a first start's row `x`** (`dataCodeFxU`; D4, the
dataDirs arm; the old `dataTouchM_holds` without the overlay, with the error arms): see the file header. On both arms
code's side comes back at the row the call leaves. -/
theorem dataU.touchMember_first (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (g : DataGU) (γd : GName) (x : Ino × DirCl × DataSub × backend.Data) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗ dataCodeFxU c img g x }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #(path.joinModel [cfg.DataDir', go!"member"])))
    {{ (err : GoInterface), RET #err; (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∗
        ∃ x' : Ino × DirCl × DataSub × backend.Data, dataCodeFxU c img g x' ∗
          ⌜err = GoInterface.nil → ∃ jm cm ss, x'.2.2.1 = some (jm, cm, ss)⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, #Hs, Hc⟩ HΦ
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfs⟩
  iunfold dataHU at HH
  icases HH with ⟨#Hos, #Hab, #Hsi, -⟩
  obtain ⟨jx, cd, ms, Dd⟩ := x
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hx, Hnc0, Hdr, Hrc, Hdbc, HtD, HtM, #Hsic⟩
  obtain ⟨hjd, hmt0⟩ := hx
  dsimp only at hjd hmt0
  subst jx
  ihave #Hpin := dataSnapInvCU_pinCU c img g ms $$ Hsic
  cases hsm : DataSub.snapMade ms
  · -- a row without `member/snap`: code's whole call permission and `dataRowC`
    ihave Hcp := (dataCallCU_noSnap g c ms hsm).1 $$ Hcp
    ihave Hrc := (dataRowCU_noSnap ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) hsm).1 $$ Hrc
    iunfold dataRowC at Hrc
    icases Hrc with ⟨Hcd, Hms⟩
    dsimp only
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod dataPrepMU c img g γd Jv iv jd cd ms Dd $$ Hs Hpin Hnc Hvw Hdr Hcd with ⟨Hnc, Hvw, %hm, %h2, Hdr, Hm, He, %hpre⟩
    obtain ⟨hR, hcl, hlen, hnone, hdir, hval⟩ := hpre
    imodintro
    isplitl [Hnc]
    · iexact Hnc
    icases osPathS_cleanAbsT g.R c.dd _ jd $$ Hp with ⟨Hp, %hclA⟩
    rw [← hdd, WalFs.join_child hclA nameOk_memberT]
    have hlen' : (child c.dd go!"member").length < 2 ^ 60 := by
      have h6 : (go!"member" : GoString).length = 6 := by decide
      simp only [child, List.length_append, List.length_cons, h6]
      omega
    -- the data directory's leftover probe, at the split claims
    have htd : cd.val jd (fun _ => True) go!".touch" = h2.valAfter jd (fun _ => True) go!".touch" := by
      rw [← hval, splitM_val_touch]
    rw [htd]
    rcases ms with _ | ⟨jm, cm, ss⟩
    · -- no member directory: `TouchDirAll`'s `.absent` arm under the store's `mkdir` lend
      dsimp only
      have hnone' := hnone rfl
      ihave #HL := dataMkLendMU c img g γd jd h2 Dd Jv iv $$ Hs
      imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
      have hT1 := hT cfg.Logger' g.R (child c.dd go!"member") (.absent jd c.dd go!"member" 0) (DFrac.own 1) 1
        (.only [go!"member"]) (1 : Qp).half (1 : Qp).half hm (dataLdMU g jd h2 Dd Jv iv) (dataLdJMU g jd h2 Dd Jv iv)
        hlen' (Qp.half_add_half 1) ⟨rfl, nameOk_memberT, rfl, hnone', 1, rfl⟩
      simp only [TouchAt.ino, TouchAt.base] at hT1
      iapply wp_ncfupd_post _ _ rfl
      wp_apply hT1 $$ [Hp Hcp Hm Hdr Hvw] as %terr ⟨-, Hp, Hcp, %h', Hm, HLd, Hr⟩
      · iframe Hp Hcp Hm
        iframe #
        iunfold dataLdMU
        ileft
        iframe Hdr Hvw
      iintro Hnc
      icases Hnc0 with ⟨%nc, #Hlb, -⟩
      icases Hr with (⟨%Hne, Hfe, %-, Htq⟩ | ⟨%Heq, %hJ, %J, %n, %hJp, HJ, HLdJ, -⟩)
      · -- an error: `member` nothing, or a directory of files
        rcases hmem : h'.cur !! go!"member" with _ | nd
        · iunfold dataLdMU at HLd
          icases HLd with (⟨Hdr, Hvw⟩ | %hdir)
          rotate_left
          · iexfalso; ipureintro
            obtain ⟨J, hJ⟩ := hdir
            rw [hmem] at hJ; cases hJ
          imodintro
          iframe Hnc
          iapply HΦ
          isplitl [Hfe]
          · iright; iframe Hfe; ipureintro; exact Hne
          iexists ((jd, DirCl.split go!"member" h' h2, (none : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
          isplitl
          rotate_left
          · ipureintro; intro h; exact absurd h Hne
          iunfold dataCodeFxU
          iexists jd, Jv, iv
          ihave Hcp := (dataCallCU_noSnap g c (none : DataSub) rfl).2 $$ Hcp
          iframe Hvw Hp Hcp Hk Hdr
          isplitr
          · ipureintro
            refine ⟨rfl, fun jm cm ss he => ?_⟩
            cases he
          isplitr
          · iexists nc
            iframe Hlb
            ipureintro; exact dataJsTouchOrRmBelow_none _ _ _ _
          isplitl [Hm He]
          · iapply (dataRowCU_noSnap ((jd, DirCl.split go!"member" h' h2, (none : DataSub), Dd) :
              Ino × DirCl × DataSub × backend.Data) rfl).2
            iunfold dataRowC
            dsimp only
            isplitl [Hm He]
            · iapply (DirCl.own_splitT jd _ go!"member" h' h2).2
              iframe Hm He
            · ipureintro; trivial
          isplitl []
          · iunfold dataDbClaimCU; iempintro
          dsimp only [dataMTouchU]
          rw [splitM_val_touch]
          iframe HtD
          isplitl []
          · iempintro
          iapply dataSnapInvCU_noSnap c img g (none : DataSub) rfl
        · rcases nd with i | J
          · simp only [tmpSubQ]; iexfalso; iexact Htq
          simp only [tmpSubQ]
          icases Htq with ⟨%hJ, %-, HJ, HLdJ, HtJ⟩
          imod dataCodeAtJU c img g γd Jv iv jd h2 Dd J hJ h' $$ Hs Hnc HLdJ HJ HtJ Hm He Hp Hcp Hk [] HtD
            with ⟨Hnc, Hc⟩
          · iexists nc; iexact Hlb
          imodintro
          iframe Hnc
          iapply HΦ
          isplitl [Hfe]
          · iright; iframe Hfe; ipureintro; exact Hne
          iexists _
          isplitl [Hc]
          · iexact Hc
          ipureintro; intro h; exact absurd h Hne
      · -- success: `member` made at `J`
        have hJt : hJ.cur !! go!".touch" = none := by rw [hJp.2.2.2.2.1]; rfl
        ihave HtJ : WalFs.tmpEnt (hJ.cur !! go!".touch") $$ []
        · rw [hJt]; iempintro
        imod dataCodeAtJU c img g γd Jv iv jd h2 Dd J hJ h' $$ Hs Hnc HLdJ HJ HtJ Hm He Hp Hcp Hk [] HtD
          with ⟨Hnc, Hc⟩
        · iexists nc; iexact Hlb
        imodintro
        iframe Hnc
        iapply HΦ
        isplitr
        · ileft; ipureintro; exact Heq
        iexists _
        isplitl [Hc]
        · iexact Hc
        ipureintro; intro _; exact ⟨J, _, _, rfl⟩
    · -- a member directory a crash left: `TouchDirAll`'s `.dir` arm under the store's probe lend
      dsimp only
      have hmj := hdir jm cm ss rfl
      icases (DirCl.own_touch jm _ cm).1 $$ Hms with ⟨Hmt, Hrest⟩
      imod Fs.osNames_histCoh g.R jm cm.touchN _ cm.touchH CoPset.subseteq_top $$ Hsi Hmt with ⟨Hmt, %hcoh⟩
      have hmt : cm.val jm (fun _ => True) go!".touch" = cm.touchH.cur !! go!".touch" := by
        rw [DirCl.val_touch]
        exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cm)
      simp only [dataMTouchU]
      rw [hmt]
      -- a spine to `member` out of a quarter of code's path and claim
      icases (osPathS_halves g.R c.dd jd).1 $$ Hp with ⟨Hp1, Hp2⟩
      icases (osPathS_quarters g.R c.dd jd).1 $$ Hp1 with ⟨Hpa, Hpb⟩
      icases (osNames_quarters jd (.only [go!"member"]) hm).1 $$ Hm with ⟨Hma, Hmb⟩
      icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd 1 $$ Hpb Hcp with ⟨Hpb, Hcp⟩
      ihave HpJ := Fs.osPathS_child g.R c.dd go!"member" (DFrac.own (1 : Qp).half.half) jd jm hm nameOk_memberT hmj
        $$ Hpa Hma
      ihave #HL := dataProbeLendMU c img g γd jd Dd jm cm ss (fun cd' => cd' = DirCl.split go!"member" hm h2) Jv iv
        cm.touchN rfl $$ [Hs Hpin]
      · iframe Hs Hpin
      imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
      have hT1 := hT cfg.Logger' g.R (child c.dd go!"member") (.dir jm 0) (DFrac.own (1 : Qp).half.half) 1 cm.touchN
        (1 : Qp).half (1 : Qp).half cm.touchH
        (dataLdPU g jd Dd jm cm ss (fun cd' => cd' = DirCl.split go!"member" hm h2) Jv iv)
        (fun _ _ => iprop(True)) hlen' (Qp.half_add_half 1) (DirCl.touchN_mem cm)
      simp only [TouchAt.ino, TouchAt.base] at hT1
      iapply wp_ncfupd_post _ _ rfl
      wp_apply hT1 $$ [HpJ Hcp Hmt Hdr Hvw HtM] as %terr ⟨#Hfe, HpJ, Hcp, %h', Hmt, HLd, Htd', %hpo, -⟩
      · iframe HpJ Hcp Hmt HtM
        iframe #
        iunfold dataLdPU
        iexists (DirCl.split go!"member" hm h2)
        rw [DirCl.setTouch_touchH]
        iframe Hdr Hvw
        ipureintro; rfl
      iintro Hnc
      -- the spine to `member` taken apart: code's path and claim whole again
      icases Fs.osCallPerm_unchild g.R c.dd go!"member" _ jd 1 $$ Hpb Hcp with ⟨Hpb, Hcp⟩
      ihave Hu := Fs.osPathS_unchild g.R c.dd go!"member" jd jm ((1 : Qp).half.half) ((1 : Qp).half.half)
        nameOk_memberT $$ [HpJ Hpb]
      · iframe HpJ Hpb
      icases Hu with ⟨%h'', Hpab, Hma, %-⟩
      icases Fs.osNames_agree jd (.only [go!"member"]) _ _ h'' hm $$ Hma Hmb with %he
      rw [he]
      ihave Hm := (osNames_quarters jd (.only [go!"member"]) hm).2 $$ [Hma Hmb]
      · iframe Hma Hmb
      ihave Hpab := (osPathS_qq g.R c.dd jd).1 $$ Hpab
      ihave Hp := (osPathS_halves g.R c.dd jd).2 $$ [Hpab Hp2]
      · iframe Hpab Hp2
      iunfold dataLdPU at HLd
      icases HLd with ⟨%cd', Hdr, Hvw, %hP⟩
      subst hP
      imod Fs.osNames_histCoh g.R jm cm.touchN _ h' CoPset.subseteq_top $$ Hsi Hmt with ⟨Hmt, %hcoh'⟩
      have hv' : (cm.setTouch h').val jm (fun _ => True) go!".touch" = h'.cur !! go!".touch" := by
        rw [DirCl.setTouch_val_touch]
        exact hcoh'.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cm)
      ihave Hcm := (DirCl.own_setTouch jm _ cm h').2 $$ [Hmt Hrest]
      · iframe Hmt Hrest
      imod dataMsTieReadU c img g γd Jv iv jd (DirCl.split go!"member" hm h2) (some (jm, cm.setTouch h', ss)) Dd
        $$ Hs [] Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %hmt'⟩
      · iapply dataPinCU_cm g jm cm (cm.setTouch h') ss $$ Hpin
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
      iexists ((jd, DirCl.split go!"member" hm h2, (some (jm, cm.setTouch h', ss) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data)
      isplitl
      rotate_left
      · ipureintro; intro _; exact ⟨jm, _, _, rfl⟩
      iunfold dataCodeFxU
      iexists jd, Jv, iv
      have hsm' := (DataSub.snapMade_cm jm cm (cm.setTouch h') ss).symm.trans hsm
      ihave Hcp := (dataCallCU_noSnap g c (some (jm, cm.setTouch h', ss)) hsm').2 $$ Hcp
      iframe Hvw Hp Hcp Hk Hdr
      isplitr
      · ipureintro; exact ⟨rfl, hmt'.1⟩
      isplitl [Hnc0]
      · icases Hnc0 with ⟨%nc, Hlb, %hjs⟩
        iexists nc
        iframe Hlb
        ipureintro; exact dataJsTouchOrRmBelow_cm hjs
      isplitl [Hm He Hcm]
      · iapply (dataRowCU_noSnap ((jd, DirCl.split go!"member" hm h2, (some (jm, cm.setTouch h', ss) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) hsm').2
        iunfold dataRowC
        dsimp only
        isplitl [Hm He]
        · iapply (DirCl.own_splitT jd _ go!"member" hm h2).2
          iframe Hm He
        · iexact Hcm
      isplitl [Hdbc]
      · iapply dataDbClaimCU_cm jm cm (cm.setTouch h') ss
        iexact Hdbc
      dsimp only [dataMTouchU]
      rw [splitM_val_touch, hv']
      iframe HtD Htd'
      iapply dataSnapInvCU_eq c img g (ms := some (jm, cm, ss)) (ms' := some (jm, cm.setTouch h', ss))
        (by rcases ss with _ | _ <;> rfl) $$ Hsic
  · -- a made row (`member/snap` made, a `bootstrapSnapshot` of this start returned): `.dir jm` at the spine's
    -- discarded path to `member`, the probe on code's half of `jm`'s claim off `snap`
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · simp [DataSub.snapMade] at hsm
    · simp [DataSub.snapMade] at hsm
    icases (dataRowCU_made jd cd jm cm js hs Dd).1 $$ Hrc with ⟨%h1, %hd, %h2, %hm, %he, Hd, Hm, #Hsp⟩
    obtain ⟨rfl, hcm⟩ := he
    icases dataCallCU_take g c _ $$ Hcp with ⟨%qc, Hcp, Hcpb⟩
    icases spineMemberU jd js $$ Hsp with ⟨%h1s, %J1, #Hn1, %hc1⟩
    dsimp only
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod dataMadeMemberU c img g γd Jv iv jd h1 hd _ Dd h1s $$ Hs Hpin Hnc Hvw Hdr Hn1 with ⟨Hnc, Hvw, Hdr, %hag⟩
    obtain ⟨rfl, hR, hcl, hlen⟩ := hag
    imod Fs.osNames_histCoh g.R jd (.only [go!"member"]) _ h1 CoPset.subseteq_top $$ Hsi Hn1 with ⟨-, %hcoh1⟩
    have hjm : J1 = jm := by
      have h0 := (hmt0 jm cm (some (js, hs)) rfl).1
      simp only [DirCl.val, ↓reduceIte] at h0
      rw [hcoh1.2 (fun _ => True) (fun _ _ => trivial) go!"member" (by simp [NameSet.Mem]), hc1] at h0
      cases h0; rfl
    subst J1
    imodintro
    isplitl [Hnc]
    · iexact Hnc
    icases osPathS_cleanAbsT g.R c.dd _ jd $$ Hp with ⟨Hp, %hclA⟩
    rw [← hdd, WalFs.join_child hclA nameOk_memberT]
    have hlen' : (child c.dd go!"member").length < 2 ^ 60 := by
      have h6 : (go!"member" : GoString).length = 6 := by decide
      simp only [child, List.length_append, List.length_cons, h6]
      omega
    -- the path to `member` from the root's, at the spine's discarded claim; the call permission down to it
    ihave HpM := rootPathDiscardU g.R c.dd (DFrac.own 1) jd hR $$ Hp
    icases HpM with ⟨Hp, HpD⟩
    ihave HpM := Fs.osPathS_child g.R c.dd go!"member" DFrac.discard jd jm h1 nameOk_memberT hc1 $$ HpD Hn1
    icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd qc $$ Hp Hcp with ⟨Hp, Hcp⟩
    -- code's half of `jm`'s claim off `snap` is the probe's (`.touch ∈ except [snap]`)
    have eN : cm.touchN = .except [go!"snap"] := by rw [hcm]; exact (dirCl_snap_touch h2 hm hm).1
    have eH : cm.touchH = hm := by rw [hcm]; exact (dirCl_snap_touch h2 hm hm).2.1
    ihave Hmt : osNames jm cm.touchN (DFrac.own (1 : Qp).half) cm.touchH $$ [Hm]
    · rw [eN, eH]; iexact Hm
    imod Fs.osNames_histCoh g.R jm cm.touchN _ cm.touchH CoPset.subseteq_top $$ Hsi Hmt with ⟨Hmt, %hcoh⟩
    have hmtv : cm.val jm (fun _ => True) go!".touch" = cm.touchH.cur !! go!".touch" := by
      rw [DirCl.val_touch]
      exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cm)
    simp only [dataMTouchU]
    rw [hmtv]
    ihave #HL := dataProbeLendMU c img g γd jd Dd jm cm (some (js, hs))
      (fun cd' => cd' = DirCl.split go!"member" h1 hd) Jv iv cm.touchN rfl $$ [Hs Hpin]
    · iframe Hs Hpin
    imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
    have hT1 := hT cfg.Logger' g.R (child c.dd go!"member") (.dir jm 0) DFrac.discard qc cm.touchN
      (1 : Qp).half (1 : Qp).half cm.touchH
      (dataLdPU g jd Dd jm cm (some (js, hs)) (fun cd' => cd' = DirCl.split go!"member" h1 hd) Jv iv)
      (fun _ _ => iprop(True)) hlen' (Qp.half_add_half 1) (DirCl.touchN_mem cm)
    simp only [TouchAt.ino, TouchAt.base] at hT1
    iapply wp_ncfupd_post _ _ rfl
    wp_apply hT1 $$ [HpM Hcp Hmt Hdr Hvw HtM] as %terr ⟨#Hfe, -, Hcp, %h', Hmt, HLd, Htd', %hpo, -⟩
    · iframe HpM Hcp Hmt HtM
      iframe #
      iunfold dataLdPU
      iexists (DirCl.split go!"member" h1 hd)
      rw [DirCl.setTouch_touchH]
      iframe Hdr Hvw
      ipureintro; rfl
    iintro Hnc
    icases Fs.osCallPerm_unchild g.R c.dd go!"member" _ jd qc $$ Hp Hcp with ⟨Hp, Hcp⟩
    ihave Hcp := Hcpb $$ Hcp
    iunfold dataLdPU at HLd
    icases HLd with ⟨%cd', Hdr, Hvw, %hP⟩
    subst hP
    imod Fs.osNames_histCoh g.R jm cm.touchN _ h' CoPset.subseteq_top $$ Hsi Hmt with ⟨Hmt, %hcoh'⟩
    have hv' : (cm.setTouch h').val jm (fun _ => True) go!".touch" = h'.cur !! go!".touch" := by
      rw [DirCl.setTouch_val_touch]
      exact hcoh'.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cm)
    have hcm' : cm.setTouch h' = DirCl.split go!"snap" h2 h' := by rw [hcm]; exact (dirCl_snap_touch h2 hm h').2.2
    ihave Hm : osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h' $$ [Hmt]
    · rw [← eN]; iexact Hmt
    imod dataMsTieReadU c img g γd Jv iv jd (DirCl.split go!"member" h1 hd) (some (jm, cm.setTouch h', some (js, hs))) Dd
      $$ Hs [] Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %hmt'⟩
    · iapply dataPinCU_cm g jm cm (cm.setTouch h') (some (js, hs)) $$ Hpin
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
    iexists ((jd, DirCl.split go!"member" h1 hd, (some (jm, cm.setTouch h', some (js, hs)) : DataSub), Dd) :
      Ino × DirCl × DataSub × backend.Data)
    isplitl
    rotate_left
    · ipureintro; intro _; exact ⟨jm, _, _, rfl⟩
    ihave Hcp := dataCallCU_eq g c (ms := some (jm, cm, some (js, hs))) (ms' := some (jm, cm.setTouch h', some (js, hs)))
      rfl $$ Hcp
    iunfold dataCodeFxU
    iexists jd, Jv, iv
    iframe Hvw Hp Hcp Hk Hdr
    isplitr
    · ipureintro; exact ⟨rfl, hmt'.1⟩
    isplitl [Hnc0]
    · icases Hnc0 with ⟨%nc, Hlb, %hjs⟩
      iexists nc
      iframe Hlb
      ipureintro; exact dataJsTouchOrRmBelow_cm hjs
    isplitl [Hd Hm]
    · iapply (dataRowCU_made jd (DirCl.split go!"member" h1 hd) jm (cm.setTouch h') js hs Dd).2
      iexists h1, hd, h2, h'
      iframe Hd Hm Hsp
      ipureintro; exact ⟨rfl, hcm'⟩
    isplitl [Hdbc]
    · iapply dataDbClaimCU_cm jm cm (cm.setTouch h') (some (js, hs))
      iexact Hdbc
    dsimp only [dataMTouchU]
    rw [hv']
    iframe HtD Htd'
    iapply dataSnapInvCU_eq c img g (ms := some (jm, cm, some (js, hs))) (ms' := some (jm, cm.setTouch h', some (js, hs)))
      rfl $$ Hsic

end wp

end Skel
end etcd_dist
end EtcdGrove
end Perennial
