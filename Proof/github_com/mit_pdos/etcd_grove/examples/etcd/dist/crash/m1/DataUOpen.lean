/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: the boot-stage data store (`DataU.lean`) opened at `first` with a closing at new rows, and
the snapshot directory's borrow for `removeBackendDurably` (D2).** The first start's row `(jd, cd, ms, Dd)` is held
half by the body (`dataDirs`) and half by code (`dataCodeFxU`); a step that changes the claims or the sub-row (a split
of a directory's claims at a name, `TouchDirAll(member)`'s `mkdir`, `bootstrapSnapshot`'s) opens the store with code's
half of the row state (`dataFirstAccDU2`) and closes it at the new row with the crash facts carried.

`dataSnapBorrowU`: code's side at a row naming `member/snap` (`DataSub.snapMade`) lends the snapshot directory's path
(`bootstrap.go:242`'s `cfg.SnapDir()`, `config.snapDirOf`), a share of its call permission, code's half of the claim on
`member/snap/db` and code's halves of the row state and of `γk`, what `removeBackendDurably` (`bootstrap.go:302-320`)
runs on; the give-back rebuilds code's side at the row whose `db` claim and data are the call's.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUTouch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve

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

/-! ## The pure carries of `member`'s claims changed to the same (`DirCl.Same` at `jm`) -/

section pure
variable [GooseExts]

theorem hK_cmSU {jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {K : Nat → Prop}
    (hS : DirCl.Same jm n cm cm')
    (hK : ∀ c ∈ dataHs cd (some (jm, cm', ss)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) :
    ∀ c ∈ dataHs cd (some (jm, cm, ss)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
  intro c hc y e E hy hyn
  rcases dataHs_mem_cmT cd cm cm' jm ss c hc with h | h
  · exact hS.2 K (fun c' hc' => hK c' (dataHs_cm_memT cd cm' jm ss c' hc')) c h y e E hy hyn
  · exact hK c h y e E hy hyn

theorem dataLeftHA_cmSU {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {blank : Bool}
    (hS : DirCl.Same jm n cm cm') (H : dataLeftHA jd cd (some (jm, cm, ss)) n blank) :
    dataLeftHA jd cd (some (jm, cm', ss)) n blank := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := H K (hK_cmSU hS hK)
  have hv : cm'.val jm K = cm.val jm K := funext (hS.1 K)
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm0, cm0, ss0, he, hm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine .inr ⟨jm, cm', ss, rfl, hm, ?_, ?_, ?_⟩
  · rw [hv]; exact h4
  · rw [hv]; exact h5
  · rw [hv]; exact h6

theorem dataGoneTie_cmSU {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {d : DataAbs}
    (hS : DirCl.Same jm n cm cm') (H : dataGoneTie jd cd (some (jm, cm, ss)) n d) :
    dataGoneTie jd cd (some (jm, cm', ss)) n d := by
  intro K hK hg
  refine H K (hK_cmSU hS hK) ?_
  rcases ss with _ | ⟨js, hs⟩
  · exact True.intro
  · simp only [dataDbGoneK] at hg ⊢
    rw [← hS.1 K go!"snap"]
    exact hg

theorem dataMsTie_cmSU {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hS : DirCl.Same jm n cm cm') (H : dataMsTie jd cd (some (jm, cm, ss))) :
    dataMsTie jd cd (some (jm, cm', ss)) := by
  intro jm0 cm0 ss0 he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := H jm cm ss rfl
  exact ⟨h1, fun js hs h => (hS.1 _ _).trans (h2 js hs h)⟩

theorem dataMkDur_cmSU {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hS : DirCl.Same jm n cm cm') (H : dataMkDur jd cd (some (jm, cm, ss)) n) :
    dataMkDur jd cd (some (jm, cm', ss)) n := by
  intro K hK jm0 cm0 js hs he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := H K (hK_cmSU hS hK) jm cm js hs rfl
  exact ⟨h1, by rw [hS.1 K go!"snap"]; exact h2⟩

/-- `dataJsTouchOrRmBelow` reads only the snapshot directory's claim. -/
theorem dataJsTouchOrRmBelow_cm {jd jd' jm : Ino} {cd cd' cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    {Dd Dd' : backend.Data} {nc : Nat}
    (h : dataJsTouchOrRmBelow ((jd, cd, (some (jm, cm, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) nc) :
    dataJsTouchOrRmBelow ((jd', cd', (some (jm, cm', ss) : DataSub), Dd') : Ino × DirCl × DataSub × backend.Data) nc := by
  intro jm0 cm0 js hs hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  exact h jm cm js hs (by rw [hx.2.2])

end pure

/-! ## The store opened at `first`, closed at a new row -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **A directory's claims split at the name `x`** (both halves of any `DirCl`; the archive's `dirCl_toName`). -/
theorem dirCl_toNameU (R : Roots) (j : Ino) (x : GoString) (cd : DirCl) {E : CoPset} (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv R -∗ cd.own (GF := GF) j (1 : Qp).half -∗ cd.own j (1 : Qp).half ={E}=∗ ∃ h1 h2 : NamesH,
      (DirCl.split x h1 h2).own j (1 : Qp).half ∗
      osNames j (.only [x]) (DFrac.own (1 : Qp).half) h1 ∗
      osNames j (.except [x]) (DFrac.own (1 : Qp).half) h2 ∗
      ⌜∀ n, DirCl.Same j n cd (.split x h1 h2)⌝ := by
  iintro #Hsi Hb Hc
  cases cd with
  | whole h =>
    ihave Hc := (DirCl.own_whole j _ h).1 $$ Hc
    imod DirCl.split_half R j x h h hE $$ Hsi Hb Hc with ⟨Hb, H1, H2, %hp⟩
    imodintro
    iexists (h.restrict j (.only [x])), (h.restrict j (.except [x]))
    iframe Hb H1 H2
    ipureintro; exact hp.2
  | split y h1 h2 =>
    by_cases hy : y = x
    · subst hy
      icases (DirCl.own_splitT j _ _ h1 h2).1 $$ Hc with ⟨H1, H2⟩
      imodintro
      iexists h1, h2
      iframe Hb H1 H2
      ipureintro; exact fun n => DirCl.same_refl j n _
    · icases (DirCl.own_splitT j _ y h1 h2).1 $$ Hc with ⟨H1, H2⟩
      imod DirCl.merge_half R j y h1 h2 h1 h2 hE $$ Hsi Hb H1 H2 with ⟨%h, Hb, Hc, %hp⟩
      imod DirCl.split_half R j x h h hE $$ Hsi Hb Hc with ⟨Hb, H1, H2, %hp2⟩
      imodintro
      iexists (h.restrict j (.only [x])), (h.restrict j (.except [x]))
      iframe Hb H1 H2
      ipureintro
      exact fun n => DirCl.same_trans (hp.2.2.1 n) (hp2.2 n)

theorem dataSnapAuthU_eq (c : DataNU) (img : w64 → backend.Data → IProp GF) {ms ms' : DataSub}
    (h : DataSub.snapMade ms = DataSub.snapMade ms') :
    dataSnapAuthU (GF := GF) c img ms ⊢ dataSnapAuthU c img ms' := by
  unfold dataSnapAuthU; rw [h]

theorem dataSnapsBU_eq (c : DataNU) (g : DataGU) {m1 m2 : Bool} (h : m1 = m2) :
    dataSnapsB (GF := GF) (c.toN g.R) g.toG m1 ⊢ dataSnapsB (c.toN g.R) g.toG m2 := by
  subst h; exact .rfl

/-- **The store at `first`, opened at a step, with code's row, closed at any new row** (`dataFirstAccDU` with a
closing at new claims `cd'`, a new sub-row `ms'` and a new commit bound `n'`): the body's halves of the claims and of
the row state, its `db` row (`dataDbFirst`), the snapshot directory's pin and authority, the commit bound and the crash
facts, at code's row `x`. -/
theorem dataFirstAccDU2 (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (E : CoPset)
    (hE : ↑dataN ⊆ E) (Jv iv : Ino) (x : Ino × DirCl × DataSub × backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗ ghostVar g.γdr (1 : Qp).half x ={E, E \ ↑dataN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half x ∗
      ∃ (blank : Bool) (n : Nat) (a : DataAbs),
        ⌜dataGoneTie x.1 x.2.1 x.2.2.1 n a ∧ dataLeftHA x.1 x.2.1 x.2.2.1 n blank ∧ dataMsTie x.1 x.2.1 x.2.2.1 ∧
          (DataSub.snapMade x.2.2.1 = true → dataMkDur x.1 x.2.1 x.2.2.1 n) ∧
          (c.dd, x.1) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ ∗
        x.2.1.own x.1 (1 : Qp).half ∗ dataSubRowA false (1 : Qp).half (1 : Qp).half x.2.2.1 ∗ osCommitLb n ∗
        ghostVar g.γdr (1 : Qp).half x ∗ dataDbFirst (c.toN g.R) g.toG blank x.2.2.1 n x.2.2.2 ∗
        dataSnapsB (c.toN g.R) g.toG (DataSub.snapMade x.2.2.1) ∗ dataSnapAuthU c img x.2.2.1 ∗
        (∀ (cd' : DirCl) (ms' : DataSub) (n' : Nat),
          ⌜dataGoneTie x.1 cd' ms' n' a ∧ dataLeftHA x.1 cd' ms' n' blank ∧ dataMsTie x.1 cd' ms' ∧
            (DataSub.snapMade ms' = true → dataMkDur x.1 cd' ms' n')⌝ -∗
          cd'.own x.1 (1 : Qp).half -∗ dataSubRowA false (1 : Qp).half (1 : Qp).half ms' -∗ osCommitLb n' -∗
          ghostVar g.γdr (1 : Qp).half (x.1, cd', ms', x.2.2.2) -∗
          dataDbFirst (c.toN g.R) g.toG blank ms' n' x.2.2.2 -∗ dataSnapsB (c.toN g.R) g.toG (DataSub.snapMade ms') -∗
          dataSnapAuthU c img ms' ={E \ ↑dataN, E}=∗ True) := by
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
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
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
  · iexfalso; iapply dataFirstLeftU_rowC c img g d x
    iframe HL Hx
  obtain ⟨ha, hft, hgone, hmk⟩ := htie
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL⟩ := hdirs
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst hxe
  imodintro
  iframe Hnc Hvw Hx
  iexists blank, n, a
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hmk, hR, hcl, hlen⟩
  iframe Hcd Hsr Hcn Hdr Hdbf Hsnaps Hauth
  iintro %cd' %ms' %n' %hp Hcd Hsr #Hcn' Hdr Hdbf Hsnaps Hauth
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
  iframe Hrm
  iexists DataPh.first
  simp only [dataBodyU]
  ileft
  iexists blank, jd, cd', ms', n', Dd, a
  isplitr
  · ipureintro; exact ⟨ha, hft, hg', hmk'⟩
  iframe Hdbf Hsnaps Hauth
  iunfold dataDirs
  isplitr
  · ipureintro; exact ⟨hR, hrw, hcl, hlen, hL'⟩
  iframe Hcd Hsr Hcn' Hdr
  ipureintro; exact hmt'

/-- A path's three pieces: a half and two quarters. -/
theorem osPathS_hqq (R : Roots) (d : GoString) (j : Ino) :
    osPathS (GF := GF) R d (DFrac.own 1) j ⊣⊢
      osPathS R d (DFrac.own (1 : Qp).half) j ∗ osPathS R d (DFrac.own (1 : Qp).half.half) j ∗
        osPathS R d (DFrac.own (1 : Qp).half.half) j := by
  refine (osPathS_halves R d j).trans ?_
  exact sep_congr .rfl (osPathS_quarters R d j)

theorem osNamesU_halves (j : Ino) (N : NameSet) (q : Qp) (h : NamesH) :
    osNames (GF := GF) j N (DFrac.own q) h ⊣⊢ osNames j N (DFrac.own q.half) h ∗ osNames j N (DFrac.own q.half) h := by
  have e := Fs.osNames_frac (GF := GF) j N q.half q.half h
  rw [Qp.half_add_half] at e
  exact e

theorem osPathSU_halves (R : Roots) (d : GoString) (j : Ino) (q : Qp) :
    osPathS (GF := GF) R d (DFrac.own q) j ⊣⊢ osPathS R d (DFrac.own q.half) j ∗ osPathS R d (DFrac.own q.half) j := by
  have h := Fs.osPathS_frac (GF := GF) R d q.half q.half j
  rw [Qp.half_add_half] at h
  exact h

theorem dataDbClaimCU_some (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    dataDbClaimCU (GF := GF) (some (jm, cm, some (js, hs))) ⊣⊢
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs := .rfl

theorem osPathSU_hh (R : Roots) (d : GoString) (j : Ino) (q : Qp) :
    osPathS (GF := GF) R d (DFrac.own (q.half + q.half)) j ⊣⊢ osPathS R d (DFrac.own q) j := by
  rw [Qp.half_add_half]; exact .rfl

/-- **The snapshot directory, borrowed from code's side** (D2's `removeBackendDurably` in the `dataDirs` arm, at a
row naming `member/snap`, `bootstrap.go:302-320`): the store opened once (`notCrashed`) to split the data directory's
claims at `member` and the member directory's at `snap` on both halves (`dirCl_toNameU`, the crash facts carried by
`DirCl.Same`), then a spine `dd → member → snap` out of shares of code's path and claims (`osPathS_child`), at the
snapshot directory's path (`config.snapDirOf`) with an eighth of the spine `q0`, half of its call permission, code's
half of the claim on `db`, code's halves of the row state and of `γk`, and code's commit bound past its logged unlinks.
The give-back takes the claim on `db` at any new history `hs'` and the row's data at any `Dd'` (the call's outcome),
with code's row state there and a commit bound past its unlinks, and rebuilds code's side at that row. -/
theorem dataSnapBorrowU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (js, hs))) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ dataCodeFxU c img g x ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ (cd' cm' : DirCl) (q0 : Qp),
        osPathS g.R (config.snapDirOf c.dd) (DFrac.own q0) js ∗
        osCallPerm (callKey g.R (config.snapDirOf c.dd)) (1 : Qp).half ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        ghostVar g.γdr (1 : Qp).half ((x.1, cd', some (jm, cm', some (js, hs)), x.2.2.2) :
          Ino × DirCl × DataSub × backend.Data) ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        (∃ nc : Nat, osCommitLb nc ∗ ⌜dataJsTouchOrRmBelow ((x.1, cd', some (jm, cm', some (js, hs)), x.2.2.2) :
          Ino × DirCl × DataSub × backend.Data) nc⌝) ∗
        (∀ (hs' : NamesH) (Dd' : backend.Data),
          osPathS g.R (config.snapDirOf c.dd) (DFrac.own q0) js -∗
          osCallPerm (callKey g.R (config.snapDirOf c.dd)) (1 : Qp).half -∗
          osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs' -∗
          ghostVar g.γdr (1 : Qp).half ((x.1, cd', some (jm, cm', some (js, hs')), Dd') :
            Ino × DirCl × DataSub × backend.Data) -∗
          dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗
          (∃ nc : Nat, osCommitLb nc ∗ ⌜dataJsTouchOrRmBelow ((x.1, cd', some (jm, cm', some (js, hs')), Dd') :
            Ino × DirCl × DataSub × backend.Data) nc⌝) -∗
          dataCodeFxU c img g ((x.1, cd', some (jm, cm', some (js, hs')), Dd') :
            Ino × DirCl × DataSub × backend.Data)) := by
  iintro #Hs Hnc Hc
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, -⟩
  iunfold dataHU at HH
  icases HH with ⟨-, -, #Hsi, -⟩
  obtain ⟨jx, cd, ms, Dd⟩ := x
  dsimp only at hx
  subst hx
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hxx, Hnc0, Hdr, Hrc, Hdbc, HtD, HtM⟩
  obtain ⟨hjd, -⟩ := hxx
  dsimp only at hjd
  subst jx
  iunfold dataRowC at Hrc
  icases Hrc with ⟨Hcd, Hcm⟩
  ihave Hdbc := (dataDbClaimCU_some jm cm js hs).1 $$ Hdbc
  dsimp only
  -- the store opened: both halves split, at `member` and at `snap`
  imod dataFirstAccDU2 c img g γd ⊤ CoPset.subseteq_top Jv iv
    ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
    $$ Hs Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, hR, hcl, hlen⟩ := hp
  dsimp only at hgone hL hmt hmk
  icases dataSubRowA_take false _ _ jm cm (some (js, hs)) $$ Hsr with ⟨Hcmb, Hss⟩
  imod dirCl_toNameU g.R jd go!"member" cd osShN_sub_noDataT $$ Hsi Hcdb Hcd with ⟨%hm, %h2, Hcdb, Hm, He, %hS1⟩
  imod dirCl_toNameU g.R jm go!"snap" cm osShN_sub_noDataT $$ Hsi Hcmb Hcm with ⟨%hsn, %h3, Hcmb, Hsn, Hse, %hS2⟩
  imod ghostVar_update_halves ((jd, DirCl.split go!"member" hm h2,
      (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
    g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS1' := hS1 n
  have hS2' := hS2 n
  have hp' : dataGoneTie jd (DirCl.split go!"member" hm h2)
        (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs))) n a ∧
      dataLeftHA jd (DirCl.split go!"member" hm h2) (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs))) n blank ∧
      dataMsTie jd (DirCl.split go!"member" hm h2) (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs))) ∧
      (DataSub.snapMade (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs))) = true →
        dataMkDur jd (DirCl.split go!"member" hm h2) (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs))) n) :=
    ⟨dataGoneTie_cmSU hS2' (dataGoneTie_cd hS1' hgone), dataLeftHA_cmSU hS2' (dataLeftHA_cd hS1' hL),
      dataMsTie_cmSU hS2' (dataMsTie_cd hS1' hmt), fun _ => dataMkDur_cmSU hS2' (dataMkDur_cd hS1' (hmk rfl))⟩
  ihave Hsr := Hss $$ %(DirCl.split go!"snap" hsn h3) Hcmb
  ihave Hdbf := dataDbFirst_cm (c.toN g.R) g.toG blank jm cm (DirCl.split go!"snap" hsn h3) (some (js, hs)) n Dd $$ Hdbf
  ihave Hsnaps := dataSnapsBU_eq c g (m1 := DataSub.snapMade ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data).2.2.1) (m2 := DataSub.snapMade
    (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs)) : DataSub)) rfl $$ Hsnaps
  ihave Hauth := dataSnapAuthU_eq c img (ms := ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data).2.2.1) (ms' := (some (jm, DirCl.split go!"snap" hsn h3, some (js, hs)) : DataSub))
    rfl $$ Hauth
  imod Hback $$ %(DirCl.split go!"member" hm h2) %(some (jm, DirCl.split go!"snap" hsn h3, some (js, hs))) %n %hp'
    Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  -- the directories as the claims name them now
  imod Fs.osNames_histCoh g.R jd (.only [go!"member"]) _ hm CoPset.subseteq_top $$ Hsi Hm with ⟨Hm, %hcoh1⟩
  imod Fs.osNames_histCoh g.R jm (.only [go!"snap"]) _ hsn CoPset.subseteq_top $$ Hsi Hsn with ⟨Hsn, %hcoh2⟩
  obtain ⟨hmj, hsj⟩ := hp'.2.2.1 jm _ _ rfl
  have hmj' : hm.cur !! go!"member" = some (.dir jm) := by
    rw [← hcoh1.2 (fun _ => True) (fun _ _ => trivial) go!"member" (by simp [NameSet.Mem])]
    simpa [DirCl.val] using hmj
  have hsj' : hsn.cur !! go!"snap" = some (.dir js) := by
    rw [← hcoh2.2 (fun _ => True) (fun _ _ => trivial) go!"snap" (by simp [NameSet.Mem])]
    simpa [DirCl.val] using hsj js hs rfl
  -- the spine: `dd` at a quarter, `member` at an eighth
  have hcl' := bootSnap.cleanAbs_of_cleanAbsPath hcl
  rw [config.snapDirOf_cleanAbs hcl']
  have hmo : NameOk go!"member" := by unfold NameOk; decide
  have hso : NameOk go!"snap" := by unfold NameOk; decide
  icases (osPathS_hqq g.R c.dd jd).1 $$ Hp with ⟨Hp2, Hpa, Hpb⟩
  icases (osNamesU_halves jd (.only [go!"member"]) (1 : Qp).half hm).1 $$ Hm with ⟨Hma, Hmb⟩
  ihave HpM := Fs.osPathS_child g.R c.dd go!"member" (DFrac.own (1 : Qp).half.half) jd jm hm hmo hmj' $$ Hpa Hma
  icases (osPathSU_halves g.R (child c.dd go!"member") jm (1 : Qp).half.half).1 $$ HpM with ⟨HpMa, HpMb⟩
  icases (osNamesU_halves jm (.only [go!"snap"]) (1 : Qp).half hsn).1 $$ Hsn with ⟨Hsn1, Hsn2⟩
  icases (osNamesU_halves jm (.only [go!"snap"]) (1 : Qp).half.half hsn).1 $$ Hsn1 with ⟨Hsn1a, Hsn1b⟩
  ihave HpS := Fs.osPathS_child g.R (child c.dd go!"member") go!"snap" (DFrac.own (1 : Qp).half.half.half) jm js hsn
    hso hsj' $$ HpMa Hsn1a
  -- the call permission: half, moved down the spine
  icases (Fs.osCallPerm_halves (callKey g.R c.dd) 1).1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd _ $$ Hp2 Hcp1 with ⟨Hp2, Hcp1⟩
  icases Fs.osCallPerm_child g.R (child c.dd go!"member") go!"snap" _ jm _ $$ HpMb Hcp1 with ⟨HpMb, Hcp1⟩
  icases Hnc0 with ⟨%nc, #Hlb, %hjs⟩
  imodintro
  iframe Hnc
  iexists (DirCl.split go!"member" hm h2), (DirCl.split go!"snap" hsn h3), (1 : Qp).half.half.half
  iframe HpS Hcp1 Hdbc Hdr Hk
  isplitr
  · iexists nc
    iframe Hlb
    ipureintro; exact dataJsTouchOrRmBelow_cm hjs
  iintro %hs' %Dd' HpS Hcp1 Hdbc Hdr Hk Hnc'
  -- the spine taken apart
  icases Fs.osCallPerm_unchild g.R (child c.dd go!"member") go!"snap" _ jm _ $$ HpMb Hcp1 with ⟨HpMb, Hcp1⟩
  icases Fs.osCallPerm_unchild g.R c.dd go!"member" _ jd _ $$ Hp2 Hcp1 with ⟨Hp2, Hcp1⟩
  ihave Hcp := (Fs.osCallPerm_halves (callKey g.R c.dd) 1).2 $$ [Hcp1 Hcp2]
  · iframe Hcp1 Hcp2
  ihave Hu := Fs.osPathS_unchild g.R (child c.dd go!"member") go!"snap" jm js (1 : Qp).half.half.half
    (1 : Qp).half.half.half hso $$ [HpS HpMb]
  · iframe HpS HpMb
  icases Hu with ⟨%h'', HpM, Hsn1a, %-⟩
  icases Fs.osNames_agree jm (.only [go!"snap"]) _ _ h'' hsn $$ Hsn1a Hsn1b with %he1
  subst he1
  ihave Hsn1 := (osNamesU_halves jm (.only [go!"snap"]) (1 : Qp).half.half h'').2 $$ [Hsn1a Hsn1b]
  · iframe Hsn1a Hsn1b
  ihave Hsn := (osNamesU_halves jm (.only [go!"snap"]) (1 : Qp).half h'').2 $$ [Hsn1 Hsn2]
  · iframe Hsn1 Hsn2
  ihave HpM := (osPathSU_hh g.R (child c.dd go!"member") jm (1 : Qp).half.half).1 $$ HpM
  ihave Hu := Fs.osPathS_unchild g.R c.dd go!"member" jd jm (1 : Qp).half.half (1 : Qp).half.half hmo $$ [HpM Hpb]
  · iframe HpM Hpb
  icases Hu with ⟨%h4, Hpab, Hma, %-⟩
  icases Fs.osNames_agree jd (.only [go!"member"]) _ _ h4 hm $$ Hma Hmb with %he2
  subst he2
  ihave Hm := (osNamesU_halves jd (.only [go!"member"]) (1 : Qp).half h4).2 $$ [Hma Hmb]
  · iframe Hma Hmb
  ihave Hpab := (osPathSU_hh g.R c.dd jd (1 : Qp).half).1 $$ Hpab
  ihave Hp := (osPathS_halves g.R c.dd jd).2 $$ [Hpab Hp2]
  · iframe Hpab Hp2
  -- code's side at the new row
  iunfold dataCodeFxU
  iexists jd, Jv, iv
  iframe Hvw Hp Hcp Hk Hdr Hnc'
  isplitr
  · ipureintro
    exact ⟨rfl, dataMsTie_hs hp'.2.2.1⟩
  isplitl [Hm He Hsn Hse]
  · iunfold dataRowC
    dsimp only
    isplitl [Hm He]
    · iapply (DirCl.own_splitT jd _ go!"member" h4 h2).2
      iframe Hm He
    · iapply (DirCl.own_splitT jm _ go!"snap" h'' h3).2
      iframe Hsn Hse
  isplitl [Hdbc]
  · iapply (dataDbClaimCU_some jm _ js hs').2
    iexact Hdbc
  dsimp only [dataMTouchU]
  rw [hS1'.1, hS2'.1]
  iframe HtD HtM

end iris

end Skel
end etcd_dist
end EtcdGrove
end Perennial
