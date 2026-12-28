/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: `bootstrapSnapshot`'s lends at a first start, over the window body (F-D4-5).** Ported from the
archive's `robust/DataSnapLend.lean` (origin/d4-hsc-integ) onto `DataU.lean`'s first arm with the window flag `w`.
Go (fork `ffcd2bf6e`): `bootstrapSnapshot` (`bootstrap.go:214-257`) calls `TouchDirAll(cfg.SnapDir())`
(`client/pkg/fileutil/fileutil.go:49-84`), which makes `member/snap` (`os.MkdirAll`) or finds it, syncs the parent, and
probes it (`IsDirWriteable`, `:36-45`: writes and removes `snap/.touch`). The developer-level fact: the call makes or
probes the snapshot directory and nothing else; until it returns, a crash may lose the `mkdir` (its parent's sync is
inside the call), so the body is in the window (`w = true`), where `db`'s row is tied only at crashes keeping the
`mkdir` (`dataDbFirstFU`) and the snapshot directory's whole claim is the body's and code's halves; at the return the
directory's invariant is allocated and the pin set (`DataUSnapRet.lean`, this file's `dataReturnSU`).

* `dataFirstAccWU`: the store at `first`, opened at any window flag, closed at any;
* `dataPrepSU`: before the call, `member`'s claims split at `snap` on both halves (the window refuted by the row);
* `dataMkLendSU`/`dataProbeLendSU`: the lenders of `osNamesLendMk jm (.only [snap])` and of the new directory's
  probe; the `mkdir`'s commit enters the window (the body's quarter of the unset pin, code's quarter in `dataLdJSU`).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapRet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUTouchM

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

/-! ## The window's pure carries -/

section pure
variable [GooseExts]

/-- (window) **The lent `mkdir` of `member/snap` makes `dataWinKU`**: before it, every crash keeping the entries below
`n` and `member` finds `snap` absent (`dataLeftHA` at no snapshot directory); a crash dropping the `mkdir` (`¬ K x`)
reads `snap` as before (`hh'`), so one finding `snap` at `J` kept `x`. -/
theorem dataWinKU_mkdirS (jd jm J : Ino) (cd : DirCl) (h h' h2 hJ : NamesH) (n x : Nat) (blank : Bool)
    (hL : dataLeftHA jd cd (some (jm, .split go!"snap" h h2, none)) n blank)
    (hh' : ∀ K : Nat → Prop, ¬ K x → h'.valAfter jm K go!"snap" = h.valAfter jm K go!"snap")
    (hsub : ∀ y ∈ h.ents, y ∈ h'.ents) :
    dataWinKU jd cd (some (jm, .split go!"snap" h' h2, some (J, hJ))) n x := by
  intro K hK jm' cm' js hs he hm hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  refine Classical.byContradiction fun hx => ?_
  have hK0 : ∀ c ∈ dataHs cd (some (jm, .split go!"snap" h h2, none)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hy hyn
    simp only [dataHs, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hK c (by simp only [dataHs, List.mem_append]; exact .inl (.inl hc)) y e E hy hyn
    · simp only [DirCl.hs, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with hc | hc
      · rw [hc] at hy; exact hK h' (by simp [dataHs, DirCl.hs]) y e E (hsub _ hy) hyn
      · rw [hc] at hy; exact hK h2 (by simp [dataHs, DirCl.hs]) y e E hy hyn
  obtain ⟨-, -, h3⟩ := hL K hK0
  rcases h3 with ⟨hn, -⟩ | ⟨jm2, cm2, ss, he2, -, -, -, h5⟩
  · rw [hn] at hm; cases hm
  · simp only [Option.some.injEq, Prod.mk.injEq] at he2
    obtain ⟨rfl, rfl, rfl⟩ := he2
    rcases h5 with ⟨hsn, -⟩ | ⟨js2, hs2, hss, -⟩
    · simp only [DirCl.val, ↓reduceIte] at hs' hsn
      rw [hh' K hx, hsn] at hs'
      cases hs'
    · cases hss

/-- (window) **The lent `mkdir` of `member/snap` enters the window**: at a crash finding `snap` at `J` the `mkdir` was
kept (`dataWinKU_mkdirS`), so `J` names nothing (`mkNew`'s crash value). -/
theorem dataWinHU_mkdirS (jd jm J : Ino) (cd : DirCl) (h h2 hJ : NamesH) (n x s : Nat) (blank : Bool)
    (hL : dataLeftHA jd cd (some (jm, .split go!"snap" h h2, none)) n blank)
    (hJv : ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none) :
    dataWinHU jd cd (some (jm, .split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n := by
  intro K hK jm0 cm0 js hs he hm hsn
  have hx := dataWinKU_mkdirS jd jm J cd h (mkSnapH jm J s x h) h2 hJ n x blank hL
    (mkSnapH_prem jm J s x h).1 (mkSnapH_prem jm J s x h).2 K hK jm0 cm0 js hs he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, -, rfl, rfl⟩ := he
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [hJv K hx b] at hb; cases hb
  · unfold touchP; rw [hJv K hx]; exact .inl rfl

theorem dataWinHU_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hV2 : ∀ K, hs'.valAfter js K go!".touch" = hs.valAfter js K go!".touch" ∨ touchP (hs'.valAfter js K))
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataWinHU jd cd (some (jm, cm, some (js, hs))) n) :
    dataWinHU jd cd (some (jm, cm, some (js, hs'))) n := by
  intro K hK jm0 cm0 js0 hs0 he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := H K (hK_js hsub hK) jm cm js hs rfl hm hsn
  refine ⟨fun b hb => ?_, ?_⟩
  · by_cases hbt : b = go!".touch"
    · subst hbt; simp
    · rw [hV1 K b hbt] at hb; exact h1 b hb
  · rcases hV2 K with e | e
    · unfold touchP at h2 ⊢; rw [e]; exact h2
    · exact e

theorem dataWinKU_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n x : Nat}
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataWinKU jd cd (some (jm, cm, some (js, hs))) n x) :
    dataWinKU jd cd (some (jm, cm, some (js, hs'))) n x := by
  intro K hK jm0 cm0 js0 hs0 he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact H K (hK_js hsub hK) jm cm js hs rfl hm hsn

theorem dbTieXU_js {x : Nat} {js : Ino} {hs hs' : NamesH} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents) (s : CState) (h : dbTieXU x js hs n s) : dbTieXU x js hs' n s := by
  intro K hKx hK i hf
  rw [hV1 K go!"db" (by decide)] at hf
  exact h K hKx (fun y e E hy hyn => hK y e E (hsub _ hy) hyn) i hf

end pure

/-! ## The window's `db` row -/

section dbkeepX
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [L : GooseLocalGS GF]

/-- (window) **The window's row made fresh** (the snapshot directory's `mkdir`): state `none`, `db` absent at every
crash keeping the `mkdir` (`mkNew`'s crash value). -/
theorem dbKeepFSXU_fresh (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool)
    (hnone : ∀ K : Nat → Prop, K x → hs.valAfter js K go!"db" = none) :
    ⊢ |==> dbKeepFSXU (L := L) x js hs n blank ∅ := by
  imod ghostVar_alloc (GF := GF) (none : CState) with ⟨%γk, Hv⟩
  icases (ghostVar_split_half γk (1 : Qp) (none : CState)).1 $$ Hv with ⟨Hv1, Hv2⟩
  imodintro
  unfold dbKeepFSXU
  iexists γk, none
  iframe Hv1
  simp only [invResS, dbStOk, thrResS, dbIdleS, CsWf]
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro
    intro K hKx _ i hv
    rw [hnone K hKx] at hv; cases hv
  iframe Hv2
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  ipureintro; trivial

/-- (window) The window's row across a step of `js`'s claim keeping `db`'s value at every crash keeping `x`. -/
theorem dbKeepFSXU_retie (x : Nat) (js : Ino) (hs hs' : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (h : ∀ s, dbTieXU x js hs n s → dbTieXU x js hs' n s) :
    dbKeepFSXU (L := L) x js hs n blank D ⊢ dbKeepFSXU (L := L) x js hs' n blank D := by
  unfold dbKeepFSXU
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro; exact h s ht

/-- (the return) **The window's `db` row out of the window at the restricted history**: once every writer of `db` is
below `n`, the window's tie (at crashes keeping the `mkdir`) is `dbTie` at `db`'s restriction (read at the crash keeping
everything, which keeps the `mkdir`). -/
theorem dbKeepFSXU_ret (x : Nat) (js : Ino) (hs : NamesH) (n0 n : Nat) (blank : Bool) (D : bbolt.Data)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n) :
    dbKeepFSXU (L := L) x js hs n0 blank D ⊢ dbKeepFS (L := L) js (hs.restrict js (.only [go!"db"])) n blank D := by
  unfold dbKeepFS dbKeepFSXU
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro
  intro K hK i hf
  rw [valAfter_db_ret hs js K n hw hK] at hf
  exact ht (fun _ => True) trivial (fun _ _ _ _ _ => trivial) i hf

end dbkeepX

/-! ## The window body's pieces -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The unset pin's half as two quarters (the window's entry: one for the body, one for code's probe token). -/
theorem dataPinNoneU_split (γp : GName) : dataPinNone (GF := GF) GName γp ⊢ dataPinQU γp ∗ dataPinQU γp := by
  unfold dataPinQU dataPinNone
  iintro H
  icases dghostVar_split γp (none : Option GName) (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
    $$ [H] with ⟨H1, H2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact H
  iframe H1 H2

theorem dataSnapsB_falseU (c : DataN) (g : DataG) {m : Bool} (hm : m = false) :
    dataSnapsB (GF := GF) c g m ⊢ dataPinNone GName g.γps := by
  subst hm
  simp only [dataSnapsB, Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem dataSnapsWU_trueI (c : DataN) (g : DataG) (m : Bool) : dataPinQU g.γps ⊢ dataSnapsWU (GF := GF) c g true m := by
  unfold dataSnapsWU; simp only [↓reduceIte]; exact .rfl

theorem dataSnapAuthU_none (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub)
    (h : DataSub.snapMade ms = false) :
    dataSnapAuthU (GF := GF) c img ms ⊢ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) := by
  unfold dataSnapAuthU; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem dataSnapAuthWU_trueI (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub) :
    ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ⊢ dataSnapAuthWU (GF := GF) c img true ms := by
  unfold dataSnapAuthWU; simp only [↓reduceIte]; exact .rfl

theorem dataSnapAuthWU_trueE (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub) :
    dataSnapAuthWU (GF := GF) c img true ms ⊢ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) := by
  unfold dataSnapAuthWU; simp only [↓reduceIte]; exact .rfl

/-- Out of the window at a row naming no snapshot directory: the window flag is `false`. -/
theorem dataSubRowFU_notMade (w : Bool) (ms : DataSub) (h : DataSub.snapMade ms = false) :
    dataSubRowFU (GF := GF) w ms ⊢ ⌜w = false⌝ ∗ dataSubRowA false (1 : Qp).half (1 : Qp).half ms := by
  cases w
  · unfold dataSubRowFU; simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H; iframe H
  · unfold dataSubRowFU; simp only [↓reduceIte]
    iintro ⟨%h', -⟩; rw [h] at h'; cases h'

theorem dataSubRowA_noneE (e : Bool) (q qs : Qp) (jm : Ino) (cm : DirCl) :
    dataSubRowA (GF := GF) e q qs (some (jm, cm, none)) ⊢ cm.own jm q := .rfl

theorem dataSubRowFU_falseN (jm : Ino) (cm : DirCl) :
    cm.own (GF := GF) jm (1 : Qp).half ⊢ dataSubRowFU false (some (jm, cm, none)) := by
  unfold dataSubRowFU; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem dataSubRowFU_falseI (ms : DataSub) :
    dataSubRowA false (1 : Qp).half (1 : Qp).half ms ⊢ dataSubRowFU (GF := GF) false ms := by
  unfold dataSubRowFU; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

/-- (window) The body's half of the snapshot directory's whole claim, lent and taken back changed. -/
theorem dataSubRowFU_takeJ (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    dataSubRowFU (GF := GF) true (some (jm, cm, some (js, hs))) ⊢
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ ∀ hs' : NamesH,
        osNames js (.except []) (DFrac.own (1 : Qp).half) hs' -∗ dataSubRowFU true (some (jm, cm, some (js, hs'))) := by
  simp only [dataSubRowFU, dataSubClaims, ↓reduceIte]
  iintro ⟨-, Hc, Hj⟩
  iframe Hj
  iintro %hs' Hj
  iframe Hc Hj
  ipureintro; rfl

/-- (window) The body's half of the claims at the window's entry. -/
theorem dataSubRowFU_mkJ (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    cm.own (GF := GF) jm (1 : Qp).half ∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hs ⊢
      dataSubRowFU true (some (jm, cm, some (js, hs))) := by
  simp only [dataSubRowFU, dataSubClaims, ↓reduceIte]
  iintro ⟨Hc, Hj⟩
  iframe Hc Hj
  ipureintro; rfl

/-- (the return) The body's half of the claims below `jd`: the window's (half of `js`'s whole claim) given, route
(A)'s at `db`'s claim taken back. -/
theorem dataSubRowFU_ret (jm : Ino) (cm : DirCl) (js : Ino) (hs hd : NamesH) :
    dataSubRowFU (GF := GF) true (some (jm, cm, some (js, hs))) ⊢
      cm.own jm (1 : Qp).half ∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗
      (cm.own jm (1 : Qp).half -∗ osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hd -∗
        dataSubRowFU false (some (jm, cm, some (js, hd)))) := by
  simp only [dataSubRowFU, dataSubClaims, dataSubRowA, ↓reduceIte, Bool.false_eq_true]
  iintro ⟨-, Hc, Hj⟩
  iframe Hc Hj
  iintro Hc Hd
  iframe Hc Hd

/-- (window) **Code's probe token refutes a made row out of the window**: its quarter of the unset pin against a set
pin (`dataSnapsB … true`). -/
theorem dataSnapsWU_q (c : DataN) (g : DataG) (w : Bool) {m : Bool} (hm : m = true) :
    ⊢ dataPinQU (GF := GF) g.γps -∗ dataSnapsWU c g w m -∗
      ⌜w = true⌝ ∗ dataPinQU g.γps ∗ dataSnapsWU c g w m := by
  subst hm
  cases w
  · simp only [dataSnapsWU, dataSnapsB, Bool.false_eq_true, ↓reduceIte]
    iintro Hq ⟨%γk, Hp, -⟩
    iexfalso; iapply dataPinQU_pinned g.γps γk; iframe Hp Hq
  · iintro Hq H; iframe Hq H; ipureintro; rfl

/-- (window) The window's `db` row across a probe step of `js`'s claim. -/
theorem dataDbFirstFU_js (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl)
    (js : Ino) (hs hs' : NamesH) (n : Nat) (Dd : backend.Data)
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents) :
    dataDbFirstFU (GF := GF) true c g blank jd cd (some (jm, cm, some (js, hs))) n Dd ⊢
      dataDbFirstFU true c g blank jd cd (some (jm, cm, some (js, hs'))) n Dd := by
  simp only [dataDbFirstFU]
  iintro ⟨%x, %hp, Hk, Hr⟩
  iexists x
  isplitr
  · ipureintro; exact dataWinKU_js hsub hp
  ihave Hk := dbKeepFSXU_retie (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs hs' n blank Dd
    (dbTieXU_js hV1 hsub) $$ Hk
  iframe Hk Hr

/-- (window) **The window's `db` row made at the `mkdir` of `member/snap`**: before it no file (`Dd = ∅`); after it,
at the `mkdir`'s index `x`, a fresh row (`dbKeepFSXU_fresh`). -/
theorem dataDbFirstFU_mkS (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm cm' : DirCl)
    (J : Ino) (hJ : NamesH) (n x : Nat) (Dd : backend.Data)
    (hW : dataWinKU jd cd (some (jm, cm', some (J, hJ))) n x)
    (hnone : ∀ K : Nat → Prop, K x → hJ.valAfter J K go!"db" = none) :
    dataDbFirst (GF := GF) c g blank (some (jm, cm, none)) n Dd ⊢
      |==> dataDbFirstFU true c g blank jd cd (some (jm, cm', some (J, hJ))) n Dd := by
  simp only [dataDbFirstFU, dataDbFirst]
  iintro ⟨%hD, Hk, Hv⟩
  subst hD
  imod dbKeepFSXU_fresh (G := hG.goose_globalGS) (L := hG.goose_localGS) x J hJ n blank hnone with Hx
  imodintro
  iexists x
  isplitr
  · ipureintro; exact hW
  iframe Hx Hk Hv

/-- (the return) The window's `db` row leaves the window at `db`'s restriction and the bound `n`. -/
theorem dataDbFirstFU_ret (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl)
    (js : Ino) (hs : NamesH) (n0 n : Nat) (Dd : backend.Data)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n) :
    dataDbFirstFU (GF := GF) true c g blank jd cd (some (jm, cm, some (js, hs))) n0 Dd ⊢
      dataDbFirstFU false c g blank jd cd (some (jm, cm, some (js, hs.restrict js (.only [go!"db"])))) n Dd := by
  simp only [dataDbFirstFU, dataDbFirst]
  iintro ⟨%x, -, Hk, Hr⟩
  ihave Hk := dbKeepFSXU_ret (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n0 n blank Dd hw $$ Hk
  iframe Hk Hr
  ipureintro
  unfold dbDurOk dbWritesBelow
  refine Or.inl ?_
  intro xe hxe hwr
  obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
  rw [← h1]
  exact hw xe'.1 xe'.2.1 xe'.2.2 hxe' (h2 ▸ hwr)

/-- **The store at `first`, opened at any window flag, closed at any** (the window's moves: the `mkdir` of
`member/snap` enters it, the return leaves it; a probe step stays in it): `notCrashed` refutes the crashed side, code's
view at `first` the other phases and the spine arm. The body's pieces at the flag `w`, closed at a new flag `w'`, claims
`cd'`, sub-row `ms'` and commit bound `n'`. -/
theorem dataFirstAccWU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (E : CoPset)
    (hE : ↑dataN ⊆ E) (Jv iv : Ino) (x : Ino × DirCl × DataSub × backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗ ghostVar g.γdr (1 : Qp).half x ={E, E \ ↑dataN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half x ∗
      ∃ (blank : Bool) (n : Nat) (a : DataAbs) (w : Bool),
        ⌜dataGoneTie x.1 x.2.1 x.2.2.1 n a ∧ dataLeftHA x.1 x.2.1 x.2.2.1 n blank ∧ dataMsTie x.1 x.2.1 x.2.2.1 ∧
          (w = true → dataWinHU x.1 x.2.1 x.2.2.1 n) ∧
          (w = false → DataSub.snapMade x.2.2.1 = true → dataMkDur x.1 x.2.1 x.2.2.1 n) ∧
          (c.dd, x.1) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096⌝ ∗
        x.2.1.own x.1 (1 : Qp).half ∗ dataSubRowFU w x.2.2.1 ∗ osCommitLb n ∗
        ghostVar g.γdr (1 : Qp).half x ∗ dataDbFirstFU w (c.toN g.R) g.toG blank x.1 x.2.1 x.2.2.1 n x.2.2.2 ∗
        dataSnapsWU (c.toN g.R) g.toG w (DataSub.snapMade x.2.2.1) ∗ dataSnapAuthWU c img w x.2.2.1 ∗
        (∀ (w' : Bool) (cd' : DirCl) (ms' : DataSub) (n' : Nat),
          ⌜dataGoneTie x.1 cd' ms' n' a ∧ dataLeftHA x.1 cd' ms' n' blank ∧ dataMsTie x.1 cd' ms' ∧
            (w' = true → dataWinHU x.1 cd' ms' n') ∧
            (w' = false → DataSub.snapMade ms' = true → dataMkDur x.1 cd' ms' n')⌝ -∗
          cd'.own x.1 (1 : Qp).half -∗ dataSubRowFU w' ms' -∗ osCommitLb n' -∗
          ghostVar g.γdr (1 : Qp).half (x.1, cd', ms', x.2.2.2) -∗
          dataDbFirstFU w' (c.toN g.R) g.toG blank x.1 cd' ms' n' x.2.2.2 -∗
          dataSnapsWU (c.toN g.R) g.toG w' (DataSub.snapMade ms') -∗
          dataSnapAuthWU c img w' ms' ={E \ ↑dataN, E}=∗ True) := by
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
    icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩ |
      ⟨%jd, %jm, %js, %hd, %hm, %hs, %n, %i0, %D, %Dl, %Dc, -, -, -, -, -, -, -, -, -, Hop, -⟩)
    · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
      · iunfold dataDbOpened at Hop; iexfalso; iexact Hop
      · iunfold dataDbOpened at Hop; iexfalso; iexact Hop
      · iunfold dataDbOpened at Hop
        icases Hop with ⟨-, %γo, -, -, -, -, -, %J, Hv⟩
        icases dataView_agree g.toG _ _ $$ Hvw Hv with %hv
        simp at hv
    · -- (D3-17) the open over the spine: the same view
      iunfold dataDbOpened at Hop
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
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdbf, Hsnaps, Hauth, Hwin⟩ | HL)
  rotate_left
  · iexfalso; iapply dataFirstLeftU_view c img g d Jv iv
    iframe HL Hvw
  obtain ⟨ha, hft, hgone, hmk⟩ := htie
  iunfold dataDirsFU at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL, hW⟩ := hdirs
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst hxe
  imodintro
  iframe Hnc Hvw Hx
  iexists blank, n, a, w
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hW, hmk, hR, hcl, hlen⟩
  iframe Hcd Hsr Hcn Hdr Hdbf Hsnaps Hauth
  iintro %w' %cd' %ms' %n' %hp Hcd Hsr #Hcn' Hdr Hdbf Hsnaps Hauth
  obtain ⟨hg', hL', hmt', hW', hmk'⟩ := hp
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
  iexists blank, jd, cd', ms', n', Dd, a, w'
  isplitr
  · ipureintro; exact ⟨ha, hft, hg', hmk'⟩
  iframe Hdbf Hsnaps Hauth Hwin
  iunfold dataDirsFU
  isplitr
  · ipureintro; exact ⟨hR, hrw, hcl, hlen, hL', hW'⟩
  iframe Hcd Hsr Hcn' Hdr
  ipureintro; exact hmt'

/-- **The prep of `bootstrapSnapshot`'s lend** (before the call; the archive's `dataPrepS`): the store opened at the
row naming `member` without the snapshot directory (the window refuted by the row, `dataPinCU_noSnap`), `member`'s
claims split at `snap` on both halves (`dirCl_toNameU`, the crash facts carried by `DirCl.Same`), the row state updated
on both halves; `snap` absent in code's claim, the rest's names `.touch` and `snap`, its `.touch` the old claims'. -/
theorem dataPrepSU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Jv iv jd : Ino)
    (cd : DirCl) (jm : Ino) (cm : DirCl) (Dd : backend.Data) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, cm, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      cm.own jm (1 : Qp).half ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, Jv, iv) ∗ ∃ hm h2 : NamesH,
        ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, none) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) ∗
        osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
        osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h2 ∗
        ⌜hm.cur !! go!"snap" = none ∧ (∀ b, (h2.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧
          h2.cur !! go!".touch" = cm.val jm (fun _ => True) go!".touch" ∧
          (c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
          dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, none))⌝ := by
  iintro #Hs Hnc Hvw Hdr Hcm
  ihave #Hsi := dataStoreInvU_si c img g γd $$ Hs
  ihave #Hp0 : dataPinCU (GF := GF) g (some (jm, cm, none) : DataSub) $$ []
  · iapply dataPinCU_noSnap g _ rfl
  imod dataFirstAccDU3 c img g γd ⊤ CoPset.subseteq_top Jv iv jd cd (some (jm, cm, none)) Dd $$ Hs Hp0 Hnc Hvw Hdr
    with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hmk, hR, hcl, hlen⟩ := hp
  icases dataSubRowA_take false _ _ jm cm none $$ Hsr with ⟨Hcmb, Hss⟩
  imod dirCl_toNameU g.R jm go!"snap" cm osShN_sub_noDataT $$ Hsi Hcmb Hcm with ⟨%hm, %h2, Hcmb, Hm, He, %hS⟩
  imod Fs.osNames_histCoh g.R jm (.only [go!"snap"]) _ hm osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
  imod Fs.osNames_histCoh g.R jm (.except [go!"snap"]) _ h2 osShN_sub_noDataT $$ Hsi He with ⟨He, %hcoh2⟩
  have hcmN : ∀ b, (cm.val jm (fun _ => True) b).isSome → b ∈ [go!".touch", go!"snap"] := by
    obtain ⟨hmem0, -⟩ := hmt jm cm none rfl
    obtain ⟨-, -, h3⟩ := hL (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    rcases h3 with ⟨h3, -⟩ | ⟨jm0, cm0, ss0, he, -, h4, -, -⟩
    · rw [hmem0] at h3; cases h3
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h4
  have hnm := split_names (hS n) hcoh2 hcmN (List.Mem.tail _ (List.Mem.head _))
  have htm := split_cur_eq (hS n) hcoh2 go!".touch" (by decide)
  imod ghostVar_update_halves ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, none) : DataSub), Dd) :
    Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS' := hS n
  have hp' : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm h2, none)) n a ∧
      dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm h2, none)) n blank ∧
      dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, none)) ∧
      (DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, none)) = true →
        dataMkDur jd cd (some (jm, DirCl.split go!"snap" hm h2, none)) n) :=
    ⟨dataGoneTie_cmSU hS' hgone, dataLeftHA_cmSU hS' hL, dataMsTie_cmSU hS' hmt, fun h => by cases h⟩
  have hval : (DirCl.split go!"snap" hm h2).val jm (fun _ => True) go!"snap" = hm.cur !! go!"snap" := by
    simp only [DirCl.val, ↓reduceIte]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"snap" (by simp [NameSet.Mem])
  ihave Hsr := Hss $$ %(DirCl.split go!"snap" hm h2) Hcmb
  ihave Hdbf := dataDbFirst_cm (c.toN g.R) g.toG blank jm cm (DirCl.split go!"snap" hm h2) none n Dd $$ Hdbf
  ihave Hsnaps := dataSnapsBU_eq c g (m1 := DataSub.snapMade (some (jm, cm, none) : DataSub))
    (m2 := DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, none) : DataSub)) rfl $$ Hsnaps
  ihave Hauth := dataSnapAuthU_eq c img (ms := (some (jm, cm, none) : DataSub))
    (ms' := (some (jm, DirCl.split go!"snap" hm h2, none) : DataSub)) rfl $$ Hauth
  imod Hback $$ %cd %(some (jm, DirCl.split go!"snap" hm h2, none)) %n %hp' Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  imodintro
  iframe Hnc Hvw
  iexists hm, h2
  iframe Hdr Hm He
  ipureintro
  refine ⟨?_, hnm, htm, hR, hcl, hlen, hp'.2.2.1⟩
  obtain ⟨hmem, -⟩ := hp'.2.2.1 jm _ none rfl
  obtain ⟨-, -, h3⟩ := hp'.2.1 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  rcases h3 with ⟨h3, -⟩ | ⟨jm0, cm0, ss0, he, hm0, -, -, h6⟩
  · rw [hmem] at h3; cases h3
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases h6 with ⟨h6, -⟩ | ⟨js, hs, hss, -⟩
  · rw [← hval]; exact h6
  · cases hss

/-- **The `mkdir` lender's token** (`bootstrapSnapshot`'s `Ld`): before the `mkdir` of `snap`, code's half of the row
state at `member`'s claims split at `snap` (that claim at `h`, no snapshot directory) and code's half of the view;
once `snap` names a directory, nothing (code's halves are in `dataLdJSU`). -/
def dataLdSU (g : DataGU) (jd : Ino) (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino)
    (h : NamesH) : IProp GF :=
  iprop((ghostVar g.γdr (1 : Qp).half
      ((jd, cd, (some (jm, DirCl.split go!"snap" h h2, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv)) ∨ ⌜∃ J, h.cur !! go!"snap" = some (.dir J)⌝)

/-- **The snapshot directory's lender token** (`LdJ`): code's half of the row state at the row naming the snapshot
directory `J` at `hs`, `member`'s `snap` naming `J`, code's half of the view, and the window's other quarter of the
unset pin (`dataPinQU`: it refutes a made row out of the window, so the body holds its half of `J`'s whole claim). -/
def dataLdJSU (g : DataGU) (jd : Ino) (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino)
    (J : Ino) (hs : NamesH) : IProp GF :=
  iprop(∃ hm : NamesH, ghostVar g.γdr (1 : Qp).half
      ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, hs)) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv) ∗ ⌜hm.cur !! go!"snap" = some (.dir J)⌝ ∗ dataPinQU g.γps)

/-- **The store lends its half of the snapshot directory's whole claim to a probe** (`touchOk`), in the window: per
step, the store opened (`dataFirstAccWU`), the window forced by the token's quarter of the unset pin (`dataSnapsWU_q`),
the body's half given; at the commit the row moves to the step's history on both halves, the crash facts carried
(`jsStep_val`: no name but `.touch` changes). -/
theorem dataProbeLendSU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (jd : Ino)
    (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv J : Ino) :
    dataStoreInvU (GF := GF) c img g γd ⊢
      osNamesLend J (.except []) (1 : Qp).half (touchOk J) (dataLdJSU g jd cd jm h2 Dd Jv iv J) := by
  iintro #Hs
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iunfold dataLdJSU at HLd
  icases HLd with ⟨%hm, Hdr, Hvw, %hmJ, Hq⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
      ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, h)) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) ∗
    dataView g.toG (DataPh.first, Jv, iv) ∗ dataPinQU g.γps) Fs.osAuMask $$ [] [Hdr Hvw Hq]
  rotate_left
  · iframe Hdr Hvw Hq
  iintro !> ⟨Hdr, Hvw, Hq⟩
  unfold Fs.osAUncPre
  iintro Hnc
  imod dataFirstAccWU c img g γd Fs.osAuMask dataN_sub_osAuMaskU Jv iv
    ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, h)) : DataSub), Dd) :
      Ino × DirCl × DataSub × backend.Data) $$ Hs Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %w, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, hW, -, -, -, -⟩ := hp
  dsimp only at hgone hL hmt hW
  icases dataSnapsWU_q (c.toN g.R) g.toG w
    (m := DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (J, h)))) rfl $$ Hq Hsnaps with ⟨%hw, Hq, Hsnaps⟩
  subst hw
  icases dataSubRowFU_takeJ jm (DirCl.split go!"snap" hm h2) J h $$ Hsr with ⟨Hn, Hss⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn]
  · iexact Hn
  iframe Hnc
  isplit
  · -- abort: the body as it was
    iintro Hn
    imod Hmcl with -
    ihave Hsr := Hss $$ %h Hn
    have hp0 : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n a ∧
        dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n blank ∧
        dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) ∧
        (true = true → dataWinHU jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n) ∧
        (true = false → DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) = true →
          dataMkDur jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n) :=
      ⟨hgone, hL, hmt, hW, fun h => by cases h⟩
    imod Hback $$ %true %cd %(some (jm, DirCl.split go!"snap" hm h2, some (J, h))) %n %hp0
      Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
    imodintro
    try dsimp only
    iframe Hdr Hvw Hq
  · -- commit: the row at the step's history
    iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod ghostVar_update_halves
      ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o)) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod Hmcl with -
    obtain ⟨hV1, hV2, hsub⟩ := jsStep_val hok
    have hp' : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n a ∧
        dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n blank ∧
        dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) ∧
        (true = true → dataWinHU jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n) ∧
        (true = false → DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) = true →
          dataMkDur jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n) :=
      ⟨dataGoneTie_js hV1 hsub hgone, dataLeftHA_js hV1 hsub hL, dataMsTie_hs hmt,
        fun _ => dataWinHU_js hV1 hV2 hsub (hW rfl), fun h => by cases h⟩
    ihave Hsr := Hss $$ %(hn o) Hn
    ihave Hdbf := dataDbFirstFU_js (c.toN g.R) g.toG blank jd cd jm (DirCl.split go!"snap" hm h2) J h (hn o) n Dd
      hV1 hsub $$ Hdbf
    ihave Hsnaps := dataSnapsWU_true (c.toN g.R) g.toG _ $$ Hsnaps
    ihave Hsnaps := dataSnapsWU_trueI (c.toN g.R) g.toG
      (DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o)))) $$ Hsnaps
    ihave Hauth := dataSnapAuthWU_trueE c img _ $$ Hauth
    ihave Hauth := dataSnapAuthWU_trueI c img (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) $$ Hauth
    imod Hback $$ %true %cd %(some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) %n %hp'
      Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdJSU
    iexists hm
    iframe Hdr Hvw Hq
    ipureintro; exact hmJ

/-- **The store lends its half of `(jm, .only [snap])` to the `mkdir` of `snap`** (`osNamesLendMk`), and the new
directory's half to its probe (`dataProbeLendSU`). At the commit of a `mkdir` of `J` the body's row enters the window
(`w := true`): `snap` naming `J` with its whole new claim (half the body's, half code's through `mkHalf`), the window's
`db` row fresh at the `mkdir`'s index (`dataDbFirstFU_mkS`), the unset pin's half split into the body's quarter and the
token's (`dataPinNoneU_split`), the snapshot map's authority kept by the body until the return
(`dataSnapAuthWU`), code's half of the row state into `dataLdJSU`; the crash facts by `mkNew`'s crash value. -/
theorem dataMkLendSU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (jd : Ino)
    (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) :
    dataStoreInvU (GF := GF) c img g γd ⊢ osNamesLendMk jm (.only [go!"snap"]) (1 : Qp).half go!"snap"
      (dataLdSU g jd cd jm h2 Dd Jv iv) (dataLdJSU g jd cd jm h2 Dd Jv iv) := by
  iintro #Hs
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hnone HLd
    iunfold dataLdSU at HLd
    icases HLd with (⟨Hdr, Hvw⟩ | %hdir)
    rotate_left
    · iexfalso; ipureintro
      obtain ⟨J, hJ⟩ := hdir
      rw [hnone] at hJ
      cases hJ
    iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
        ((jd, cd, (some (jm, DirCl.split go!"snap" h h2, none) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) ∗
      dataView g.toG (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
    rotate_left
    · iframe Hdr Hvw
    iintro !> ⟨Hdr, Hvw⟩
    unfold Fs.osAUncPre
    iintro Hnc
    imod dataFirstAccWU c img g γd Fs.osAuMask dataN_sub_osAuMaskU Jv iv
      ((jd, cd, (some (jm, DirCl.split go!"snap" h h2, none) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) $$ Hs Hnc Hvw Hdr with
      ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %w, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
    obtain ⟨hgone, hL, hmt, -, -, -, -, -⟩ := hp
    dsimp only at hgone hL hmt
    icases dataSubRowFU_notMade w (some (jm, DirCl.split go!"snap" h h2, none)) rfl $$ Hsr with ⟨%hw0, Hsr⟩
    subst hw0
    ihave Hsr := dataSubRowA_noneE false (1 : Qp).half (1 : Qp).half jm (DirCl.split go!"snap" h h2) $$ Hsr
    icases (DirCl.own_splitT jm _ go!"snap" h h2).1 $$ Hsr with ⟨Hm, He⟩
    have hp0 : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n a ∧
        dataLeftHA jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n blank ∧
        dataMsTie jd cd (some (jm, DirCl.split go!"snap" h h2, none)) ∧
        (false = true → dataWinHU jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n) ∧
        (false = false → DataSub.snapMade (some (jm, DirCl.split go!"snap" h h2, none)) = true →
          dataMkDur jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n) :=
      ⟨hgone, hL, hmt, (fun hf => by cases hf), fun _ hf => by cases hf⟩
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
    imodintro
    isplitl [Hm]
    · iexact Hm
    iframe Hnc
    isplit
    · -- abort: the body as it was
      iintro Hm
      imod Hmcl with -
      ihave Hsr := (DirCl.own_splitT jm _ go!"snap" h h2).2 $$ [Hm He]
      · iframe Hm He
      ihave Hsr := dataSubRowFU_falseN jm (DirCl.split go!"snap" h h2) $$ Hsr
      imod Hback $$ %false %cd %(some (jm, DirCl.split go!"snap" h h2, none)) %n %hp0 Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps
        Hauth with -
      imodintro
      try dsimp only
      iframe Hdr Hvw
    · iintro %o ⟨Ho, Hn⟩
      rcases o with _ | ⟨x, s, J⟩
      · -- nothing made: the body as it was, the token unchanged
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        imod Hmcl with -
        ihave Hsr := (DirCl.own_splitT jm _ go!"snap" h h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hsr := dataSubRowFU_falseN jm (DirCl.split go!"snap" h h2) $$ Hsr
        imod Hback $$ %false %cd %(some (jm, DirCl.split go!"snap" h h2, none)) %n %hp0 Hcdb Hsr Hcn Hdr2 Hdbf
          Hsnaps Hauth with -
        imodintro
        isplitl [Hdr Hvw]
        · iunfold dataLdSU
          ileft
          iframe Hdr Hvw
        · iempintro
      · -- `snap` made at `J`: the window, code's halves into `dataLdJSU`
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJc⟩
        obtain ⟨hJcur, hJnext, hJv⟩ := hJc
        icases (Fs.osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).2 $$ HJ with ⟨HJ1, HJ2⟩
        imod ghostVar_update_halves
          ((jd, cd, (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ)) : DataSub), Dd) :
            Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
        imod Hmcl with -
        have hp1 : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n a ∧
            dataLeftHA jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n blank ∧
            dataMsTie jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) ∧
            (true = true →
              dataWinHU jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n) ∧
            (true = false →
              DataSub.snapMade (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) = true →
              dataMkDur jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n) :=
          ⟨dataGoneTie_mkdirS jd jm J cd h h2 hJ n x s a hgone, dataLeftHA_mkdirS jd jm J cd h h2 hJ n x s blank hL hJv,
            dataMsTie_mkdirS jd jm J cd h h2 hJ x s hmt, fun _ => dataWinHU_mkdirS jd jm J cd h h2 hJ n x s blank hL hJv,
            fun hf => by cases hf⟩
        have hWK : dataWinKU jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n x :=
          dataWinKU_mkdirS jd jm J cd h (mkSnapH jm J s x h) h2 hJ n x blank hL
            (mkSnapH_prem jm J s x h).1 (mkSnapH_prem jm J s x h).2
        have hmcur : (mkSnapH jm J s x h).cur !! go!"snap" = some (.dir J) := by
          dsimp only [mkSnapH, NamesH.log]
          rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
          simp
        ihave Hcm := (DirCl.own_splitT jm _ go!"snap" (mkSnapH jm J s x h) h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hsr := dataSubRowFU_mkJ jm (DirCl.split go!"snap" (mkSnapH jm J s x h) h2) J hJ $$ [Hcm HJ1]
        · iframe Hcm HJ1
        ihave Hdbf := (dataDbFirstFU_falseE (c.toN g.R) g.toG blank jd cd
          (some (jm, DirCl.split go!"snap" h h2, none)) n Dd).1 $$ Hdbf
        imod dataDbFirstFU_mkS (c.toN g.R) g.toG blank jd cd jm (DirCl.split go!"snap" h h2)
          (DirCl.split go!"snap" (mkSnapH jm J s x h) h2) J hJ n x Dd hWK (fun K hK => hJv K hK _) $$ Hdbf with Hdbf
        ihave Hsnaps := (dataSnapsWU_false (c.toN g.R) g.toG _).1 $$ Hsnaps
        ihave Hsnaps := dataSnapsB_falseU (c.toN g.R) g.toG
          (m := DataSub.snapMade (some (jm, DirCl.split go!"snap" h h2, none))) rfl $$ Hsnaps
        icases dataPinNoneU_split g.γps $$ Hsnaps with ⟨Hq1, Hq2⟩
        ihave Hsnaps := dataSnapsWU_trueI (c.toN g.R) g.toG
          (DataSub.snapMade (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ)))) $$ Hq1
        ihave Hauth := (dataSnapAuthWU_false c img _).1 $$ Hauth
        ihave Hauth := dataSnapAuthU_none c img (some (jm, DirCl.split go!"snap" h h2, none)) rfl $$ Hauth
        ihave Hauth := dataSnapAuthWU_trueI c img
          (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) $$ Hauth
        imod Hback $$ %true %cd %(some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) %n %hp1
          Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
        imodintro
        isplitl []
        · iunfold dataLdSU
          iright
          ipureintro
          exact ⟨J, by simp [NamesH.log]⟩
        · iexists hJ
          iframe HJ2
          isplitl [Hdr Hvw Hq2]
          · iunfold dataLdJSU
            iexists (mkSnapH jm J s x h)
            iframe Hdr Hvw Hq2
            ipureintro; exact hmcur
          · ipureintro
            exact ⟨hJcur, hJnext⟩
  · iintro !> %J
    ihave H := dataProbeLendSU c img g γd jd cd jm h2 Dd Jv iv J $$ Hs
    iexact H

/-- (the return) **The unset pin's two halves set at `γk`**, for good. -/
theorem dataPinNone_setU (γp γk : GName) :
    ⊢ dataPinNone (GF := GF) GName γp -∗ dataPinNone GName γp ==∗ dataPin γp γk := by
  unfold dataPinNone dataPin
  iintro H1 H2
  imod dghostVar_update_halves (some γk) γp (none : Option GName) none $$ H1 H2 with ⟨H1, -⟩
  imod dghostVar_persist γp _ _ $$ H1 with H1
  iexact H1

/-- (the return) **The pin set at `γk` and registered** (the archive's `dataPinReg`): the registry's slot opened, its
unset half joined with the caller's (the window's two quarters), the pin set and the handle at `γk` stored in the
slot. -/
theorem dataPinRegU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName) (E : CoPset)
    (hE : ↑dataHN ⊆ E) :
    ⊢ inv dataHN (dataHBU c img g) -∗ dataPinNone GName g.γps -∗ snapHandleU c img g γk ={E}=∗
      dataPin g.γps γk := by
  iintro #Hinv Hn #Hh
  imod inv_acc hE $$ Hinv with ⟨Hb, Hcl⟩
  iunfold dataHBU at Hb
  icases Hb with ⟨Hps, Hr1, Hr2⟩
  iunfold pinSlot at Hps
  icases Hps with (>Hn2 | Hx)
  · imod dataPinNone_setU g.γps γk $$ Hn Hn2 with #Hp
    imod Hcl $$ [Hr1 Hr2] with -
    · inext
      iunfold dataHBU
      iframe Hr1 Hr2
      iunfold pinSlot
      iright
      iexists γk
      iframe Hp Hh
    imodintro
    iexact Hp
  · imod later_exists_except0 $$ Hx with ⟨%x, Hx⟩
    icases Hx with ⟨>Hp, -⟩
    unfold dataPin dataPinNone
    icases dghostVar_agree g.γps _ _ _ _ $$ Hp Hn with %hh
    cases hh

theorem dataStoreInvU_reg (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) :
    dataStoreInvU (GF := GF) c img g γd ⊢ inv dataHN (dataHBU c img g) := by
  iintro #Hs
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨-, #HH, -, -⟩
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, #Hr, -⟩
  iexact Hr

theorem dataSnapsWU_trueE (c : DataN) (g : DataG) (m : Bool) :
    dataSnapsWU (GF := GF) c g true m ⊢ dataPinQU g.γps := by
  simp only [dataSnapsWU, ↓reduceIte]; exact .rfl

/-- (the return) The images' row out of the window: the pin set at the token's name, and the token. -/
theorem dataSnapsWU_set (c : DataN) (g : DataG) (γk : GName) {m : Bool} (hm : m = true) :
    dataPin (GF := GF) g.γps γk ∗ token γk ⊢ dataSnapsWU c g false m := by
  subst hm
  simp only [dataSnapsWU, dataSnapsB, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨Hp, Ht⟩
  iexists γk
  iframe Hp Ht

theorem dataSnapAuthWU_made (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub)
    (h : DataSub.snapMade ms = true) : ⊢ dataSnapAuthWU (GF := GF) c img false ms := by
  unfold dataSnapAuthWU dataSnapAuthU; simp only [Bool.false_eq_true, ↓reduceIte, h]; ipureintro; trivial

theorem dataHN_sub_noDataU : (↑dataHN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN :=
  fun x hx => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_dataHN x ⟨hn, hx⟩⟩

/-- (window, the return) **`bootstrapSnapshot`'s return, at the store** (the archive's `dataReturnS` over the new
store, `bootstrap.go:69` after `TouchDirAll(SnapDir)`'s parent sync, `client/pkg/fileutil/fileutil.go:57-62`): the
store opened at code's token `dataLdJSU` (the window forced by its quarter of the unset pin, `dataSnapsWU_q`),
`member`'s `snap` claim agreed with code's (`hm'`); the two halves of the snapshot directory's whole claim joined and
carved (`snapDir_carveDb`: `db`'s claim kept, halved between the body and code); the snapshot directory's invariant
allocated from the body's map authority at `img`/`snapRmM g.γrm` (`snapDir_init`), the two quarters of the unset pin
joined, the pin set at the invariant's token and registered (`dataPinRegU`); the body closed at `w := false`, the
row's `js` history `db`'s restriction, at the call's commit bound `n` (past every entry of `jd`'s and `jm`'s claims and
every non-`.touch` writer of `js`). Code gets back the view, `snap`'s claim, the pin, the open handle, its half of the
row state, its half of `db`'s claim and the ticket for defragmentation. -/
theorem dataReturnSU_ticket [FsNoErrAll] (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (jd : Ino) (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv js : Ino) (hs hm' : NamesH) (n : Nat)
    (q qp qc : Qp) (hd : DirFits c.dd)
    (hcd : ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hh2 : ∀ y e E, (y, e, E) ∈ h2.ents → y < n)
    (hhm : ∀ y e E, (y, e, E) ∈ hm'.ents → y < n)
    (hw : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n)
    (hcur : ∀ b, b ≠ go!"db" → hs.cur !! b = none) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ osInv -∗ osCommitLb n -∗
      dataLdJSU g jd cd jm h2 Dd Jv iv js hs -∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs -∗
      osNames jm (.only [go!"snap"]) (DFrac.own q) hm' -∗
      osPathS g.R (config.snapDirOf c.dd) (DFrac.own qp) js -∗
      osCallPerm (callKey g.R (config.snapDirOf c.dd)) qc ={⊤}=∗
      tmpCell hG.goose_localGS (config.snapDirOf c.dd) ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (DataPh.first, Jv, iv) ∗
      osNames jm (.only [go!"snap"]) (DFrac.own q) hm' ∗
      ∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk ∗
        snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, DirCl.split go!"snap" hm' h2,
          some (js, hs.restrict js (.only [go!"db"]))) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (hs.restrict js (.only [go!"db"])) := by
  iintro #Hs Hnc #Hinv #Hlb HLd Hjs Hm Hp Hc
  ihave #Hsi := dataStoreInvU_si c img g γd $$ Hs
  ihave #Hreg := dataStoreInvU_reg c img g γd $$ Hs
  iunfold dataLdJSU at HLd
  icases HLd with ⟨%hm, Hdr, Hvw, %hmJ, Hq⟩
  imod dataFirstAccWU c img g γd ⊤ CoPset.subseteq_top Jv iv
    ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (js, hs)) : DataSub), Dd) :
      Ino × DirCl × DataSub × backend.Data) $$ Hs Hnc Hvw Hdr with
    ⟨Hnc, Hvw, Hdr, %blank, %nb, %a, %w, %hp, Hcdb, Hsr, -, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  obtain ⟨hgone, hL, hmt, -, -, -, -, -⟩ := hp
  dsimp only at hgone hL hmt
  icases dataSnapsWU_q (c.toN g.R) g.toG w
    (m := DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (js, hs)))) rfl $$ Hq Hsnaps
    with ⟨%hw1, Hq, Hsnaps⟩
  subst hw1
  -- the body's claims: `member`'s `snap` agreed with code's, half of `js`'s whole claim
  icases dataSubRowFU_ret jm (DirCl.split go!"snap" hm h2) js hs (hs.restrict js (.only [go!"db"])) $$ Hsr
    with ⟨Hcm, Hjsb, Hsr⟩
  icases (DirCl.own_splitT jm _ go!"snap" hm h2).1 $$ Hcm with ⟨Hm1, Hm2⟩
  icases Fs.osNames_agree jm (.only [go!"snap"]) _ _ hm' hm $$ Hm Hm1 with %he
  subst he
  ihave Hcm := (DirCl.own_splitT jm _ go!"snap" hm' h2).2 $$ [Hm1 Hm2]
  · iframe Hm1 Hm2
  -- the snapshot directory's whole claim, carved
  have hsN := (Fs.osNames_frac (GF := GF) js (.except []) (1 : Qp).half (1 : Qp).half hs).2
  rw [Qp.half_add_half] at hsN
  ihave Hj := hsN $$ [Hjs Hjsb]
  · iframe Hjs Hjsb
  imod snapDir_carveDb g.R c.dd js qp qc hs n ((⊤ : CoPset) \ ↑dataN) osShN_sub_noDataT hd hcur hw
    $$ Hinv Hsi Hlb Hp Hc Hj with ⟨Hdb, Hfree, Hown⟩
  have hdN := (Fs.osNames_frac (GF := GF) js (.only [go!"db"]) (1 : Qp).half (1 : Qp).half
    (hs.restrict js (.only [go!"db"]))).1
  rw [Qp.half_add_half] at hdN
  icases hdN $$ Hdb with ⟨Hdb1, Hdb2⟩
  -- the invariant allocated from the body's map authority, the pin set and registered
  ihave Hauth := dataSnapAuthWU_trueE c img _ $$ Hauth
  -- (row 6b-2, 2026-12-19) the carve: the defragmentation names into an active crash home, its reader into the row
  imod (snap.snapDirOwn_carve (config.snapDirOf c.dd) ((⊤ : CoPset) \ ↑dataN) osShN_sub_noDataT) $$ Hown
    with ⟨Hown, HdfT⟩
  imod (defragTmpOwn_cell (G := hG.goose_globalGS) hG.goose_localGS
    (config.snapDirOf c.dd) inferInstance ((⊤ : CoPset) \ ↑dataN)) $$ HdfT with ⟨#Hacc, Htmp⟩
  imod snapDir_init (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ((⊤ : CoPset) \ ↑dataN)
    $$ Hown Hfree Hauth with ⟨Hkeep, #HinvH, Hall⟩
  -- a crash-mode member's directory is kept open for good (`snapDirInvL`)
  imod snapDirAll_kept c.γsd ((⊤ : CoPset) \ ↑dataN) $$ Hall with #Hkpt
  ihave #HinvH : snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) $$ []
  · iunfold snapDirInvL; iframe HinvH Hkpt
  iunfold snapDirKeep at Hkeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hi, Htok⟩
  ihave Hsnaps := dataSnapsWU_trueE (c.toN g.R) g.toG _ $$ Hsnaps
  ihave Hn := dataPinQU_join g.γps $$ [Hq Hsnaps]
  · iframe Hq Hsnaps
  imod dataPinRegU c img g γk ((⊤ : CoPset) \ ↑dataN) dataHN_sub_noDataU $$ Hreg Hn [] with #Hpin
  · iunfold snapHandleU; iexists γl, γh; iframe Hi; iintro !> -; iexact Hacc
  -- the body closed out of the window
  have hwdb : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n :=
    fun y e E hy hwr => hw (y, e, E) hy go!"db" (by decide) hwr
  have hcm : ∀ c ∈ (DirCl.split go!"snap" hm' h2).hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n := by
    intro c hc y e E he
    simp only [DirCl.hs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hhm y e E he
    · exact hh2 y e E he
  imod ghostVar_update_halves ((jd, cd, (some (jm, DirCl.split go!"snap" hm' h2,
      some (js, hs.restrict js (.only [go!"db"]))) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
    g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  ihave Hsr := Hsr $$ Hcm Hdb1
  ihave Hdbf := dataDbFirstFU_ret (c.toN g.R) g.toG blank jd cd jm (DirCl.split go!"snap" hm' h2) js hs nb n Dd hwdb
    $$ Hdbf
  ihave Hsnaps := dataSnapsWU_set (c.toN g.R) g.toG γk (m := DataSub.snapMade
      (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"]))))) rfl $$ [Htok]
  · iframe Hpin Htok
  ihave Hauth : dataSnapAuthWU (GF := GF) c img false
      (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) $$ []
  · iapply dataSnapAuthWU_made c img _ rfl
  have hp' : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"]))))
        n a ∧
      dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) n blank ∧
      dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) ∧
      (false = true → dataWinHU jd cd
        (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) n) ∧
      (false = false → DataSub.snapMade
        (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) = true →
        dataMkDur jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) n) :=
    ⟨dataGoneTie_ret hcd hcm hwdb hgone, dataLeftHA_ret hcd hcm hwdb hL, dataMsTie_hs hmt, (fun h => by cases h),
      fun _ _ => dataMkDur_ret hcd hcm (dataMsTie_hs hmt)⟩
  imod Hback $$ %false %cd
    %(some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"]))))
    %n %hp' Hcdb Hsr Hlb Hdr2 Hdbf Hsnaps Hauth with -
  imodintro
  iframe Htmp Hnc Hvw Hm
  iexists γk
  iframe Hpin HinvH Hdr Hdb2
  iunfold snapHandleU; iexists γl, γh; iframe Hi; iintro !> -; iexact Hacc

/-- Projection for a first start without a defragmentation cell. -/
theorem dataReturnSU [FsNoErrAll] (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (jd : Ino) (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv js : Ino) (hs hm' : NamesH) (n : Nat)
    (q qp qc : Qp) (hd : DirFits c.dd)
    (hcd : ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hh2 : ∀ y e E, (y, e, E) ∈ h2.ents → y < n)
    (hhm : ∀ y e E, (y, e, E) ∈ hm'.ents → y < n)
    (hw : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n)
    (hcur : ∀ b, b ≠ go!"db" → hs.cur !! b = none) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ osInv -∗ osCommitLb n -∗
      dataLdJSU g jd cd jm h2 Dd Jv iv js hs -∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs -∗
      osNames jm (.only [go!"snap"]) (DFrac.own q) hm' -∗
      osPathS g.R (config.snapDirOf c.dd) (DFrac.own qp) js -∗
      osCallPerm (callKey g.R (config.snapDirOf c.dd)) qc ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (DataPh.first, Jv, iv) ∗
      osNames jm (.only [go!"snap"]) (DFrac.own q) hm' ∗
      ∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk ∗
        snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, DirCl.split go!"snap" hm' h2,
          some (js, hs.restrict js (.only [go!"db"]))) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (hs.restrict js (.only [go!"db"])) := by
  iintro Hs Hnc Hinv Hlb HLd Hjs Hm Hp Hc
  imod dataReturnSU_ticket c img g γd jd cd jm h2 Dd Jv iv js hs hm' n q qp qc hd hcd hh2 hhm hw hcur
    $$ Hs Hnc Hinv Hlb HLd Hjs Hm Hp Hc with ⟨-, Hrest⟩
  imodintro
  iexact Hrest

end iris

end Skel
end etcd_dist
end EtcdGrove
end Perennial
