/- Lean-first (no Rocq counterpart).

**The born store's probe window: `TouchDirAll`'s probe on a spine level of the `rest` arm** (Data/K1 lead 19; I-F, I-B;
ledger 2026-12-12 "the born store's probe window"). `fileutil.go:36-45` (`IsDirWriteable`, called by `TouchDirAll`,
`bootstrap.go:63-68`) writes and removes `.touch` in the probed directory. The window is a value of the `rest` arm's
one formula (`BornPh.rest v p`, `restCB … p`), synced with code through the view, as `removeBackendDurably`'s
(`DataBornRemove.lean`). On one level (`lvlRow … w`):

* lend (`lvlRow_probeLend`): the level keeps half its claim; code takes the other half and the probe leftover
  (`tmpEnt`);
* a step (`lvlRow_probeFocus`): the level's half at code's claim `h` comes back at any `h'` one probe step away
  (`touchOk`), the level's pure facts kept (`probeSettled_step`, `lvlNames_step`);
* close (`lvlRow_probeClose`): code's half and leftover back, the level whole.

A crash with the window open crosses with the level's half claim (`restDBwP_crash`, any window).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapPure
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestWCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section pure
variable [GooseExts]

/-- A probe step keeps the claim settled but for its probe name (`touchOk`: only `.touch` written, a file or
nothing; Data/K1 lead 17). -/
theorem probeSettled_step {j : Ino} {h h' : NamesH} (hok : touchOk j h h') (hs : probeSettled j h) :
    probeSettled j h' := by
  obtain ⟨hv1, hv2, -⟩ := jsStep_val hok
  have hcur : ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b := by
    intro b hb
    rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, hc, -⟩
    · subst hh; rfl
    · subst hh; exact hc b (fun hw => hb (hwr b hw))
  intro K
  refine ⟨fun b hb => by rw [hv1 K b hb, (hs K).1 b hb, hcur b hb], ?_⟩
  rcases hv2 K with e | e
  · have := (hs K).2
    unfold touchP at this ⊢
    rw [e]; exact this
  · exact e

/-- A probe step keeps a spine level's pure facts (`lvlRow`'s: settled but for `.touch`, only `.touch` and the child
ever named, the child absent at `none`). -/
theorem lvlFacts_step {j : Ino} {h h' : NamesH} {child : GoString} {o : Option (Ino × NamesH)}
    (hct : child ≠ go!".touch") (hok : touchOk j h h')
    {top : Bool} (hf : lvlOwnP j h child top ∧ (o = none → h.cur !! child = none)) :
    lvlOwnP j h' child top ∧ (o = none → h'.cur !! child = none) := by
  obtain ⟨hv1, -, -⟩ := jsStep_val hok
  have hcur : ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b := by
    intro b hb
    rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, hc, -⟩
    · subst hh; rfl
    · subst hh; exact hc b (fun hw => hb (hwr b hw))
  refine ⟨?_, fun ho => by rw [hcur child hct]; exact hf.2 ho⟩
  cases top
  · trivial
  obtain ⟨hs, hn⟩ := hf.1
  refine ⟨probeSettled_step hok hs, fun K b hb => ?_⟩
  by_cases hbt : b = go!".touch"
  · subst hbt; simp
  · rw [hv1 K b hbt] at hb; exact hn K b hb

/-- (I-F) **A probe step keeps a level's facts at each crash** (`probeSettled_step`, per `K`). -/
theorem lvlFactK_step {j : Ino} {h h' : NamesH} {child : GoString} {K : Nat → Prop} (hok : touchOk j h h')
    (hf : lvlFactK j h child K) : lvlFactK j h' child K := by
  obtain ⟨hv1, hv2, -⟩ := jsStep_val hok
  have hcur : ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b := by
    intro b hb
    rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, hc, -⟩
    · subst hh; rfl
    · subst hh; exact hc b (fun hw => hb (hwr b hw))
  refine ⟨fun b hb => by rw [hv1 K b hb, hf.1 b hb, hcur b hb], ?_, fun b hb => ?_⟩
  · rcases hv2 K with e | e
    · have := hf.2.1
      unfold touchP at this ⊢
      rw [e]; exact this
    · exact e
  · by_cases hbt : b = go!".touch"
    · subst hbt; simp
    · rw [hv1 K b hbt] at hb; exact hf.2.2 b hb

end pure

section level
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The probe leftover as the probe's `tmpEnt`. -/
theorem touchLeft_tmpB (L : GooseLocalGS GF) (h : NamesH) :
    touchLeft (hG := ⟨G, Robust.atCtxD L⟩) h ⊢
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, Hf⟩)
  · rw [h0]; simp only [WalFs.tmpEnt]; iempintro
  · rw [hi]; simp only [WalFs.tmpEnt]; iexact Hf

/-- The probe's `tmpEnt` as the probe leftover. -/
theorem tmp_touchLeftB (L : GooseLocalGS GF) (h : NamesH) :
    WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ⊢
      touchLeft (hG := ⟨G, Robust.atCtxD L⟩) h := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold touchLeft
  cases hc : h.cur !! go!".touch" with
  | none => simp only [WalFs.tmpEnt]; iintro -; ileft; ipureintro; trivial
  | some nd =>
    cases nd with
    | file i => simp only [WalFs.tmpEnt]; iintro H; iright; iexists i; iframe H; ipureintro; rfl
    | dir J => simp only [WalFs.tmpEnt]; iintro H; iexfalso; iexact H

/-- **Lend** (the window opened on the level): the level keeps half its claim; code takes the other half and the
probe leftover. -/
theorem lvlRow_probeLend (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child o false false top gc kq ⊢ lvlRow L j h child o true false top gc kq ∗
      osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold lvlRow at H
  icases H with ⟨%hp, Hn, Ht, Ho⟩
  icases (osNames_halvesB L j _ h).1 $$ Hn with ⟨H1, H2⟩
  ihave Ht := touchLeft_tmpB L h $$ Ht
  iframe H2 Ht
  iunfold lvlRow
  isplitr; · ipureintro; exact hp
  isplitl [H1]; · iexact H1
  isplitr; · isimp only [lvlTouch]; iempintro
  iexact Ho

/-- **A probe step** on the level: its half at code's claim `h` comes back at any claim `h'` one probe step away. -/
theorem lvlRow_probeFocus (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) {top : Bool} {gc : Option GoString} {kq : Option Qp} (hct : child ≠ go!".touch") :
    lvlRow L j h child o true false top gc kq ⊢
      osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk j h h'⌝ -∗
        osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h' -∗
        lvlRow L j h' child o true false top gc kq := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold lvlRow at H
  icases H with ⟨%hp, Hn, -, Ho⟩
  iframe Hn
  iintro %h' %hok Hn'
  iunfold lvlRow
  isplitr; · ipureintro; exact lvlFacts_step hct hok hp
  isplitl [Hn']; · iexact Hn'
  isplitr; · isimp only [lvlTouch]; iempintro
  iexact Ho

/-- **Close** (the window closed on the level): code's half and leftover back, the level whole. -/
theorem lvlRow_probeClose (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child o true false top gc kq ∗
      osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ⊢ lvlRow L j h child o false false top gc kq := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, H2, Ht⟩
  iunfold lvlRow at H
  icases H with ⟨%hp, H1, -, Ho⟩
  ihave Hn := (osNames_halvesB L j _ h).2 $$ [H1 H2]
  · iframe H1 H2
  ihave Ht := tmp_touchLeftB L h $$ Ht
  iunfold lvlRow
  isplitr; · ipureintro; exact hp
  isplitl [Hn]; · iexact Hn
  isplitl [Ht]; · isimp only [lvlTouch]; iexact Ht
  iexact Ho

end level

/-! ## The window on the whole rest arm (`restCB`): lend, step, close, with the call permission's fraction -/

section pure2
variable [GooseExts]

/-- (I-F; Data/K1 lead 20) **The probed level's name set**: a spine level's claim is all its names but its child's
when the child exists (`lvlRow`'s `.except (o.toList.map …)`), by the window's child bit. -/
@[reducible] def probeN (child : GoString) (b : Bool) : NameSet := .except (if b then [child] else [])

theorem probeN_of (child : GoString) (o : Option (Ino × NamesH)) :
    NameSet.except (o.toList.map fun _ => child) = probeN child o.isSome := by
  cases o <;> rfl

theorem probeN_touch (child : GoString) (b : Bool) (hct : child ≠ go!".touch") :
    (probeN child b).Mem go!".touch" := by
  cases b <;> simp [probeN, NameSet.Mem]
  exact fun h => hct h.symm

@[simp] theorem probeAt_ff {y : NamesH × Qp × Ino × Bool} : probeAt (some (false, y)) false = true := rfl
@[simp] theorem probeAt_ft {y : NamesH × Qp × Ino × Bool} : probeAt (some (false, y)) true = false := rfl
@[simp] theorem probeAt_tt {y : NamesH × Qp × Ino × Bool} : probeAt (some (true, y)) true = true := rfl
@[simp] theorem probeAt_tf {y : NamesH × Qp × Ino × Bool} : probeAt (some (true, y)) false = false := rfl

end pure2

section restLevel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `lvlRow_probeLend` at the window's name set. -/
theorem lvlRow_probeLendN (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child o false false top gc kq ⊢ lvlRow L j h child o true false top gc kq ∗
      osNames (L := Robust.atCtxD L) j (probeN child o.isSome) (DFrac.own (1 : Qp).half) h ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") := by
  have := lvlRow_probeLend L j h child o (top := top) (gc := gc) (kq := kq); rwa [probeN_of] at this

/-- `lvlRow_probeFocus` at the window's name set. -/
theorem lvlRow_probeFocusN (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) {top : Bool} {gc : Option GoString} {kq : Option Qp} (hct : child ≠ go!".touch") :
    lvlRow L j h child o true false top gc kq ⊢
      osNames (L := Robust.atCtxD L) j (probeN child o.isSome) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk j h h'⌝ -∗
        osNames (L := Robust.atCtxD L) j (probeN child o.isSome) (DFrac.own (1 : Qp).half) h' -∗
        lvlRow L j h' child o true false top gc kq := by
  have := lvlRow_probeFocus L j h child o hct (top := top) (gc := gc) (kq := kq); rwa [probeN_of] at this

/-- `lvlRow_probeClose` at the window's name set. -/
theorem lvlRow_probeCloseN (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child o true false top gc kq ∗
      osNames (L := Robust.atCtxD L) j (probeN child o.isSome) (DFrac.own (1 : Qp).half) h ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ⊢ lvlRow L j h child o false false top gc kq := by
  have := lvlRow_probeClose L j h child o (top := top) (gc := gc) (kq := kq); rwa [probeN_of] at this

/-- A level row, at any window bit, depends on its child only through the child's directory. -/
theorem lvlRow_some_fstW (L : GooseLocalGS GF) (j : Ino) (h0 : NamesH) (child : GoString) (x : Ino × NamesH)
    (y : NamesH) (w : Bool) {top : Bool} :
    lvlRow L j h0 child (some x) w false top ⊢ lvlRow L j h0 child (some (x.1, y)) w false top := by
  unfold lvlRow
  simp only [lvlOff, lvlLink, linkCopy, linkKeep, orow_some, orow_none, Option.toList_some, List.map_cons,
    List.map_nil]
  iintro ⟨%hp, Hn, Ht, Hs⟩
  iframe Hn Ht Hs
  ipureintro; exact ⟨hp.1, fun h => by cases h⟩

/-- (Data/K1 lead 27, addendum 4) **A probe step on the child level, at the level above**: the link's facts of the
child (`linkCopy`) step with it (`lvlFactK_step`). -/
theorem lvlRow_some_step (L : GooseLocalGS GF) (j : Ino) (h0 : NamesH) (child : GoString) (x : Ino × NamesH)
    (y : NamesH) (hok : touchOk x.1 x.2 y) (w : Bool) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h0 child (some x) w false top gc kq ⊢ lvlRow L j h0 child (some (x.1, y)) w false top gc kq := by
  unfold lvlRow
  simp only [lvlOff, lvlLink, linkKeep, orow_some, Option.toList_some, List.map_cons, List.map_nil]
  iintro ⟨%hp, Hn, Ht, Hs, Hc, Hk⟩
  iframe Hn Ht Hs Hk
  isplitr; · ipureintro; exact ⟨hp.1, fun h => by cases h⟩
  rcases gc with _ | g
  · simp only [linkCopy]; iempintro
  simp only [linkCopy]
  icases Hc with ⟨%hl, %hf, Hc⟩
  iexists hl
  iframe Hc
  ipureintro
  intro g' x' e1 e2 K hK
  cases e1; cases e2
  exact lvlFactK_step hok (hf g x rfl rfl K hK)

/-- (Data/K1 lead 28, addendum 4) **A probe step on the child level, at the level above with its link pending** (the
`mkdir` window): the pending claim's facts of the child (`linkFacts`) step with it (`lvlFactK_step`); the pending link
names only the child's directory, which the step keeps. -/
theorem lvlRow_some_stepP (L : GooseLocalGS GF) (j : Ino) (h0 : NamesH) (child : GoString) (x : Ino × NamesH)
    (y : NamesH) (hok : touchOk x.1 x.2 y) (w : Bool) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h0 child (some x) w true top gc kq ⊢ lvlRow L j h0 child (some (x.1, y)) w true top gc kq := by
  rw [lvlRow_pend, lvlRow_pend]
  iintro ⟨%hp, Hn, Ht, %h1, %hl, H1⟩
  iframe Hn Ht
  isplitr; · ipureintro; exact ⟨hp.1, fun h => by cases h⟩
  iexists h1
  iframe H1
  ipureintro
  refine ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2⟩, fun g' x' e1 e2 K hK => ?_⟩
  cases e2
  exact lvlFactK_step hok (hl.2 g' x e1 rfl K hK)

/-- A probe step on the child level, at the level above, its link durable or pending. -/
theorem lvlRow_some_stepK (L : GooseLocalGS GF) (j : Ino) (h0 : NamesH) (child : GoString) (x : Ino × NamesH)
    (y : NamesH) (hok : touchOk x.1 x.2 y) (w pk : Bool) {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h0 child (some x) w pk top gc kq ⊢ lvlRow L j h0 child (some (x.1, y)) w pk top gc kq := by
  cases pk
  · exact lvlRow_some_step L j h0 child x y hok w (kq := kq)
  · exact lvlRow_some_stepP L j h0 child x y hok w (kq := kq)

/-- A level row at an equal window bit (`probeAt` reduced). -/
theorem lvlRow_w (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (o : Option (Ino × NamesH))
    (w w' : Bool) (e : w = w') {pk top : Bool} {gc : Option GoString} :
    lvlRow L j h child o w pk top gc kq ⊢ lvlRow L j h child o w' pk top gc kq := by
  subst e; exact .rfl

/-- The member level's row at an equal window bit. -/
theorem orowLvl_w (L : GooseLocalGS GF) (om os : Option (Ino × NamesH)) (child : GoString) (w w' : Bool)
    (e : w = w') {pk top : Bool} :
    orow om (fun m => lvlRow L m.1 m.2 child os w pk top) iprop(emp) ⊢
      orow om (fun m => lvlRow L m.1 m.2 child os w' pk top) iprop(emp) := by
  subst e; exact .rfl

/-- A path's roots are well formed. -/
theorem osPathS_rootsOkB (L : GooseLocalGS GF) (R : Roots) (p : GoString) (dq : DFrac) (j : Ino) :
    osPathS (L := Robust.atCtxD L) R p dq j ⊢ osPathS (L := Robust.atCtxD L) R p dq j ∗ ⌜RootsOk R⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  isplitl [Hs]
  · iexists r, j0, cs; iframe Hs; ipureintro; exact h
  ipureintro; exact h.1

/-- A root's path at `DFrac.discard`. -/
theorem rootPathB (L : GooseLocalGS GF) (R : Roots) (dd : GoString) (jd : Ino) (hR : RootsOk R)
    (hr : (dd, jd) ∈ R) : ⊢ osPathS (L := Robust.atCtxD L) R dd DFrac.discard jd := by
  unfold osPathS
  iexists dd, jd, []
  rw [osSpine_nil (L := Robust.atCtxD L)]
  ipureintro
  exact ⟨⟨hR, hr, by simp, by simp [joinPath]⟩, rfl⟩

/-- The data root's rights without a snapshot directory, the window opened: half the root's call permission lent. -/
theorem dataRootCBw_lendN (c : DataNU) (L : GooseLocalGS GF) (R : Roots) :
    dataRootCBw c L R none none ⊢ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) (1 : Qp).half ∗
      dataRootCBw c L R none (some (1 : Qp).half) ∗ ⌜RootsOk R⌝ := by
  iintro H
  iunfold dataRootCBw at H
  icases H with ⟨%jd, Hp, Hc⟩
  icases osPathS_rootsOkB L R c.dd _ jd $$ Hp with ⟨Hp, %hR⟩
  isimp only [orow_none, rootPermW] at Hc
  icases (osCallPerm_halves (L := Robust.atCtxD L) (callKey R c.dd) 1).1 $$ Hc with ⟨H1, H2⟩
  iframe H1
  isplitl [Hp H2]
  · iunfold dataRootCBw
    iexists jd; iframe Hp
    isimp only [orow_none, rootPermW]
    iright
    iexists (1 : Qp).half; iframe H2; ipureintro; exact Qp.half_add_half 1
  ipureintro; exact hR

/-- A whole path in two halves. -/
theorem osPathS_halvesP (L : GooseLocalGS GF) (R : Roots) (p : GoString) (j : Ino) :
    osPathS (L := Robust.atCtxD L) R p (DFrac.own 1) j ⊣⊢
      osPathS (L := Robust.atCtxD L) R p (DFrac.own (1 : Qp).half) j ∗
        osPathS (L := Robust.atCtxD L) R p (DFrac.own (1 : Qp).half) j := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact osPathS_frac (L := Robust.atCtxD L) R p _ _ j

/-- (Data/K1 lead 25, ledger "the mkdir window") The data root's rights without a snapshot directory, the member
link's window opened: the root's whole call permission and half its path lent (`TouchDirAll`'s `.absent`). -/
theorem dataRootCBw_lendAll (c : DataNU) (L : GooseLocalGS GF) (R : Roots) :
    dataRootCBw c L R none none ⊢ ∃ jd : Ino, osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) 1 ∗
      osPathS (L := Robust.atCtxD L) R c.dd (DFrac.own (1 : Qp).half) jd ∗
      dataRootCBw c L R none (some 1) true ∗ ⌜RootsOk R⌝ := by
  iintro H
  iunfold dataRootCBw at H
  icases H with ⟨%jd, Hp, Hc⟩
  icases osPathS_rootsOkB L R c.dd _ jd $$ Hp with ⟨Hp, %hR⟩
  isimp only [orow_none, rootPermW] at Hc
  icases (osPathS_halvesP L R c.dd jd).1 $$ Hp with ⟨Hp1, Hp2⟩
  iexists jd
  iframe Hc Hp1
  isplitl [Hp2]
  · iunfold dataRootCBw
    iexists jd; iframe Hp2
    isimp only [orow_none, rootPermW]
    ileft; ipureintro; first | rfl | trivial
  ipureintro; exact hR

/-- The data root's rights without a snapshot directory, the window closed: the lent fraction back, the permission
whole. -/
theorem dataRootCBw_closeN (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (q : Qp) :
    dataRootCBw c L R none (some q) ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ⊢
      dataRootCBw c L R none none := by
  iintro ⟨H, Hq⟩
  iunfold dataRootCBw at H
  icases H with ⟨%jd, Hp, Hc⟩
  isimp only [orow_none, rootPermW] at Hc
  icases Hc with (%hq1 | ⟨%qs, %hqs, Hc⟩)
  · subst hq1
    iunfold dataRootCBw
    iexists jd; iframe Hp
    isimp only [orow_none, rootPermW]
    iexact Hq
  ihave Hc := (osCallPerm_split (L := Robust.atCtxD L) (callKey R c.dd) qs q).2 $$ [Hc Hq]
  · iframe Hc Hq
  rw [hqs]
  iunfold dataRootCBw
  iexists jd; iframe Hp
  isimp only [orow_none, rootPermW]
  iexact Hc

/-- With a snapshot directory, the data root's rights do not read the window's fraction. -/
theorem dataRootCBw_someQ (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (s : Ino × NamesH) (q q' : Option Qp) :
    dataRootCBw c L R (some s) q ⊢ dataRootCBw c L R (some s) q' := by
  unfold dataRootCBw
  simp only [orow_some]
  exact .rfl

/-- The snapshot directory's call permission, the window opened: half of it lent, at the data root's key. -/
theorem snapCallCB_lend (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (jd : Ino) (hr : (c.dd, jd) ∈ R) :
    snapCallCB L (c.toN R) ⊢ ∃ q : Qp, osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗ snapCallCB L (c.toN R) ∗
      ⌜RootsOk R⌝ := by
  iintro H
  iunfold snapCallCB at H
  icases H with ⟨%hsc, %qc, Hc⟩
  have hR : RootsOk R := by simpa [DataNU.toN_R] using hsc.1
  have hcl := cleanAbsPath_of_rootFormB ((hR.2.2 _ hr).1)
  have hck := callKey_snapDirOfU R c.dd jd hR hr hcl
  icases (osCallPerm_halves (L := Robust.atCtxD L) _ qc).1 $$ Hc with ⟨H1, H2⟩
  iexists qc.half
  isplitl [H1]
  · iapply osCallPerm_congr (L := Robust.atCtxD L) qc.half
      (show callKey (c.toN R).R (config.snapDirOf (c.toN R).dd) = callKey R c.dd from hck) $$ H1
  isplitl [H2]
  · iunfold snapCallCB
    isplitr; · ipureintro; exact hsc
    iexists qc.half; iexact H2
  ipureintro; exact hR

/-- The snapshot directory's call permission, the window closed: the lent fraction back. -/
theorem snapCallCB_close (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (jd : Ino) (hr : (c.dd, jd) ∈ R) (q : Qp) :
    snapCallCB L (c.toN R) ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ⊢ snapCallCB L (c.toN R) := by
  iintro ⟨H, Hq⟩
  iunfold snapCallCB at H
  icases H with ⟨%hsc, %qc, Hc⟩
  have hR : RootsOk R := by simpa [DataNU.toN_R] using hsc.1
  have hcl := cleanAbsPath_of_rootFormB ((hR.2.2 _ hr).1)
  have hck := callKey_snapDirOfU R c.dd jd hR hr hcl
  ihave Hq := osCallPerm_congr (L := Robust.atCtxD L) q
    (show callKey R c.dd = callKey (c.toN R).R (config.snapDirOf (c.toN R).dd) from hck.symm) $$ Hq
  ihave Hc := (osCallPerm_split (L := Robust.atCtxD L) _ qc q).2 $$ [Hc Hq]
  · iframe Hc Hq
  iunfold snapCallCB
  isplitr; · ipureintro; exact hsc
  iexists qc + q; iexact Hc

/-- **T1 on the data directory** (the window `none → some (false, hd, q, jd, b)`; `bootstrap.go:63`'s probe): the data
level keeps half its claim (`lvlRow_probeLend`); code takes the other half with the probe leftover, a fraction `q` of
the call permission at the data root's key (half the root's, or half the snapshot directory's: the same key), the
root's path, and the pin of the roots. -/
theorem restCB_probeLendD (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d ⊢
      ∃ (R : Roots) (jd : Ino) (hd : NamesH) (b : Bool) (q : Qp), ⌜(c.dd, jd) ∈ R⌝ ∗ Robust.dataPin γR R ∗
        osPathS (L := Robust.atCtxD L) R c.dd DFrac.discard jd ∗
        osNames (L := Robust.atCtxD L) jd (probeN go!"member" b) (DFrac.own (1 : Qp).half) hd ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (hd.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗
        restCB c eqD o W Rm L γR γM d (some (false, hd, q, jd, b)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  icases lvlRow_probeLendN L jd hd go!"member" om $$ Hl0 with ⟨Hl0, Hh, Ht⟩
  have hagree : probeAgree (some (false, hd, (1 : Qp).half, jd, om.isSome)) jd hd om os := by
    refine ⟨fun x hx => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases hx; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
  rcases os with _ | s
  · icases dataRootCBw_lendN c L R $$ Hroot with ⟨Hq, Hroot, %hR⟩
    iexists R, jd, hd, om.isSome, (1 : Qp).half
    isplitr; · ipureintro; exact hf.1
    iframe HpR Hh Ht Hq
    isplitr; · iapply rootPathB L R c.dd jd hR hf.1
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, none, M, E
    isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hagree⟩
    iframe HpR HpM Hos Hroot
    isplitl [Hl0]
    · iapply lvlRow_w L jd hd go!"member" om true
        (probeAt (some (false, hd, (1 : Qp).half, jd, om.isSome)) false) rfl $$ Hl0
    iapply orowLvl_w L om none go!"snap" (probeAt none true)
      (probeAt (some (false, hd, (1 : Qp).half, jd, om.isSome)) true) rfl $$ Hl1
  · isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    icases snapCallCB_lend c L R jd hf.1 $$ Hsc with ⟨%q, Hq, Hsc, %hR⟩
    iexists R, jd, hd, om.isSome, q
    isplitr; · ipureintro; exact hf.1
    iframe HpR Hh Ht Hq
    isplitr; · iapply rootPathB L R c.dd jd hR hf.1
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E
    isplitr
    · ipureintro
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
      refine ⟨fun x hx => ?_, fun h => (by cases h), fun h => (by cases h)⟩
      cases hx; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
    iframe HpR HpM
    isplitl [Hl0]
    · iapply lvlRow_w L jd hd go!"member" om true (probeAt (some (false, hd, q, jd, om.isSome)) false) rfl $$ Hl0
    isplitl [Hl1]
    · iapply orowLvl_w L om (some s) go!"snap" (probeAt none true)
        (probeAt (some (false, hd, q, jd, om.isSome)) true) rfl $$ Hl1
    isplitl [Hsc Hdbn Hdbr Hraw]
    · isimp only [orow_some]
      iexists u, nl
      iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
      ipureintro; exact hW
    iapply dataRootCBw_someQ c L R s none _ $$ Hroot

/-- **T2 on the data directory** (a probe step, the lender's body): the data level's half at code's claim `h` comes
back at any `h'` one probe step away, the window's claim with it. -/
theorem restCB_probeFocusD (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (h : NamesH) (q : Qp) (J : Ino) (b : Bool) :
    restCB c eqD o W Rm L γR γM d (some (false, h, q, J, b)) ⊢
      osNames (L := Robust.atCtxD L) J (probeN go!"member" b) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk J h h'⌝ -∗
        osNames (L := Robust.atCtxD L) J (probeN go!"member" b) (DFrac.own (1 : Qp).half) h' -∗
        restCB c eqD o W Rm L γR γM d (some (false, h', q, J, b)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  obtain ⟨hhd, hjd, hb⟩ := (hf.2.2.2.2.1 _ rfl).1 rfl
  subst hhd hjd hb
  ihave Hl0 := lvlRow_w L jd hd go!"member" om (probeAt (some (false, hd, q, jd, om.isSome)) false) true rfl $$ Hl0
  icases lvlRow_probeFocusN L jd hd go!"member" om (by decide) $$ Hl0 with ⟨Hh, Hk⟩
  iframe Hh
  iintro %h' %hok Hh'
  ihave Hl0 := Hk $$ %h' %hok Hh'
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, h', om, os, M, E
  isplitr
  · ipureintro
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
    refine ⟨fun x hx => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases hx; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
  iframe HpR HpM Hos Hroot
  isplitl [Hl0]
  · iapply lvlRow_w L jd h' go!"member" om true (probeAt (some (false, h', q, jd, om.isSome)) false) rfl $$ Hl0
  iapply orowLvl_w L om os go!"snap" (probeAt (some (false, hd, q, jd, om.isSome)) true)
    (probeAt (some (false, h', q, jd, om.isSome)) true) rfl $$ Hl1

/-- **T3 on the data directory** (the window closed): code's half and leftover back, the data level whole, the lent
fraction of the call permission back (to the root's, or to the snapshot directory's). -/
theorem restCB_probeCloseD (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (h : NamesH) (q : Qp) (J : Ino) (b : Bool) (R' : Roots) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d (some (false, h, q, J, b)) ∗ Robust.dataPin γR R' ∗
        osNames (L := Robust.atCtxD L) J (probeN go!"member" b) (DFrac.own (1 : Qp).half) h ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) q ⊢
      restCB c eqD o W Rm L γR γM d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, #HpR', Hh, Ht, Hq⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB γR R R' $$ HpR HpR'
  subst eR
  obtain ⟨hhd, hjd, hb⟩ := (hf.2.2.2.2.1 _ rfl).1 rfl
  subst hhd hjd hb
  ihave Hl0 := lvlRow_w L jd hd go!"member" om (probeAt (some (false, hd, q, jd, om.isSome)) false) true rfl $$ Hl0
  ihave Hl1 := orowLvl_w L om os go!"snap" (probeAt (some (false, hd, q, jd, om.isSome)) true)
    (probeAt none true) rfl $$ Hl1
  ihave Hl0 := lvlRow_probeCloseN L jd hd go!"member" om $$ [Hl0 Hh Ht]
  · iframe Hl0 Hh Ht
  rcases os with _ | s
  · isimp only [winQ, probeQ] at Hroot
    ihave Hroot := dataRootCBw_closeN c L R q $$ [Hroot Hq]
    · iframe Hroot Hq
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, none, M, E
    isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, probeAgree_none _ _ _ _⟩
    iframe HpR HpM Hl0 Hl1 Hos Hroot
  · isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    ihave Hsc := snapCallCB_close c L R jd hf.1 q $$ [Hsc Hq]
    · iframe Hsc Hq
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E
    isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, probeAgree_none _ _ _ _⟩
    iframe HpR HpM Hl0 Hl1
    isplitl [Hsc Hdbn Hdbr Hraw]
    · isimp only [orow_some]
      iexists u, nl
      iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
      ipureintro; exact hW
    iapply dataRootCBw_someQ c L R s _ none $$ Hroot

/-- A level's durable link to its child, read off its row. -/
theorem lvlRow_spine (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (x : Ino × NamesH) (w : Bool)
    {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child (some x) w false top gc kq ⊢ lvlRow L j h child (some x) w false top gc kq ∗
      osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) j [child] x.1 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold lvlRow
  simp only [lvlOff, lvlLink, orow_some]
  iintro ⟨%hp, Hn, Ht, #Hs, Hc⟩
  iframe Hn Ht Hs Hc
  ipureintro; exact hp

/-- The member directory's path at `DFrac.discard`: the data root's, extended by the durable link. -/
theorem memberPathB (L : GooseLocalGS GF) (R : Roots) (dd : GoString) (jd jm : Ino) (hR : RootsOk R)
    (hr : (dd, jd) ∈ R) :
    osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) jd [go!"member"] jm ⊢
      osPathS (L := Robust.atCtxD L) R (child dd go!"member") DFrac.discard jm := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  rw [osSpineDur_cons]
  simp only [osSpineDur_nil]
  iintro ⟨%h1, %J1, #Hn, %hc, -, %hJ⟩
  subst hJ
  ihave Hd := rootPathB L R dd jd hR hr
  iapply Fs.osPathS_child (L := Robust.atCtxD L) R dd go!"member" DFrac.discard jd J1 h1
    (by unfold NameOk; decide) hc $$ Hd Hn

/-- **T1 on the member directory** (the window `none → some (true, hm, q, jm, b)`; `bootstrap.go:67`'s probe), when the
member directory exists: the member level keeps half its claim; code takes the other half with the probe leftover, a
fraction `q` of the call permission at the data root's key, the member directory's path, and the pin of the roots.
(Data/K1 lead 20) The other disjunct, the member directory missing, is the `mkdir`'s window (ledger 2a7fc657596),
not yet a value here: it gives the rest arm back. -/
theorem restCB_probeLendM (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (R' : Roots) {Em : CoPset} (hE : ↑osShN ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ osSharedInv (L := Robust.atCtxD L) R' -∗ Robust.dataPin γR R' -∗ restCB c eqD o W Rm L γR γM d ={Em}=∗
      (∃ (jd : Ino) (h1 : NamesH), ⌜(c.dd, jd) ∈ R' ∧ RootsOk R' ∧ h1.cur !! go!"member" = none ∧
          linkPend jd go!"member" none h1⌝ ∗
        osPathS (L := Robust.atCtxD L) R' c.dd (DFrac.own (1 : Qp).half) jd ∗
        osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) 1 ∗
        restCB c eqD o W Rm L γR γM d none (some (false, none))) ∨
      ∃ (R : Roots) (jd jm : Ino) (hm : NamesH) (b : Bool) (q : Qp), ⌜(c.dd, jd) ∈ R ∧ RootsOk R⌝ ∗
        Robust.dataPin γR R ∗
        osPathS (L := Robust.atCtxD L) R c.dd DFrac.discard jd ∗
        osPathS (L := Robust.atCtxD L) R (child c.dd go!"member") DFrac.discard jm ∗
        osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) jd [go!"member"] jm ∗
        osNames (L := Robust.atCtxD L) jm (probeN go!"snap" b) (DFrac.own (1 : Qp).half) hm ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (hm.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗
        restCB c eqD o W Rm L γR γM d (some (true, hm, q, jm, b)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hsi #HpR' H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  rcases om with _ | ⟨jm, hm⟩
  · -------------------------------------------------- the member directory missing: the `mkdir`'s window
    ihave %eR := dataPin_agreeB γR R' R $$ HpR' HpR
    subst eR
    obtain rfl : os = none := hf.2.1 rfl
    isimp only [lvlRow_none] at Hl0
    icases Hl0 with ⟨⟨⟨%hset, %hn⟩, %hm0⟩, Hcd, Ht, -⟩
    have hct : go!"member" ≠ go!".touch" := by decide
    have hb : (NameSet.except ([] : List GoString)).inter [go!"member"] = .only [go!"member"] := by
      simp [NameSet.inter]
    have hb2 : (NameSet.except ([] : List GoString)).diff [go!"member"] = .except [go!"member"] := rfl
    have hsp := osNames_split (L := Robust.atCtxD L) R' jd (.except []) [go!"member"] hd hE
    rw [hb, hb2] at hsp
    imod hsp $$ Hsi Hcd with ⟨H1, H2⟩
    icases (osNames_halvesB L jd (.only [go!"member"]) _).1 $$ H1 with ⟨H1a, H1b⟩
    icases dataRootCBw_lendAll c L R' $$ Hroot with ⟨%jd0, Hq, Hp, Hroot, %hR⟩
    icases osPathS_rootInoW L R' c.dd _ jd0 jd hf.1 $$ Hp with ⟨%ej, Hp⟩
    obtain ⟨ej0, -⟩ := ej
    subst jd0
    have hmem : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
    have htm : (NameSet.except [go!"member"]).Mem go!".touch" := mem_exceptOne (Ne.symm hct)
    have h1m : (hd.restrict jd (.only [go!"member"])).cur !! go!"member" = none := by
      show restrictN (.only [go!"member"]) hd.cur !! go!"member" = none
      rw [restrictN_lookup _ _ _ hmem]; exact hm0
    have hlp : linkPend jd go!"member" none (hd.restrict jd (.only [go!"member"])) := by
      refine ⟨h1m, fun K => .inl ?_, ?_⟩
      · rw [NamesH.valAfter_restrict hd jd _ K _ hmem, (hset K).1 _ hct]; exact hm0
      · exact restrictN_restrictN _ _ _ (fun _ h => h)
    imodintro
    ileft
    iexists jd, hd.restrict jd (.only [go!"member"])
    iframe Hq Hp H1a
    isplitr; · ipureintro; exact ⟨hf.1, hR, h1m, hlp⟩
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R', jd, hd.restrict jd (.except [go!"member"]), none, none, M, E
    isplitr
    · ipureintro
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun _ h => (by cases h), fun _ => rfl, fun h => (by cases h)⟩
    iframe HpR HpM Hos
    have e0 : linkAt (some (false, none)) false = true := rfl
    rw [e0, lvlRow_pend]
    simp only [probeAt_none, lvlDq, lvlTouch]
    isplitl [H2 Ht H1b]
    · isplitr
      · ipureintro
        refine ⟨⟨probeSettled_restrict hset _, fun K b hb' => ?_⟩, fun _ => ?_⟩
        · by_cases hbm : (NameSet.except [go!"member"]).Mem b
          · rw [NamesH.valAfter_restrict hd jd _ K b hbm] at hb'; exact hn K b hb'
          · rw [valAfter_restrict_notW hd jd _ K b hbm] at hb'; cases hb'
        · show restrictN (.except [go!"member"]) hd.cur !! go!"member" = none
          exact restrictN_lookup_not _ _ _ (by simp [NameSet.Mem])
      iframe H2
      isplitl [Ht]
      · rw [touchLeft_congr (h := hd.restrict jd (.except [go!"member"])) (h' := hd) L
          (restrictN_lookup _ _ _ htm)]
        iexact Ht
      iexists hd.restrict jd (.only [go!"member"])
      iframe H1b; ipureintro; exact ⟨hlp, linkFacts_onone _ _ _ _⟩
    isplitr
    · isimp only [orow_none]; iempintro
    iexact Hroot
  imodintro
  iright
  isimp only [orow_some] at Hl1
  icases lvlRow_spine L jd hd go!"member" (jm, hm) (probeAt none false) $$ Hl0 with ⟨Hl0, #HsM⟩
  ihave Hl1 := lvlRow_w L jm hm go!"snap" os (probeAt none true) false rfl $$ Hl1
  icases lvlRow_probeLendN L jm hm go!"snap" os $$ Hl1 with ⟨Hl1, Hh, Ht⟩
  rcases os with _ | s
  · icases dataRootCBw_lendN c L R $$ Hroot with ⟨Hq, Hroot, %hR⟩
    isimp only [Option.isSome_none] at Hh
    iexists R, jd, jm, hm, false, (1 : Qp).half
    isplitr; · ipureintro; exact ⟨hf.1, hR⟩
    iframe HpR Hh Ht Hq
    isplitr; · iapply rootPathB L R c.dd jd hR hf.1
    isplitr; · iapply memberPathB L R c.dd jd jm hR hf.1 $$ HsM
    isplitr; · iexact HsM
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, some (jm, hm), none, M, E
    isplitr
    · ipureintro
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
      refine ⟨fun x hx => ?_, fun h => (by cases h), fun h => (by cases h)⟩; cases hx; exact ⟨(fun h => by simp at h), fun _ => ⟨rfl, rfl⟩⟩
    iframe HpR HpM Hos Hroot
    isplitl [Hl0]
    · iapply lvlRow_w L jd hd go!"member" (some (jm, hm)) (probeAt none false)
        (probeAt (some (true, hm, (1 : Qp).half, jm, false)) false) rfl $$ Hl0
    isimp only [orow_some]
    iapply lvlRow_w L jm hm go!"snap" none true (probeAt (some (true, hm, (1 : Qp).half, jm, false)) true) rfl $$ Hl1
  · isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    icases snapCallCB_lend c L R jd hf.1 $$ Hsc with ⟨%q, Hq, Hsc, %hR⟩
    isimp only [Option.isSome_some] at Hh
    iexists R, jd, jm, hm, true, q
    isplitr; · ipureintro; exact ⟨hf.1, hR⟩
    iframe HpR Hh Ht Hq
    isplitr; · iapply rootPathB L R c.dd jd hR hf.1
    isplitr; · iapply memberPathB L R c.dd jd jm hR hf.1 $$ HsM
    isplitr; · iexact HsM
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, some (jm, hm), some s, M, E
    isplitr
    · ipureintro
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
      refine ⟨fun x hx => ?_, fun h => (by cases h), fun h => (by cases h)⟩; cases hx; exact ⟨(fun h => by simp at h), fun _ => ⟨rfl, rfl⟩⟩
    iframe HpR HpM
    isplitl [Hl0]
    · iapply lvlRow_w L jd hd go!"member" (some (jm, hm)) (probeAt none false)
        (probeAt (some (true, hm, q, jm, true)) false) rfl $$ Hl0
    isplitl [Hl1]
    · isimp only [orow_some]
      iapply lvlRow_w L jm hm go!"snap" (some s) true (probeAt (some (true, hm, q, jm, true)) true) rfl $$ Hl1
    isplitl [Hsc Hdbn Hdbr Hraw]
    · isimp only [orow_some]
      iexists u, nl
      iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
      ipureintro; exact hW
    iapply dataRootCBw_someQ c L R s none _ $$ Hroot

/-- **T2 on the member directory** (a probe step, the lender's body), at any link window `K` (Data/K1 lead 28: the
`mkdir` window's probe runs with the member link pending, `K = some (false, none)`). -/
theorem restCB_probeFocusM (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (h : NamesH) (q : Qp) (J : Ino) (b : Bool) (K : Option LinkW := none) :
    restCB c eqD o W Rm L γR γM d (some (true, h, q, J, b)) K ⊢
      osNames (L := Robust.atCtxD L) J (probeN go!"snap" b) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk J h h'⌝ -∗
        osNames (L := Robust.atCtxD L) J (probeN go!"snap" b) (DFrac.own (1 : Qp).half) h' -∗
        restCB c eqD o W Rm L γR γM d (some (true, h', q, J, b)) K := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  obtain ⟨hom, hb⟩ := (hf.2.2.2.2.1 _ rfl).2 rfl
  simp only at hom hb
  subst hom hb
  have hK2 : linkAt K true = false := by
    cases hk : linkAt K true
    · rfl
    · exact absurd (hf.2.2.2.2.2.2 hk).2.2 (by simp)
  isimp only [orow_some, hK2, snapOf_of_linkAt hK2, snapGc_of_linkAt hK2] at Hl1
  ihave Hl1 := lvlRow_w L J h go!"snap" os (probeAt (some (true, h, q, J, os.isSome)) true) true rfl $$ Hl1
  icases lvlRow_probeFocusN L J h go!"snap" os (by decide) $$ Hl1 with ⟨Hh, Hk⟩
  iframe Hh
  iintro %h' %hok Hh'
  ihave Hl1 := Hk $$ %h' %hok Hh'
  ihave Hl0 := lvlRow_some_stepK L jd hd go!"member" (J, h) h' hok (probeAt (some (true, h, q, J, os.isSome)) false)
    (linkAt K false) $$ Hl0
  have eQ : winQ (some (true, h, q, J, os.isSome)) K = winQ (some (true, h', q, J, os.isSome)) K := by
    cases K <;> rfl
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, some (J, h'), os, M, E
  isplitr
  · ipureintro
    refine ⟨hf.1, (fun hn => by cases hn), hf.2.2.1, hf.2.2.2.1, ?_⟩
    refine ⟨fun x hx => ?_, hf.2.2.2.2.2.1, fun h => by rw [hK2] at h; cases h⟩; cases hx; exact ⟨(fun h => by simp at h), fun _ => ⟨rfl, rfl⟩⟩
  iframe HpR HpM Hos
  isplitl [Hl0]
  · iapply lvlRow_w L jd hd go!"member" (some (J, h')) (probeAt (some (true, h, q, J, os.isSome)) false)
      (probeAt (some (true, h', q, J, os.isSome)) false) rfl $$ Hl0
  isplitl [Hl1]
  · isimp only [orow_some, hK2, snapOf_of_linkAt hK2, snapGc_of_linkAt hK2]
    iapply lvlRow_w L J h' go!"snap" os true (probeAt (some (true, h', q, J, os.isSome)) true) rfl $$ Hl1
  rw [← eQ]
  iexact Hroot

/-- **T3 on the member directory** (the window closed): code's half and leftover back, the member level whole, the
lent fraction of the call permission back. -/
theorem restCB_probeCloseM (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (h : NamesH) (q : Qp) (J : Ino) (b : Bool) (R' : Roots) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d (some (true, h, q, J, b)) ∗ Robust.dataPin γR R' ∗
        osNames (L := Robust.atCtxD L) J (probeN go!"snap" b) (DFrac.own (1 : Qp).half) h ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) q ⊢
      restCB c eqD o W Rm L γR γM d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, #HpR', Hh, Ht, Hq⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB γR R R' $$ HpR HpR'
  subst eR
  obtain ⟨hom, hb⟩ := (hf.2.2.2.2.1 _ rfl).2 rfl
  simp only at hom hb
  subst hom hb
  isimp only [orow_some] at Hl1
  ihave Hl1 := lvlRow_w L J h go!"snap" os (probeAt (some (true, h, q, J, os.isSome)) true) true rfl $$ Hl1
  ihave Hl1 := lvlRow_probeCloseN L J h go!"snap" os $$ [Hl1 Hh Ht]
  · iframe Hl1 Hh Ht
  ihave Hl0 := lvlRow_w L jd hd go!"member" (some (J, h)) (probeAt (some (true, h, q, J, os.isSome)) false)
    (probeAt none false) rfl $$ Hl0
  rcases os with _ | s
  · isimp only [winQ, probeQ] at Hroot
    ihave Hroot := dataRootCBw_closeN c L R q $$ [Hroot Hq]
    · iframe Hroot Hq
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, some (J, h), none, M, E
    isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, probeAgree_none _ _ _ _⟩
    iframe HpR HpM Hl0 Hos Hroot
    isimp only [orow_some]
    iexact Hl1
  · isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    ihave Hsc := snapCallCB_close c L R jd hf.1 q $$ [Hsc Hq]
    · iframe Hsc Hq
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, some (J, h), some s, M, E
    isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, probeAgree_none _ _ _ _⟩
    iframe HpR HpM Hl0
    isplitl [Hl1]
    · isimp only [orow_some]; iexact Hl1
    isplitl [Hsc Hdbn Hdbr Hraw]
    · isimp only [orow_some]
      iexists u, nl
      iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
      ipureintro; exact hW
    iapply dataRootCBw_someQ c L R s _ none $$ Hroot

end restLevel

end Skel
end etcd_dist
end EtcdGrove
end Perennial
