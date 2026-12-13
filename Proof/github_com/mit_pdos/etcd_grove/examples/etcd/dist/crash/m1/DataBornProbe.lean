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
    (hf : probeSettled j h ∧ (∀ (K : Nat → Prop) b, (h.valAfter j K b).isSome → b ∈ [go!".touch", child]) ∧
      (o = none → h.cur !! child = none)) :
    probeSettled j h' ∧ (∀ (K : Nat → Prop) b, (h'.valAfter j K b).isSome → b ∈ [go!".touch", child]) ∧
      (o = none → h'.cur !! child = none) := by
  obtain ⟨hv1, -, -⟩ := jsStep_val hok
  have hcur : ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b := by
    intro b hb
    rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, hc, -⟩
    · subst hh; rfl
    · subst hh; exact hc b (fun hw => hb (hwr b hw))
  refine ⟨probeSettled_step hok hf.1, fun K b hb => ?_, fun ho => by rw [hcur child hct]; exact hf.2.2 ho⟩
  by_cases hbt : b = go!".touch"
  · subst hbt; simp
  · rw [hv1 K b hbt] at hb; exact hf.2.1 K b hb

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
    (o : Option (Ino × NamesH)) :
    lvlRow L j h child o ⊢ lvlRow L j h child o true ∗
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
    (o : Option (Ino × NamesH)) (hct : child ≠ go!".touch") :
    lvlRow L j h child o true ⊢
      osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk j h h'⌝ -∗
        osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h' -∗
        lvlRow L j h' child o true := by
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
    (o : Option (Ino × NamesH)) :
    lvlRow L j h child o true ∗
      osNames (L := Robust.atCtxD L) j (.except (o.toList.map fun _ => child)) (DFrac.own (1 : Qp).half) h ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ⊢ lvlRow L j h child o := by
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

end Skel
end etcd_dist
end EtcdGrove
end Perennial
