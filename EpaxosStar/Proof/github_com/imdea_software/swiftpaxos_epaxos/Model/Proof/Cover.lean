/-
**`preAcceptsCover`** (Inv. 8, notes/epaxos-optimized-quorum-plan.md §11.4, §11.5 item 7): a replica
that pre-accepted two instances with conflicting payloads reported one in the other's deps.

Why: of the two pre-accepts the later one ran `updateAttributes` over a conflicts map holding the
earlier one's payload (`regCovers`, `Regs.lean`; `regs` only grows, and the pre-accepting blocks
read it unchanged from the step's start). By the command law (`LawfulEpCmd.conflict_cover`), for a
conflicting pair `(cmd' registered, cmd new)` the branch `updateAttributes` takes for `cmd` reads a
map entry of row `y.q` that is at least `y.i` (the key's `last`/`lastWrite` entry, or
`lastPut`/`lastScan`), and raises `deps[y.q]` to it (`ua_cover`): the deps have length `n`
(A-deps, `Deps.lean`) and `y.q < n` (A-named with `rs_high_reachable`). One step pre-accepts at most
one instance (`PAOne`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Deps
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Laws

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

open EpCmd

/-! ## `updateAttributes` reads the conflicts map -/

theorem lastOf_ge {σ : RState C} {y : InstId} {c' : C} {s' : Int}
    (hr : (⟨y, c', s'⟩ : Reg C) ∈ σ.regs) (p : C → Bool) (hp : p c' = true) :
    (y.i : Int) ≤ lastOf σ y.q p := by
  unfold lastOf
  refine foldl_hit (fun a b : Int => a ≤ b) (fun m => (y.i : Int) ≤ m) (fun b => Int.le_refl b)
    (fun _ _ _ h1 h2 => Int.le_trans h1 h2) (fun _ _ h1 h2 => Int.le_trans h1 h2) _ ?lstep _
    σ.regs (-1) hr ?lhit
  case lstep =>
    intro m r
    try dsimp only
    split
    · exact Int.le_max_left _ _
    · exact Int.le_refl _
  case lhit =>
    intro m _
    try dsimp only
    split
    · exact Int.le_max_right _ _
    · rename_i hn; exact absurd ⟨rfl, hp⟩ hn

theorem keyCand_ge {σ : RState C} {y : InstId} {c' : C} {s' : Int}
    (hr : (⟨y, c', s'⟩ : Reg C) ∈ σ.regs) {c : C} (hk : sameKey c' c = true)
    (hg : isGet c = false ∨ isGet c' = false) :
    ∃ d, keyCand σ y.q c = some d ∧ (y.i : Int) ≤ d := by
  unfold keyCand
  split
  case isFalse hn => exact absurd (List.any_eq_true.mpr ⟨_, hr, by simp [hk]⟩) hn
  refine ⟨_, rfl, ?_⟩
  split
  · rename_i hgc
    rcases hg with hg | hg
    · rw [hg] at hgc; cases hgc
    · exact lastOf_ge hr _ (by simp [hk, hg])
  · exact lastOf_ge hr _ (by simp [hk])

theorem kRaise_hit (σ : RState C) (q : Nat) (sd : Int × List Int) (c : C) {d : Int}
    (hd : keyCand σ q c = some d) (hq : q < sd.2.length) : d ≤ (kRaise σ q sd c).2.getD q (-1) := by
  unfold kRaise
  rw [hd]
  exact raise_hit σ q d sd hq

theorem uaRow_hit (σ : RState C) (q : Nat) (c : C) (L : Int)
    (h : (∃ d, keyCand σ q c = some d ∧ L ≤ d) ∨ L ≤ d2Of σ q c)
    (sd : Int × List Int) (hq : q < sd.2.length) : L ≤ (uaRow σ q sd c).2.getD q (-1) := by
  unfold uaRow
  rcases h with ⟨d, hd, hL⟩ | hL
  · exact Int.le_trans hL (Int.le_trans (kRaise_hit σ q sd c hd hq) ((raise_urel ..).2 q))
  · refine Int.le_trans hL (raise_hit σ q _ _ ?_)
    rw [(kRaise_urel σ q sd c).1]; exact hq

theorem inDeps_of_getD {deps : List Int} {y : InstId} (hq : y.q < deps.length)
    (h : (y.i : Int) ≤ deps.getD y.q (-1)) : inDeps deps y = true := by
  unfold inDeps
  rw [List.getElem?_eq_getElem hq]
  simp only [decide_eq_true_eq]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] using h

variable [LawfulEpCmd C]

/-- **The covering lemma**: a payload `c'` of `y` registered in `σ`'s conflicts map and conflicting
with `cmds` puts `y` in `updateAttributes`'s deps for `cmds`. -/
theorem ua_cover {σ : RState C} {y : InstId} {c' cmds : List C} {seq : Int} {deps : List Int}
    (hreg : Registered σ y c') (hcf : conflictBatch c' cmds = true) (hq : y.q < nR)
    (hlen : deps.length = nR) : inDeps (updateAttributes σ cmds seq deps).2 y = true := by
  unfold conflictBatch at hcf
  simp only [List.any_eq_true] at hcf
  obtain ⟨cmd', hc', cmd, hc, hcon⟩ := hcf
  obtain ⟨s', hr⟩ := hreg cmd' hc'
  have hL : (∃ d, keyCand σ y.q cmd = some d ∧ (y.i : Int) ≤ d) ∨ (y.i : Int) ≤ d2Of σ y.q cmd := by
    rcases LawfulEpCmd.conflict_cover cmd cmd' hcon with ⟨hk, hg⟩ | ⟨hs, hp⟩ | ⟨hs, hp, hs'⟩
    · exact Or.inl (keyCand_ge hr hk hg)
    · right; unfold d2Of; simp only [hs, ↓reduceIte]; exact lastOf_ge hr _ hp
    · right; unfold d2Of; simp only [hs, hp, Bool.false_eq_true, ↓reduceIte]
      exact lastOf_ge hr _ hs'
  have hge : (y.i : Int) ≤ (uaPre σ cmds seq deps).2.getD y.q (-1) := by
    unfold uaPre
    refine foldl_hit URel (fun sd => (y.i : Int) ≤ sd.2.getD y.q (-1)) URel.refl
      (fun _ _ _ => URel.trans) (fun _ _ h1 h2 => Int.le_trans h1 (h2.2 _)) _
      (fun sd q => foldl_rel URel URel.refl (fun _ _ _ => URel.trans) (uaRow σ q) (uaRow_urel σ q)
        cmds sd) y.q _ _ (List.mem_range.mpr hq) ?ohit
    case ohit =>
      intro b hb
      refine foldl_hit URel (fun sd => (y.i : Int) ≤ sd.2.getD y.q (-1)) URel.refl
        (fun _ _ _ => URel.trans) (fun _ _ h1 h2 => Int.le_trans h1 (h2.2 _)) (uaRow σ y.q)
        (uaRow_urel σ y.q) cmd cmds b hc ?ihit
      case ihit =>
        intro b' hb'
        refine uaRow_hit σ y.q cmd _ hL b' ?_
        rw [hb'.1, hb.1]; dsimp only; omega
  rw [ua_snd]
  refine inDeps_of_getD ?_ hge
  rw [(uaPre_urel σ cmds seq deps).1]; dsimp only; omega

/-! ## The system invariant -/

/-- A row named by an event is a replica's (A-named: a row `≥ n` has `crtInstance` -1). -/
theorem ev_row_lt {S : Sys C} (hR : Reachable S) {p : Nat} {e : Ev C} (h : (p, e) ∈ S.evs) :
    e.inst.q < nR := by
  have hn := (namesInv_reachable S hR).ev p e h
  simp only [okName, ownerCrt] at hn
  rcases Nat.lt_or_ge e.inst.q nR with hlt | hge
  · exact hlt
  · rw [rs_high_reachable S hR _ hge] at hn; omega

/-- A new pre-accept of replica `i` covers `i`'s earlier pre-accepts of conflicting payloads. -/
theorem cover_new {S : Sys C} (hR : Reachable S) {i : Nat} {os : List (Out C)}
    (hok : PAOK (S.rs i) os) {x x' : InstId} {b b' s s' : Int} {c c' : List C} {d d' : List Int}
    {v v' : Val C} (hnew : Out.ev (Ev.preAccepted x b c s d v) ∈ os)
    (hold : (i, Ev.preAccepted x' b' c' s' d' v') ∈ S.evs) (hcf : conflictBatch c' c = true) :
    inDeps v.deps x' = true := by
  obtain ⟨-, σ, s0, d0, hregs, hd0, hv⟩ := hok _ _ _ _ _ _ hnew
  have hreg := regInv_reachable S hR i _ x' c' hold rfl
  rw [hv]
  refine ua_cover (fun cmd hcmd => ?_) hcf (ev_row_lt hR hold) hd0.1
  rw [hregs]; exact hreg cmd hcmd

theorem preAcceptsCover_step {S S' : Sys C} (hR : Reachable S) (hD : DepsInv S)
    (hC : preAcceptsCover S) (hs : Step S S') : preAcceptsCover S' := by
  rcases step_evs hR hD hs with he | ⟨i, os, he, hok, hone⟩
  · rintro p x x' c c' s s' d d' v v' hne ⟨b, h1⟩ ⟨b', h2⟩ hcf
    exact hC p x x' c c' s s' d d' v v' hne ⟨b, he _ _ h1⟩ ⟨b', he _ _ h2⟩ hcf
  · rintro p x x' c c' s s' d d' v v' hne ⟨b, h1⟩ ⟨b', h2⟩ hcf
    rcases he _ _ h1 with h1 | ⟨hp1, h1⟩ <;> rcases he _ _ h2 with h2 | ⟨hp2, h2⟩
    · exact hC p x x' c c' s s' d d' v v' hne ⟨b, h1⟩ ⟨b', h2⟩ hcf
    · subst hp2
      exact Or.inr (cover_new hR hok h2 h1 hcf)
    · subst hp1
      exact Or.inl (cover_new hR hok h1 h2 (by rw [conflictBatch_symm]; exact hcf))
    · exact absurd (hone _ _ _ _ _ _ _ _ _ _ _ _ h1 h2) hne

/-- **`preAcceptsCover`** (an `Inv` conjunct, Inv. 8) holds of every reachable system. -/
theorem preAcceptsCover_reachable : ∀ S : Sys C, Reachable S → preAcceptsCover S :=
  reachable_induction _
    (fun t => by
      rintro p x x' c c' s s' d d' v v' _ ⟨b, h⟩
      simp [Sys.init, evAt] at h)
    (fun S _ hR hC hs => preAcceptsCover_step hR (depsInv_reachable S hR) hC hs)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
