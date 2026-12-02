/-
**`visibility`** (Inv. 2, notes/epaxos-optimized-quorum-plan.md §11.4; h135's design,
/shared/tmp/zeldovich-proving-3/i76/h135/design.md) under `[LawfulEpCmd C]`, at one state, from
`agreement` of the same state (a hypothesis: Inv. 1 is proved separately) and the reachable facts.

By `decidedOrigin`, each of the two committed non-Nop values is a quorum's union of pre-accepts or a
Validate-phase Accept (`recAccept`), and either way a list of `n - f` distinct replicas each holds an
event of the instance with its payload (`PE`): a pre-accept whose reported deps the value's deps
cover (`unionDeps` ⊒ each, A-deps), or a validation of the value itself (`initUnique`) whose `inv`
the recovering coordinator resolved (RA, VisRA.lean). The two lists meet at `p` (`2(n - f) > n`):
- two pre-accepts: `preAcceptsCover`;
- a validation and an earlier event: `validateFinds` (Lemma 9); its instance found in `inv` was
  resolved (committed with a Nop or with `x` in its deps, at the coordinator), or `p` committed it
  so; `agreement` makes that value the committed one, which is not a Nop;
- a validation and a later pre-accept: VC (VisCover.lean).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.VisRA
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.VisCover
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.OriginInv
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.FastSeen

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace Vis

/-! ## Deps -/

theorem inDeps_getD {d : List Int} {y : InstId} (h : inDeps d y = true) :
    y.q < d.length ∧ (y.i : Int) ≤ d.getD y.q (-1) := by
  unfold inDeps at h
  rcases hd : d[y.q]? with _ | e
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hd
    refine ⟨hl, ?_⟩
    simp [List.getD_eq_getElem?_getD, hd, h]

theorem inDeps_le {d d' : List Int} {y : InstId} (h : inDeps d y = true) (hle : DLe d d')
    (hl : y.q < d'.length) : inDeps d' y = true :=
  inDeps_of_getD hl (Int.le_trans (inDeps_getD h).2 (hle y.q))

theorem fq_ge_init (q : Nat) (ds : List (List Int)) (a : Int) : a ≤ Origin.fq q ds a := by
  induction ds generalizing a with
  | nil => exact Int.le_refl _
  | cons e ds ih =>
    show a ≤ Origin.fq q ds (max a (e.getD q (-1)))
    exact Int.le_trans (Int.le_max_left _ _) (ih _)

theorem fq_ge_mem (q : Nat) {d : List Int} {ds : List (List Int)} (h : d ∈ ds) (a : Int) :
    d.getD q (-1) ≤ Origin.fq q ds a := by
  induction ds generalizing a with
  | nil => cases h
  | cons e ds ih =>
    show _ ≤ Origin.fq q ds (max a (e.getD q (-1)))
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_trans (Int.le_max_right _ _) (fq_ge_init _ _ _)
    · exact ih h _

theorem union_len (ds : List (List Int)) : (unionDeps ds).length = nR := by
  unfold unionDeps; simp

theorem union_getD {ds : List (List Int)} {q : Nat} (hq : q < nR) :
    (unionDeps ds).getD q (-1) = Origin.fq q ds (-1) := by
  unfold unionDeps Origin.fq
  simp [List.getD_eq_getElem?_getD, hq]

/-- The union covers each of its members' deps. -/
theorem inDeps_union {d : List Int} {ds : List (List Int)} {y : InstId} (hd : d ∈ ds)
    (h : inDeps d y = true) (hq : y.q < nR) : inDeps (unionDeps ds) y = true :=
  inDeps_of_getD (by rw [union_len]; exact hq)
    (by rw [union_getD hq]; exact Int.le_trans (inDeps_getD h).2 (fq_ge_mem _ hd _))

/-! ## One side: `n - f` replicas each holding an event of the instance -/

/-- `p` holds an event of `x` with `v`'s payload: a pre-accept whose reported deps (and initial deps)
`v.deps` covers, or a validation of `v` whose `inv` some `l` resolved. -/
def PE (S : Sys C) (x : InstId) (v : Val C) (p : Nat) : Prop :=
  (∃ b s d w, evAt S p (.preAccepted x b v.cmds s d w) ∧
    (∀ y, inDeps w.deps y = true → inDeps v.deps y = true) ∧
    (∀ y, inDeps d y = true → inDeps w.deps y = true)) ∨
  (∃ l b inv, evAt S p (.validated x b v.cmds v.seq v.deps inv) ∧
    ∀ k ∈ inv, VisRA.Res (fun q e => evAt S q e) l x k)

variable [LawfulEpCmd C]

theorem side {S : Sys C} (hR : Reachable S) {x : InstId} {b : Int} {v : Val C}
    (hc : commitIssued S x b v) (hn : isNop v.cmds = false) :
    ∃ W : List Nat, W.Nodup ∧ slowQuorum ≤ W.length ∧ ∀ p ∈ W, PE S x v p := by
  rcases decidedOrigin_reachable S hR x b v (Or.inr hc) hn with
    ⟨Q, hnd, hlen, hpre, hun⟩ | ⟨l, b', hra⟩
  · refine ⟨Q.map (·.1), hnd, by rw [List.length_map]; exact hlen, fun p hp => Or.inl ?_⟩
    obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨s, d, b0, hev⟩ := hpre pv hpv
    obtain ⟨hle, hld, hlw, -, -⟩ := deps_reachable S hR hev
    refine ⟨b0, s, d, pv.2, hev, fun y hy => ?_, fun y hy => inDeps_le hy hle ?_⟩
    · rw [← hun]
      refine inDeps_union (List.mem_map.mpr ⟨pv, hpv, rfl⟩) hy ?_
      have := (inDeps_getD hy).1; rwa [hlw] at this
    · have := (inDeps_getD hy).1; rw [hld] at this; rw [hlw]; exact this
  · obtain ⟨V, hnd, hlen, ⟨inv0, hl⟩, hall⟩ := recAccept_reachable S hR hra
    refine ⟨V, hnd, hlen, fun p hp => Or.inr ?_⟩
    obtain ⟨c, s, d, inv, hev, hres⟩ := hall p hp
    obtain ⟨rfl, rfl, rfl⟩ := initUnique_reachable S hR p l x c v.cmds s v.seq d v.deps
      (Or.inr ⟨b', inv, hev⟩) (Or.inr ⟨b', inv0, hl⟩)
    exact ⟨l, b', inv, hev, hres⟩

theorem pe_lt {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C} {p : Nat} (h : PE S x v p) :
    p < nR := by
  rcases h with ⟨_, _, _, _, hev, -⟩ | ⟨_, _, _, hev, -⟩
  · exact ev_replica_lt hR hev
  · exact ev_replica_lt hR hev

theorem idx_of {S : Sys C} {p : Nat} {e : Ev C} (h : evAt S p e) :
    ∃ i : Nat, S.evs[i]? = some (p, e) :=
  List.mem_iff_getElem?.mp h

/-! ## At the meeting replica -/

/-- A validation of `x` (index `j`, its `inv` resolved by `l`) and an earlier event of `y` at the
same replica: Lemma 9, then `agreement`. -/
theorem vf_side {S : Sys C} (hR : Reachable S) (hag : agreement S) {p : Nat} {x y : InstId}
    {b : Int} {c : List C} {s : Int} {D : List Int} {inv : List (Nat × Nat × Nat)} {l : Nat}
    {c' : List C} {s' : Int} {D' : List Int} {i j : Nat} {b'' : Int} {v' : Val C}
    (hne : x ≠ y) (hij : i < j) (hj : S.evs[j]? = some (p, .validated x b c s D inv))
    (hres : ∀ k ∈ inv, VisRA.Res (fun q e => evAt S q e) l x k)
    (hi : (∃ b' w, S.evs[i]? = some (p, .preAccepted y b' c' s' D' w)) ∨
      ∃ b' inv', S.evs[i]? = some (p, .validated y b' c' s' D' inv'))
    (hcf : conflictBatch c c' = true) (hc' : commitIssued S y b'' v')
    (hn' : isNop v'.cmds = false) (hD' : inDeps D' x = true → inDeps v'.deps x = true) :
    inDeps D y = true ∨ inDeps v'.deps x = true := by
  cases h1 : inDeps D y
  case true => exact Or.inl rfl
  cases h2 : inDeps D' x
  case true => exact Or.inr (hD' h2)
  have fin : ∀ q b2 (w : Val C), evAt S q (.committed y b2 w) →
      (isNop w.cmds = true ∨ inDeps w.deps x = true) → inDeps v'.deps x = true := by
    intro q b2 w hev hw
    have hwv := hag y b2 b'' w v' (Or.inr ⟨q, hev⟩) hc'
    subst hwv
    rcases hw with hw | hw
    · rw [hn'] at hw; cases hw
    · exact hw
  rcases validateFinds_reachable S hR p x y b c s D inv c' s' D' i j hne hij hj hi hcf h1 h2 with
    ⟨st, hst⟩ | ⟨b2, w, hev, hw⟩
  · obtain ⟨b2, w, hev, hw⟩ := hres _ hst
    exact Or.inr (fin l b2 w hev hw)
  · exact Or.inr (fin p b2 w hev hw)

theorem pair_vx {S : Sys C} (hR : Reachable S) (hag : agreement S) {p : Nat} {x x' : InstId}
    {b b' b0 : Int} {v v' : Val C} {inv : List (Nat × Nat × Nat)} {l : Nat} (hne : x ≠ x')
    (hc : commitIssued S x b v) (hc' : commitIssued S x' b' v') (hn : isNop v.cmds = false)
    (hn' : isNop v'.cmds = false) (hcf : conflictBatch v.cmds v'.cmds = true)
    (hv : evAt S p (.validated x b0 v.cmds v.seq v.deps inv))
    (hres : ∀ k ∈ inv, VisRA.Res (fun q e => evAt S q e) l x k) (h2 : PE S x' v' p) :
    inDeps v.deps x' = true ∨ inDeps v'.deps x = true := by
  obtain ⟨j, hj⟩ := idx_of hv
  rcases h2 with ⟨b2, s2, d2, w2, hev2, hw2, hd2⟩ | ⟨l2, b2, inv2, hev2, hres2⟩
  · obtain ⟨i, hi⟩ := idx_of hev2
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · exact vf_side hR hag hne hij hj hres (Or.inl ⟨b2, w2, hi⟩) hcf hc' hn'
        (fun h => hw2 _ (hd2 _ h))
    · rw [hi] at hj; simp at hj
    · exact Or.inr (hw2 _ (vc_reachable S hR hji hj rfl hi hne hcf))
  · obtain ⟨i, hi⟩ := idx_of hev2
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · exact vf_side hR hag hne hij hj hres (Or.inr ⟨b2, inv2, hi⟩) hcf hc' hn' id
    · rw [hi] at hj; simp at hj; exact absurd hj.1.symm hne
    · have hcf' : conflictBatch v'.cmds v.cmds = true := by rw [conflictBatch_symm]; exact hcf
      exact (vf_side hR hag (Ne.symm hne) hji hi hres2 (Or.inr ⟨b0, inv, hj⟩) hcf' hc hn id).symm

theorem pair {S : Sys C} (hR : Reachable S) (hag : agreement S) {p : Nat} {x x' : InstId}
    {b b' : Int} {v v' : Val C} (hne : x ≠ x') (hc : commitIssued S x b v)
    (hc' : commitIssued S x' b' v') (hn : isNop v.cmds = false) (hn' : isNop v'.cmds = false)
    (hcf : conflictBatch v.cmds v'.cmds = true) (h1 : PE S x v p) (h2 : PE S x' v' p) :
    inDeps v.deps x' = true ∨ inDeps v'.deps x = true := by
  rcases h1 with ⟨b1, s1, d1, w1, hev1, hw1, hd1⟩ | ⟨l1, b1, inv1, hev1, hres1⟩
  · rcases h2 with ⟨b2, s2, d2, w2, hev2, hw2, -⟩ | ⟨l2, b2, inv2, hev2, hres2⟩
    · rcases preAcceptsCover_reachable S hR p x x' v.cmds v'.cmds s1 s2 d1 d2 w1 w2 hne
        ⟨b1, hev1⟩ ⟨b2, hev2⟩ hcf with h | h
      · exact Or.inl (hw1 _ h)
      · exact Or.inr (hw2 _ h)
    · have hcf' : conflictBatch v'.cmds v.cmds = true := by rw [conflictBatch_symm]; exact hcf
      exact (pair_vx hR hag (Ne.symm hne) hc' hc hn' hn hcf' hev2 hres2
        (Or.inl ⟨b1, s1, d1, w1, hev1, hw1, hd1⟩)).symm
  · exact pair_vx hR hag hne hc hc' hn hn' hcf hev1 hres1 h2

end Vis

open Vis in
/-- **`visibility`** (Inv. 2, an `Inv` conjunct) holds of every reachable system that satisfies
`agreement` (Inv. 1, proved separately). -/
theorem visibility_of_agreement [LawfulEpCmd C] (S : Sys C) (hR : Reachable S)
    (hag : agreement S) : visibility S := by
  intro x x' b b' v v' hne hc hc' hn hn' hcf
  obtain ⟨W, hW, hWl, hWp⟩ := side hR hc hn
  obtain ⟨W', hW', hWl', hWp'⟩ := side hR hc' hn'
  have h2 : nR < slowQuorum + slowQuorum := by unfold slowQuorum; ep_n; omega
  obtain ⟨p, hp, hp'⟩ := LbQ.quorum_meet W W' hW hW' (fun a ha => pe_lt hR (hWp a ha))
    (fun a ha => pe_lt hR (hWp' a ha)) (by omega)
  exact pair hR hag hne hc hc' hn hn' hcf (hWp p hp) (hWp' p hp')

/- `Results.lean`'s statement, drafted (a comment only: the lead joins the pieces once `agreement`
is proved; the names of the final induction are placeholders).

/-- **EPaxos\* model safety**: every reachable system of the model, for any configuration `EpN`
and any command type with the command laws (`LawfulEpCmd`: `conflict` symmetric and covered by
`updateAttributes`'s branches, `noop` a Nop), satisfies Agreement (one value per committed
instance, App. D Inv. 1) and Visibility (two committed non-Nop conflicting instances: one is in the
other's deps, Inv. 2). -/
theorem epaxosStar_model_safe {C : Type} [DecidableEq C] [EpCmd C] [LawfulEpCmd C] [EpN]
    (S : Sys C) (hR : Reachable S) : agreement S ∧ visibility S := by
  have hag : agreement S := agreement_reachable S hR      -- h134's (placeholder name)
  exact ⟨hag, visibility_of_agreement S hR hag⟩

#print axioms epaxosStar_model_safe
-/

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
