/-
Lean-first (no Rocq counterpart).

`proto` — **the history's growth seen from persistent facts** (`GrowsH`, #68 H2b, helper gl).

`Grows σ σ'` (`Model.lean`) is the relation every protocol step keeps; three of its clauses are not
witnessed by any persistent fact a client can hold of `σ` (the bounds `maxT`/`maxI`, paid with receipts,
and "a vote new in `σ'` recorded as early is of a term without a leader in `σ`", a property of the steps
between the two states). `GrowsH` is `Grows` without them: what `gprot`'s persistent lower bound of a
state (`gprot.psLb`, `gprot/Lb.lean`) gives of any later state (`gprot.psLb_now`), and all the
antithesis refinement's `Sim` reads of the history.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.proto.Model

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace github_com.hashicorp.raft
namespace proto

/-- **`σ'`'s history extends `σ`'s** (`Grows` without `maxT`, `maxI` and the early-vote clause): the
servers, the genesis and the configuration decoding are the same; leaders, candidates, votes,
acknowledgements, recorded commits and publications are kept (with their values); every leader log
grows, with its election length kept once it has a leader; the committed log grows; every server's
term and durable prefix grow. -/
def GrowsH (σ σ' : PState) : Prop :=
  σ'.srvs = σ.srvs ∧ (σ'.g = σ.g ∧ σ'.cv = σ.cv) ∧
  (∀ T ℓ, σ.leader T = some ℓ → σ'.leader T = some ℓ) ∧
  (∀ T, σ.llog T <+: σ'.llog T ∧ (σ.leader T ≠ none ∨ T = 1 → σ'.len0 T = σ.len0 T)) ∧
  (∀ c T x, σ.cand c T = some x → σ'.cand c T = some x) ∧
  (∀ j T x, σ.votes j T = some x → σ'.votes j T = some x) ∧
  (∀ j T m, σ.acked j T m → σ'.acked j T m) ∧
  (∀ T k p, σ.commits T k p → σ'.commits T k p) ∧
  σ.C <+: σ'.C ∧
  (∀ i, i ∈ σ.srvs → σ.term i ≤ σ'.term i) ∧
  (∀ i, i ∈ σ.srvs → (σ.srv i).dur.1 ≤ (σ'.srv i).dur.1) ∧
  (∀ T k, σ.pubs T k → σ'.pubs T k)

theorem GrowsH.of_grows {σ σ' : PState} (h : Grows σ σ') : GrowsH σ σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, h14, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun i _ => h10 i, fun i _ => h11 i, h14⟩

theorem GrowsH.refl (σ : PState) : GrowsH σ σ :=
  ⟨rfl, ⟨rfl, rfl⟩, fun _ _ h => h, fun _ => ⟨List.prefix_refl _, fun _ => rfl⟩,
    fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, List.prefix_refl _,
    fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ h => h⟩

theorem GrowsH.trans {σ σ' σ'' : PState} (h : GrowsH σ σ') (h' : GrowsH σ' σ'') : GrowsH σ σ'' := by
  obtain ⟨a1, ⟨a2, a2'⟩, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  obtain ⟨b1, ⟨b2, b2'⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h'
  refine ⟨b1.trans a1, ⟨b2.trans a2, b2'.trans a2'⟩, fun T ℓ h => b3 T ℓ (a3 T ℓ h), fun T => ⟨(a4 T).1.trans (b4 T).1, ?_⟩,
    fun c T x h => b5 c T x (a5 c T x h), fun j T x h => b6 j T x (a6 j T x h),
    fun j T m h => b7 j T m (a7 j T m h), fun T k p h => b8 T k p (a8 T k p h), a9.trans b9,
    fun i hi => Nat.le_trans (a10 i hi) (b10 i (by rw [a1]; exact hi)),
    fun i hi => Nat.le_trans (a11 i hi) (b11 i (by rw [a1]; exact hi)), fun T k h => b12 T k (a12 T k h)⟩
  intro hT
  rw [(b4 T).2 ?_, (a4 T).2 hT]
  rcases hT with hT | hT
  · left
    intro hn
    cases hl : σ.leader T with
    | none => exact hT hl
    | some ℓ => rw [a3 T ℓ hl] at hn; cases hn
  · exact Or.inr hT

end proto
end github_com.hashicorp.raft
end Perennial
