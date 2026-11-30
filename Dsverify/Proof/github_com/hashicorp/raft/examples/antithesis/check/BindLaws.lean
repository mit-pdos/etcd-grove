/-
Lean-first (no Rocq counterpart).

# Laws the proofs of `binding.go`'s functions share (#68 H1 P2, 2026-11-29)

Small facts about `Rep.lean`'s predicates the binding's proofs (group P2) use beyond `StateLaws.lean`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Ops

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

/-- A fold whose step adds at most one element. -/
theorem foldl_length_le {α : Type} (f : SSet → α → SSet) (hf : ∀ o a, (f o a).length ≤ o.length + 1) :
    ∀ (l : List α) (init : SSet), (l.foldl f init).length ≤ init.length + l.length
  | [], init => by simp
  | a :: l, init => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_length_le f hf l (f init a)
    have := hf init a
    omega

/-- `Acked`'s set has at most one more element than there are servers (`IsQuorum`'s `len*2`). -/
theorem State.acked_length (s : State) (k : Nat) (t c : Int) :
    (s.acked k t c).length ≤ s.cfg.server.length + 1 := by
  unfold State.acked
  refine Nat.le_trans (foldl_length_le _ ?_ _ _) (by simp; omega)
  intro o a
  split
  · omega
  · split
    · exact WOps.setAdd_length _ _
    · omega

/-- `wp_auto` with `goose.wp.extras` (composite literals, `len`), if it makes progress. The binding's
proofs run with `goose.wp.extras false` otherwise, so that `wp_auto` stops at a method call (with the
extras it would unfold the callee's body) and the callee's spec applies. -/
macro "wpx" : tactic => `(tactic| ((try iintro -) <;> (try (set_option goose.wp.extras true in wp_auto))))

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- The nil slice holds the empty log (a `Fact`'s `Entries` left zero). -/
theorem logRO_nil : ⊢ logRO (GF := GF) slice.nil [] := by
  iunfold logRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

/-- The nil slice holds no facts. -/
theorem factsRO_nil : ⊢ factsRO (GF := GF) slice.nil [] := by
  iunfold factsRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  iapply BigSepL2.bigSepL2_nil.2
  iempintro

/-- The nil slice holds no votes. -/
theorem votesRO_nil : ⊢ votesRO (GF := GF) slice.nil [] := by
  iunfold votesRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

/-- Element `k` of a slice, as a points-to (to read a field of a struct element: split it with
`typedPointsto_split`), with `k` in bounds. -/
theorem sliceAt_elem {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (sl : GoSlice) (k : w64) (x : V)
    (hk : 0 ≤ sint.Z k) :
    sliceAt (GF := GF) sl k x ⊢ ⌜sint.Z k < sint.Z sl.len⌝ ∗ sliceIndexRef V (sint.Z k) sl ↦□ x := by
  iintro #H
  iunfold sliceAt at H
  icases H with ⟨%xs, #Hs, %Hx⟩
  ihave %Hl := ownSlice_len $$ Hs
  have hlt : sint.Z k < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.1 Hx).1
    rw [Hl.1] at this; word
  icases ownSlice_elem_acc (sint.Z k) x sl _ xs hk Hx $$ Hs with ⟨#He, -⟩
  isplitr
  · ipureintro; exact hlt
  iexact He

end laws

end HraftCheck
end EtcdGrove
end Perennial
