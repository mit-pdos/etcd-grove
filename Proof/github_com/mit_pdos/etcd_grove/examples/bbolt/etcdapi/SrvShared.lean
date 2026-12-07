/-
Lean-first (no Rocq counterpart).

A defs module: what `server.shared`'s proof (W3c of `notes/bbolt-etcdapi-proof.md`) needs besides
`SrvTxLemmas`: `dhalf`, half of a discardable fraction (the operations' slice is shared with the
goroutines by halving what the server still holds), and `ownSlice_replicate_acc`, a fresh slice's
elements as separate points-tos and back (each goroutine stores its result into its element).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvTxLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- Half of a discardable fraction: `dhalf dq • dhalf dq = dq` (`dhalf_op`). -/
def dhalf : DFrac → DFrac
  | .own q => .own q.half
  | .discard => .discard
  | .ownDiscard q => .ownDiscard q.half

theorem dhalf_op (dq : DFrac) : dhalf dq • dhalf dq = dq := by
  cases dq with
  | own q => show DFrac.own (q.half + q.half) = _; rw [Qp.half_add_half]
  | discard => rfl
  | ownDiscard q => show DFrac.ownDiscard (q.half + q.half) = _; rw [Qp.half_add_half]

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem bigSepL_replicate_range' {A : Type} (n : Nat) (v : A) (Φ : Nat → A → IProp GF) :
    ([∗list] k ↦ x ∈ List.replicate n v, Φ k x) ⊢ [∗list] k ∈ List.range n, Φ k v := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.range_zero]
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  | succ n ih =>
    rw [List.replicate_succ', List.range_succ]
    iintro H
    icases BigSepL.bigSepL_snoc.1 $$ H with ⟨H1, H2⟩
    iapply BigSepL.bigSepL_snoc.2
    isplitl [H1]
    · iapply ih $$ H1
    · rw [List.length_replicate]; iexact H2

/-- **A slice of `n` copies of `v` as its elements' points-tos**, and any `n` elements back as the
slice. -/
theorem ownSlice_replicate_acc {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (n : Nat) (v : V) :
    (s ↦* List.replicate n v : IProp GF) ⊢
      ([∗list] c ∈ List.range n, typedPointsto (sliceIndexRef V ((c : Nat) : Int) s) v (DFrac.own 1)) ∗
      (∀ xs : List V, ⌜xs.length = n⌝ -∗
        ([∗list] c ↦ x ∈ xs, typedPointsto (sliceIndexRef V ((c : Nat) : Int) s) x (DFrac.own 1)) -∗
        s ↦* xs) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨Hsl, %Hl⟩)
  · have hn : n = 0 := by
      have := H.2; rw [List.replicate_eq_nil_iff] at this; exact this
    subst hn
    simp only [List.range_zero]
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    · iintro %xs %hxs _
      ileft; ipureintro; exact ⟨H.1, List.eq_nil_of_length_eq_zero hxs⟩
  · icases typedPointsto_not_null_dup _ _ _ $$ Hsl with ⟨Hsl, %Hnn⟩
    icases typedPointsto_split _ _ _ $$ Hsl with Hsl
    simp only [TypedPointsto.typedPointstoDef]
    icases Hsl with ⟨%Hlen, Hsl⟩
    isplitl [Hsl]
    · unfold arrayElems sliceIndexRef
      iapply bigSepL_replicate_range' n v
        (fun (k : Nat) (x : V) => typedPointsto (GF := GF) (arrayIndexRef V (k : Int) s.ptr) x (DFrac.own 1))
      iexact Hsl
    · iintro %xs %hxs Hxs
      iright
      isplitl [Hxs]
      · iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        isplitr
        · ipureintro; simp only [List.length_replicate] at Hlen; rw [hxs]; exact Hlen
        · unfold arrayElems sliceIndexRef; iexact Hxs
      · ipureintro; exact Hl

end heap

end bbolt_etcdapi
end EtcdGrove
end Perennial
