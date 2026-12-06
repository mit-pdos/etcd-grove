/-
Lean-first (no Rocq counterpart).

# txnwork: the store's pure lemmas the model helpers' proofs share

- `keysSorted_lt`: in a store sorted by key, an earlier entry's key is below a later one's;
- `findL_eq`: `find`'s answer is the first place whose key is not below `k` (`find`'s binary search
  ends there);
- `elem_acc_self`: a slice element's points-to, borrowed and given back unchanged.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section pure
variable [GooseExts]

theorem keysSorted_lt {es : List entry} (hs : KeysSorted es) {i j : Nat} {a b : entry}
    (hij : i < j) (ha : es[i]? = some a) (hb : es[j]? = some b) : go.GoStringLt a.key' b.key' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact List.pairwise_iff_getElem.1 hs i j hi hj hij

theorem findL_eq (es : List entry) (k : GoString) (n : Nat) (hn : n ≤ es.length)
    (hlt : ∀ j e, j < n → es[j]? = some e → go.GoStringLt e.key' k)
    (hge : ∀ e, es[n]? = some e → ¬ go.GoStringLt e.key' k) : findL es k = n := by
  unfold findL
  induction es generalizing n with
  | nil => simp at hn; subst hn; rfl
  | cons e es ih =>
    cases n with
    | zero =>
      have := hge e rfl
      simp [List.takeWhile_cons, this]
    | succ m =>
      have he : go.GoStringLt e.key' k := hlt 0 e (by omega) rfl
      simp only [List.takeWhile_cons, he, decide_true, if_true, List.length_cons]
      congr 1
      exact ih m (by simp at hn; omega) (fun j x hj hx => hlt (j + 1) x (by omega) hx)
        (fun x hx => hge x hx)

theorem findL_le (es : List entry) (k : GoString) : findL es k ≤ es.length := by
  unfold findL; exact (List.takeWhile_prefix _).length_le

theorem ordW_pos (o : Ordering) : 0 < sint.Z (ordW o) ↔ o = .gt := by
  cases o <;> simp [ordW] <;> decide

/-- `holds`'s verdict from the comparison's `d`. -/
def resOk (res : w64) (d : Ordering) : Bool :=
  if res = W64 1 then decide (d ≠ .eq)
  else if res = W64 2 then decide (d = .gt)
  else if res = W64 3 then decide (d = .lt)
  else decide (d = .eq)

theorem goStringLe_iff_not_lt (a b : GoString) : go.GoStringLe a b ↔ ¬ go.GoStringLt b a := by
  constructor
  · rintro (rfl | h)
    · exact go.goStringLt_irrefl a
    · exact go.goStringLt_asymm h
  · intro h
    by_cases h' : go.GoStringLt a b
    · exact Or.inr h'
    · exact Or.inl (go.goStringLt_eq_of_not_lt h' h)

end pure

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A slice element's points-to, borrowed and given back unchanged. -/
theorem elem_acc_self {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (sl : GoSlice) (vs : List V)
    (dq : DFrac) (i : Int) (a : V) (hi : 0 ≤ i) (ha : vs[i.toNat]? = some a) :
    (sl ↦*{dq} vs : IProp GF) ⊢
      typedPointsto (sliceIndexRef V i sl) a dq ∗
      (typedPointsto (sliceIndexRef V i sl) a dq -∗ sl ↦*{dq} vs) := by
  iintro Hs
  icases ownSlice_elem_acc i a sl dq vs hi ha $$ Hs with ⟨He, Hclose⟩
  iframe He
  iintro He
  ihave Hs := Hclose $$ He
  rw [list_set_lookup_self _ _ _ ha]
  iexact Hs

/-- The `key` field of an element of a slice of entries, borrowed. -/
theorem entry_key_acc (sl : GoSlice) (es : List entry) (dq : DFrac) (i : Int) (a : entry)
    (hi : 0 ≤ i) (ha : es[i.toNat]? = some a) :
    (sl ↦*{dq} es : IProp GF) ⊢
      (sliceIndexRef entry i sl).[entry, go!"key"] ↦{dq} a.key' ∗
      ((sliceIndexRef entry i sl).[entry, go!"key"] ↦{dq} a.key' -∗ sl ↦*{dq} es) := by
  iintro Hs
  icases elem_acc_self sl es dq i a hi ha $$ Hs with ⟨He, Hsback⟩
  icases (AccessStrict.access_strict
      (A := (sliceIndexRef entry i sl).[entry, go!"key"] ↦{dq} a.key')
      (A' := (sliceIndexRef entry i sl).[entry, go!"key"] ↦{dq} a.key')
      (P := sliceIndexRef entry i sl ↦{dq} a)) $$ He with ⟨He, Hclose⟩
  iframe He
  iintro He
  iapply Hsback
  iapply Hclose $$ He

/-- The `r` field of an element of a slice of entries, borrowed. -/
theorem entry_r_acc (sl : GoSlice) (es : List entry) (dq : DFrac) (i : Int) (a : entry)
    (hi : 0 ≤ i) (ha : es[i.toNat]? = some a) :
    (sl ↦*{dq} es : IProp GF) ⊢
      (sliceIndexRef entry i sl).[entry, go!"r"] ↦{dq} a.r' ∗
      ((sliceIndexRef entry i sl).[entry, go!"r"] ↦{dq} a.r' -∗ sl ↦*{dq} es) := by
  iintro Hs
  icases elem_acc_self sl es dq i a hi ha $$ Hs with ⟨He, Hsback⟩
  icases (AccessStrict.access_strict
      (A := (sliceIndexRef entry i sl).[entry, go!"r"] ↦{dq} a.r')
      (A' := (sliceIndexRef entry i sl).[entry, go!"r"] ↦{dq} a.r')
      (P := sliceIndexRef entry i sl ↦{dq} a)) $$ He with ⟨He, Hclose⟩
  iframe He
  iintro He
  iapply Hsback
  iapply Hclose $$ He

end heap

end etcd_txnlin
end EtcdGrove
end Perennial
