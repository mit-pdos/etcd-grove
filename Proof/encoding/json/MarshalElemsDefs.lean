/-
The vocabulary of the encoding/json model's marshal element dispatch (`model.go`, `marshalElems`;
#85 M1, 2026-12-04): the bytes of a slice of `*T` (`nullBytes`, `arrBytes`) and one element's
contract (`elemEnc`, `elemPre`). Definitions only (a defs module).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Registry
public import Net.Proof.models_lab.jsoncodec.Compact

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace encoding.json

/-- `null`'s bytes. -/
def nullBytes : List w8 := [W8 110, W8 117, W8 108, W8 108]

/-- A JSON array of the encodings `bss`: `[`, the encodings separated by `,`, `]` (compact, as
encoding/json's `Marshal` and `Encoder` write it). -/
def arrBytes (bss : List (List w8)) : List w8 :=
  [W8 91] ++ (List.intersperse [W8 44] bss).flatten ++ [W8 93]

/-- The encoding of a slice of `*T` whose elements encode to `bss`: `null` for a nil slice, else
the array. -/
def sliceBytes (s : GoSlice) (bss : List (List w8)) : List w8 :=
  if s = slice.nil then nullBytes else arrBytes bss

theorem flatten_intersperse_snoc {α : Type} (sep x : List α) (xs : List (List α)) :
    (List.intersperse sep (xs ++ [x])).flatten =
      (List.intersperse sep xs).flatten ++ ((if xs = [] then [] else sep) ++ x) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      simp only [List.cons_append, List.intersperse_cons_cons, List.flatten_cons] at ih ⊢
      rw [ih]; simp

theorem list_set_of_getElem? {α : Type} (l : List α) (k : Nat) (x : α) (h : l[k]? = some x) :
    l.set k x = l := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_set]
  split
  · rename_i hj; subst hj; rw [h]
    have hk : k < l.length := by
      rcases Nat.lt_or_ge k l.length with hk | hk
      · exact hk
      · rw [List.getElem?_eq_none hk] at h; cases h
    simp [hk]
  · rfl

/-- `marshalElems`' loop invariant, one element on: `[`, the first `k + 1` encodings separated by
`,` is `[`, the first `k`, a `,` unless `k = 0`, and the `k`th. -/
theorem arrPrefix_succ {α : Type} (es : List (α × List w8)) (k : Nat) (e : α × List w8)
    (he : es[k]? = some e) :
    [W8 91] ++ (List.intersperse [W8 44] ((es.take (k + 1)).map Prod.snd)).flatten =
      ([W8 91] ++ (List.intersperse [W8 44] ((es.take k).map Prod.snd)).flatten ++
        (if k = 0 then [] else [W8 44])) ++ e.2 := by
  have hk : k < es.length := by
    rcases Nat.lt_or_ge k es.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  rw [List.take_add_one, he, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    flatten_intersperse_snoc]
  have hnil : ((es.take k).map Prod.snd = []) ↔ k = 0 := by
    rw [List.map_eq_nil_iff, List.take_eq_nil_iff]
    constructor
    · rintro (h | h)
      · exact h
      · subst h; simp at hk
    · exact Or.inl
  by_cases h0 : k = 0
  · simp [h0]
  · rw [if_neg (by rwa [hnil]), if_neg h0]; simp

/-- An element's encoding nests less than encoding/json's limit (`maxNesting`, 10000; inside the slice's
`[` Go counts it one deeper, so a deeper one is Go's error, where the model is stuck:
`notes/axiom-review/json-marshal-elems.md`, CX1), as `nesting` reads it (`nestRun`, which asks the
bytes not to end in a backslash: no JSON value does). -/
def elemShallow (bs : List w8) : Prop :=
  bs.getLast? ≠ some 92#8 ∧ uint.Z (models_lab.jsoncodec.nestRun (W64 0) (W64 0) false bs) < 10000

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- **One element's method contract** (persistent): `*T`'s generated `JSONModelMarshalPtr` at `l`,
called with `R`, returns the bytes `bs` in a fresh slice and no error, and gives `R` back. -/
def elemEnc (T : go.GoType) (l : Loc) (bs : List w8) (R : IProp GF) : IProp GF :=
  iprop(□ ∀ (Φ : val → IProp GF), R -∗
    ▷ (∀ s : GoSlice, s ↦* bs -∗ ownSliceCap w8 s (DFrac.own 1) -∗ R -∗
        Φ (PairV #s #(interface.nil : GoInterface))) -∗
    WP (App (Val #(methods (go.PointerType T) go!"JSONModelMarshalPtr" #l))
      (Val #(interface.mkOk (go.PointerType T) #l))) {{ Φ }})

instance elemEnc_persistent T l bs R : Persistent (elemEnc (GF := GF) T l bs R) := by
  unfold elemEnc; infer_instance

/-- **What an element of the slice holds**: a nil `*T`, encoded `null` (`marshalElems` writes it
without a call), or a non-nil one whose encoding nests less than the limit (`elemShallow`), with its
method contract (`elemEnc`) and its resource `R`. -/
def elemPre (T : go.GoType) (l : Loc) (bs : List w8) (R : IProp GF) : IProp GF :=
  iprop(⌜l = null ∧ bs = nullBytes⌝ ∨ (⌜l ≠ null ∧ elemShallow bs⌝ ∗ elemEnc T l bs R ∗ R))

end defs

end encoding.json
end Perennial
