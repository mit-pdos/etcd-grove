/- Lean-first (no Rocq counterpart).

**go-chord's internal vocabulary** (the go-chord prover's; not part of the frozen interface): what
its internal specs (`Chord/Spec/github_com/armon/go_chord/*`, beyond the six cross-package ones) are
written in, besides `Api.lean`'s slot bodies.

* `errOk e`: the error `e` is `nil` or one that `fmt` may format under `%s` (its `Error()` has a
  spec and needs nothing): what `fmt.Errorf("... %s", err)` and `mergeErrors` need of the errors
  go-chord passes on (persistent).
* `vnPrefix ok ps`: a list of vnode pointers that is non-nils, each `ok`, then nils (an answer of
  `FindSuccessors` before `Lookup` trims it).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.Proof.fmt.Args

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The error `e` can be formatted** by `%s` (persistent): `nil`, or a value whose `Error()`
`fmt` may call (`fmt.argOk`). -/
def errOk (e : GoInterface) : IProp GF := fmt.argOk e

instance errOk_persistent (e : GoInterface) : Persistent (errOk (GF := GF) e) := by
  unfold errOk; infer_instance

theorem errOk_nil : ⊢ errOk (GF := GF) interface.nil := by
  unfold errOk fmt.argOk; itrivial

/-- An error it can format is the argument of a format whose one directive is `%s`
(`fmt.Errorf("... %s", err)`). -/
theorem errOk_argsOk_s (F : GoString) (hF : fmt.fmtDirectives F = some [⟨W8 115, false⟩])
    (e : GoInterface) : errOk (GF := GF) e ⊢ fmt.argsOk fmt.errorfVerbs F [e] := by
  iintro #He
  iapply fmt.argsOk_intro hF
  unfold fmt.argsOkAt fmt.argsOkAt
  isplitl
  · cases e with
    | nil => unfold fmt.argOkAt; itrivial
    | ok ii =>
      unfold fmt.argOkAt
      iright; iright; ileft
      isplitr
      · ipureintro
        refine ⟨by decide, rfl, ?_⟩
        intro h; exact absurd h (by decide)
      · iunfold errOk at He; iexact He
  · itrivial

/-- **Vnode pointers, non-nils (each `ok`) then nils** (persistent). -/
def vnPrefix (ok : VnodeV → Prop) (ps : List Loc) : IProp GF :=
  iprop(∃ a b : List Loc, ⌜ps = a ++ b ∧ (∀ p ∈ a, p ≠ null) ∧ ∀ p ∈ b, p = null⌝ ∗
    [∗list] p ∈ a, vnodePtr ok p)

instance vnPrefix_persistent (ok : VnodeV → Prop) (ps : List Loc) :
    Persistent (vnPrefix (GF := GF) ok ps) := by
  unfold vnPrefix; infer_instance

end defs

/-! ### The shape of a `vnPrefix` list, trimmed from its end -/

/-- Dropping a nil last element of non-nils-then-nils leaves non-nils-then-nils, with the same
non-nils. -/
theorem nilsuffix_dropLast {qs a b : List Loc} {q : Loc} (h : qs = a ++ b)
    (ha : ∀ p ∈ a, p ≠ null) (hb : ∀ p ∈ b, p = null) (hq : qs[qs.length - 1]? = some q)
    (hqn : q = null) : ∃ b', qs.dropLast = a ++ b' ∧ ∀ p ∈ b', p = null := by
  by_cases hbe : b = []
  · subst hbe
    simp only [List.append_nil] at h
    subst h
    have hmem : q ∈ qs := List.mem_of_getElem? hq
    exact absurd hqn (ha q hmem)
  · refine ⟨b.dropLast, ?_, ?_⟩
    · rw [h, List.dropLast_append_of_ne_nil hbe]
    · intro p hp
      exact hb p (List.dropLast_subset b hp)

/-- A non-nil last element of non-nils-then-nils: there are no nils. -/
theorem nilsuffix_last_nonnull {qs a b : List Loc} {q : Loc} (h : qs = a ++ b)
    (hb : ∀ p ∈ b, p = null) (hq : qs[qs.length - 1]? = some q) (hqn : q ≠ null) : b = [] := by
  by_cases hbe : b = []
  · exact hbe
  exfalso
  apply hqn
  apply hb
  subst h
  have hlen : (a ++ b).length - 1 = a.length + (b.length - 1) := by
    have : b.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hbe
    simp only [List.length_append]; omega
  rw [hlen, List.getElem?_append_right (by omega)] at hq
  simp only [Nat.add_sub_cancel_left] at hq
  exact List.mem_of_getElem? hq

/-! ### A vnode's successors as `Join` fills them in

`Join` copies the answer `news` of `FindSuccessors` into a vnode's successors, all nil before (it
has not started), one index at a time: after `j` of them, `succFill news j`. -/

/-- The successors after `j` of `news` are copied in. -/
def succFill (news : List Loc) (j : Nat) : List Loc :=
  news.take (Min.min j 8) ++ List.replicate (8 - Min.min j 8) null

theorem succFill_length {news : List Loc} {j : Nat} (h : j ≤ news.length) :
    (succFill news j).length = 8 := by
  simp only [succFill, List.length_append, List.length_take, List.length_replicate]; omega

theorem succFill_zero (news : List Loc) : succFill news 0 = List.replicate 8 null := by
  simp [succFill]

theorem succFill_set {news : List Loc} {j : Nat} {x : Loc} (hj : j < news.length) (h8 : j < 8)
    (hx : news[j]? = some x) : (succFill news j).set j x = succFill news (j + 1) := by
  have h1 : Min.min j 8 = j := by omega
  have h2 : Min.min (j + 1) 8 = j + 1 := by omega
  have hl : (news.take j).length = j := by simp only [List.length_take]; omega
  have hr : 8 - j = (8 - (j + 1)) + 1 := by omega
  simp only [succFill, h1, h2]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, hr, List.replicate_succ,
    List.set_cons_zero, List.take_add_one, hx]
  simp

theorem succFill_ge {news : List Loc} {j : Nat} (h8 : 8 ≤ j) :
    succFill news (j + 1) = succFill news j := by
  have h1 : Min.min (j + 1) 8 = 8 := by omega
  have h2 : Min.min j 8 = 8 := by omega
  simp only [succFill, h1, h2]

theorem succFill_mem {news : List Loc} {j : Nat} {x : Loc} (h : x ∈ succFill news j) :
    x = null ∨ x ∈ news := by
  simp only [succFill, List.mem_append] at h
  rcases h with h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl (List.eq_of_mem_replicate h)

theorem succFill_shape {news : List Loc} {j : Nat} (hne : ∀ p ∈ news, p ≠ null) :
    succShape (succFill news j) := by
  right
  refine ⟨news.take (Min.min j 8), List.replicate (8 - Min.min j 8) null, rfl, ?_, ?_⟩
  · intro p hp; exact hne p (List.mem_of_mem_take hp)
  · intro p hp; exact List.eq_of_mem_replicate hp

theorem eq_replicate_null {l : List Loc} (hl : l.length = 8) (hn : ∀ p ∈ l, p = null) :
    l = List.replicate 8 null := by
  rw [List.eq_replicate_iff]; exact ⟨hl, hn⟩

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- `ok` vnode pointers are not nil. -/
theorem vnodePtrs_nonnull (ok : VnodeV → Prop) (ps : List Loc) :
    ([∗list] p ∈ ps, vnodePtr (GF := GF) ok p) ⊢ ⌜∀ p ∈ ps, p ≠ null⌝ := by
  induction ps with
  | nil => iintro _; ipureintro; simp
  | cons p ps ih =>
    iintro ⟨Hp, Hps⟩
    ihave %H1 := ih $$ Hps
    unfold vnodePtr
    icases Hp with ⟨%v, %id, %Hn, -⟩
    ipureintro
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Hn
    · exact H1 q hq

/-- The filled-in successors are nil or `ok`. -/
theorem succFill_opt (ok : VnodeV → Prop) (news : List Loc) (j : Nat) :
    □ ([∗list] p ∈ news, vnodePtr (GF := GF) ok p) ⊢
      [∗list] p ∈ succFill news j, optVnodePtr ok p := by
  apply BigSepL.bigSepL_intro
  intro k x hx
  have hmem := List.mem_of_getElem? hx
  rcases succFill_mem hmem with h | h
  · iintro _; unfold optVnodePtr; ileft; ipureintro; exact h
  · iintro #H
    unfold optVnodePtr; iright
    iapply (BigSepL.bigSepL_mem h) $$ H

/-- `Unit`'s Go values are injective (there is one). (Perennial has no such instance: a general fact,
to propose there.) -/
instance intoValInj_unit : go.IntoValInj Unit := ⟨fun a b _ => by cases a; cases b; rfl⟩

/-- The TCP transport's lock resource is fractional (its maps' shares agree). -/
instance tcpLockP_fractional (ok : VnodeV → Prop) (lm im : Loc) :
    Fractional (tcpLockP (GF := GF) ok lm im) where
  fractional p q := by
    constructor
    · iintro H
      unfold tcpLockP
      icases H with ⟨%mv, %iv, Hl, Hi, #He⟩
      icases ((ownMap_fractional lm mv).fractional p q).1 $$ Hl with ⟨Hl1, Hl2⟩
      icases ((ownMap_fractional im iv).fractional p q).1 $$ Hi with ⟨Hi1, Hi2⟩
      isplitl [Hl1 Hi1]
      · iexists mv, iv; iframe Hl1 Hi1; iexact He
      · iexists mv, iv; iframe Hl2 Hi2; iexact He
    · iintro ⟨H1, H2⟩
      unfold tcpLockP
      icases H1 with ⟨%mv1, %iv1, Hl1, Hi1, #He⟩
      icases H2 with ⟨%mv2, %iv2, Hl2, Hi2, -⟩
      ihave %Hm := ownMap_agree lm _ _ mv1 mv2 $$ [Hl1 Hl2]
      · iframe
      ihave %Hiv := ownMap_agree im _ _ iv1 iv2 $$ [Hi1 Hi2]
      · iframe
      subst Hm Hiv
      iexists mv1, iv1
      iframe He
      isplitl [Hl1 Hl2]
      · iapply ((ownMap_fractional lm mv1).fractional p q).2; iframe
      · iapply ((ownMap_fractional im iv1).fractional p q).2; iframe

end laws

end github_com.armon.go_chord

end Perennial
