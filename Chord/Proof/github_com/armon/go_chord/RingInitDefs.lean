/- Lean-first (no Rocq counterpart).

**What `Ring.init`'s callees' specs are written in** (the go-chord prover's internal vocabulary):

* `vnIdAt lv id`: the local vnode `lv`'s embedded `Vnode` is read-only with the id `id`
  (persistent): what `Ring.Less` reads;
* `ringSortOwn r vsl l`: the ring `r`'s `vnodes` slice `vsl` holds the vnodes of `l` (each with its
  id), what `sort.Sort(r)` permutes; `idLt`, the order it sorts them by (their ids, as Go strings);
* the fractionality of `ltLockP` (what the `LocalTransport`'s guarded `RWMutex` needs).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.Proof.slices.SortBasics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

/-- Two vnodes with their ids, ordered by their ids (Go's order on strings, `bytes.Compare`). -/
def idLt (x y : Loc × List w8) : Prop := go.GoStringLt x.2 y.2

theorem idLt_swo : slices.StrictWeakOrder idLt where
  strict_weak_order_irrefl x := go.goStringLt_irrefl x.2
  strict_weak_order_trans _ _ _ h1 h2 := go.goStringLt_trans h1 h2
  strict_weak_order_equiv :=
    ⟨fun a => ⟨go.goStringLt_irrefl a.2, go.goStringLt_irrefl a.2⟩, fun h => ⟨h.2, h.1⟩,
      fun {x y z} h1 h2 => by
        have e1 := go.goStringLt_eq_of_not_lt h1.1 h1.2
        have e2 := go.goStringLt_eq_of_not_lt h2.1 h2.2
        unfold idLt
        rw [e1, e2]
        exact ⟨go.goStringLt_irrefl _, go.goStringLt_irrefl _⟩⟩

/-- Filling the first of a list's trailing default entries. -/
theorem set_append_replicate {A : Type} (l : List A) (n : Nat) (a b : A) :
    (l ++ List.replicate (n + 1) a).set l.length b = (l ++ [b]) ++ List.replicate n a := by
  induction l with
  | nil => simp [List.replicate_succ]
  | cons x l ih => simp [ih]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The local vnode `lv`'s id is `id`** (persistent): its embedded `Vnode` read-only, the id's
bytes read-only. -/
def vnIdAt (lv : Loc) (id : List w8) : IProp GF :=
  iprop(∃ vv : github_com.armon.go_chord.Vnode,
    lv.[localVnode, go!"Vnode"] ↦□ vv ∗ vv.Id' ↦*□ id)

instance vnIdAt_persistent (lv : Loc) (id : List w8) : Persistent (vnIdAt (GF := GF) lv id) := by
  unfold vnIdAt; infer_instance

/-- **The ring `r`'s vnodes, as `sort.Sort(r)` sees them**: `vnodes` is the slice `vsl`, holding the
vnodes of `l` in order, each with its id. -/
def ringSortOwn (r : Loc) (vsl : GoSlice) (l : List (Loc × List w8)) : IProp GF :=
  iprop(r.[Ring, go!"vnodes"] ↦ vsl ∗ vsl ↦* l.map Prod.fst ∗ [∗list] x ∈ l, vnIdAt x.1 x.2)

/-- A local vnode's own part gives its id. -/
theorem vnLocalG_vnIdAt (ok : VnodeV → Prop) (r lv : Loc) (γ : GName) :
    vnLocalG (GF := GF) ok r lv γ ⊢ ∃ id, vnIdAt lv id := by
  unfold vnLocalG vnodePtr vnIdAt
  iintro ⟨⟨%vv, %id, -, #Hv, #Hid, -⟩, -, -⟩
  iexists id, vv
  iframe Hv Hid

/-- Nil vnode pointers (a new vnode's successors and fingers). -/
theorem optVnodePtr_replicate_null (ok : VnodeV → Prop) (n : Nat) :
    ⊢ [∗list] p ∈ List.replicate n null, optVnodePtr (GF := GF) ok p := by
  induction n with
  | zero => simp only [List.replicate]; iapply BigSepL.bigSepL_nil.2; iempintro
  | succ n ih =>
    simp only [List.replicate]
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iunfold optVnodePtr; ileft; ipureintro; rfl
    iapply ih

/-- The vnodes `Ring.init` made, each with its ghost flag, as `Ring.init.spec` gives them. -/
theorem ringInit_post (ok : VnodeV → Prop) (r : Loc) (xs : List (Loc × List w8)) :
    ([∗list] x ∈ xs, ∃ γ, vnLocalG (GF := GF) ok r x.1 γ ∗ dghostVar γ (DFrac.own (1 : Qp).half) false) ⊢
    ∃ γs : List GName, ([∗list] lv ∈ xs.map Prod.fst, vnLocal ok r lv) ∗
      [∗list] lv; γ ∈ xs.map Prod.fst; γs, vnLocalG ok r lv γ ∗ dghostVar γ (DFrac.own (1 : Qp).half) false := by
  induction xs with
  | nil =>
    iintro -
    iexists []
    simp only [List.map_nil]
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
  | cons x xs ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%γ, #Hl, Hg⟩, Hr⟩
    icases ih $$ Hr with ⟨%γs, Hls, Hl2⟩
    iexists γ :: γs
    simp only [List.map_cons]
    isplitl [Hls]
    · iapply BigSepL.bigSepL_cons.2
      iframe Hls
      iunfold vnLocal; iexists γ; iexact Hl
    · iapply BigSepL2.bigSepL2_cons.2
      iframe Hl2 Hg Hl

/-- A list of pairs, as two lists. -/
theorem bigSepL_unzip {A B : Type} (Φ : A → B → IProp GF) (xs : List (A × B)) :
    ([∗list] x ∈ xs, Φ x.1 x.2) ⊢ [∗list] a; b ∈ xs.map Prod.fst; xs.map Prod.snd, Φ a b := by
  induction xs with
  | nil => iintro -; simp only [List.map_nil]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | cons x xs ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, Hr⟩
    simp only [List.map_cons]
    iapply BigSepL2.bigSepL2_cons.2
    iframe Hx
    iapply ih $$ Hr

/-- The `LocalTransport`'s lock resource is fractional (the shares of `host` and of the map agree). -/
instance ltLockP_fractional (ok : VnodeV → Prop) (r lt lm : Loc) :
    Fractional (ltLockP (GF := GF) ok r lt lm) where
  fractional p q := by
    constructor
    · iintro H
      unfold ltLockP
      icases H with ⟨%host, %mv, Hh, Hl, #He⟩
      icases (typedPointsto_frac_add _ host p q).1 $$ Hh with ⟨Hh1, Hh2⟩
      icases ((ownMap_fractional lm mv).fractional p q).1 $$ Hl with ⟨Hl1, Hl2⟩
      isplitl [Hh1 Hl1]
      · iexists host, mv; iframe Hh1 Hl1; iexact He
      · iexists host, mv; iframe Hh2 Hl2; iexact He
    · iintro ⟨H1, H2⟩
      unfold ltLockP
      icases H1 with ⟨%h1, %mv1, Hh1, Hl1, #He⟩
      icases H2 with ⟨%h2, %mv2, Hh2, Hl2, -⟩
      icombine Hh1 Hh2 gives %Hh
      ihave %Hm := ownMap_agree lm _ _ mv1 mv2 $$ [Hl1 Hl2]
      · iframe
      subst Hm Hh
      iexists h1, mv1
      iframe He
      isplitl [Hh1 Hh2]
      · iapply (typedPointsto_frac_add _ h1 p q).2; iframe
      · iapply ((ownMap_fractional lm mv1).fractional p q).2; iframe

end defs

end github_com.armon.go_chord

end Perennial
