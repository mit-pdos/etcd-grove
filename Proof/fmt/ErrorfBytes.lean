/- Lean-first (no Rocq counterpart).

# Lent `[]byte` arguments of `fmt.Errorf` (2026-12-19): what `fmt.ErrorfPlainB.spec` and `fmt.ErrorfErrsNotB.spec`
share, and what their callers use

- `fmt.lend1 x bs`: lend the one argument `x` (a `[]byte` holding `bs`); `fmt.bytesOwn_lend1` (the slice's
  points-to is the `bytesOwn` of `[x]`), `fmt.bytesOwn_lend1_pair` (of `[y, x]`, `y` not lent) and
  `fmt.bytesOwn_cons_none` (an argument not lent adds nothing);
- `fmt.argsOkB_allLent`: the arguments of a format all lent are `fmt.argsOkB`;
- `fmt.SprintfOutB_litPrefix`: the message begins with the format's literal text, as `fmt.SprintfOut_litPrefix`;
- `fmt.wp_Errorf_wrap1B`: `fmt.wp_Errorf_wrap1` over Perennial's `fmt.wp_Errorf_bytes`.
-/
module

public import Spec.fmt.ErrorfErrsNotB
public import Spec.fmt.ErrorfPlainB
public import Proof.fmt.ErrorfArgs
public import Proof.fmt.OutLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section pure
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

open Classical in
/-- **Lend the one argument `x`**, a `[]byte` holding `bs`. -/
def fmt.lend1 (x : GoInterface) (bs : GoString) : GoInterface → Option _root_.Perennial.fmt.Lent :=
  fun y => if y = x then some (.bytes bs) else none

@[simp] theorem fmt.lend1_self (x : GoInterface) (bs : GoString) :
    fmt.lend1 x bs x = some (.bytes bs) := by
  simp [fmt.lend1]

theorem fmt.lend1_ne {x y : GoInterface} (bs : GoString) (h : y ≠ x) : fmt.lend1 x bs y = none := by
  simp [fmt.lend1, h]

/-- The message begins with the format's literal text before its first `%` (lent arguments too). -/
theorem fmt.SprintfOutB_litPrefix {B : GoInterface → Option _root_.Perennial.fmt.Lent}
    {format : GoString} {xs : List GoInterface} {s : GoString}
    (h : _root_.Perennial.fmt.SprintfOutB B format xs s) : fmt.litPrefix format <+: s := by
  induction h with
  | done => simp [fmt.litPrefix]
  | extra => simp [fmt.litPrefix]
  | byte c f args out hc _ ih =>
    simp only [fmt.litPrefix, List.takeWhile_cons, ne_eq, hc, not_false_eq_true, decide_true,
      ↓reduceIte]
    exact (List.cons_prefix_cons.mpr ⟨rfl, ih⟩)
  | bytesX => simp [fmt.litPrefix]
  | _ => simp [fmt.litPrefix]

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `[]byte`'s points-to is the `bytesOwn` of the one argument lending it.** -/
theorem fmt.bytesOwn_lend1 (b : GoSlice) (bs : GoString) (dq : DFrac) :
    b ↦*{dq} bs ⊣⊢ _root_.Perennial.fmt.bytesOwn (GF := GF) dq
      (fmt.lend1 (interface.mkOk (go.SliceType go.byte) #b) bs)
      [interface.mkOk (go.SliceType go.byte) #b] := by
  unfold _root_.Perennial.fmt.bytesOwn
  constructor
  · iintro Hb
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hb]
    · iapply (_root_.Perennial.fmt.bytesArgOwn_some (fmt.lend1_self _ bs)).2
      iexists ⟨go.SliceType go.byte, #b⟩, b
      iframe Hb
      ipureintro; exact ⟨rfl, rfl, rfl⟩
    · iapply BigSepL.bigSepL_nil.2; iempintro
  · iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, -⟩
    ihave Hx := (_root_.Perennial.fmt.bytesArgOwn_some (fmt.lend1_self _ bs)).1 $$ Hx
    icases Hx with ⟨%ii, %sl, %h, Hsl⟩
    obtain ⟨h1, -, h3⟩ := h
    simp only [interface.mkOk, GoInterface.ok.injEq] at h1
    subst h1
    cases go.intoVal_inj h3
    iexact Hsl

/-- An argument not lent adds nothing to `bytesOwn`. -/
theorem fmt.bytesOwn_cons_none {B : GoInterface → Option _root_.Perennial.fmt.Lent} {x : GoInterface}
    (xs : List GoInterface) (dq : DFrac) (h : B x = none) :
    _root_.Perennial.fmt.bytesOwn (GF := GF) dq B (x :: xs) ⊣⊢ _root_.Perennial.fmt.bytesOwn dq B xs := by
  unfold _root_.Perennial.fmt.bytesOwn
  constructor
  · iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨-, Hr⟩
    iexact Hr
  · iintro H
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · unfold _root_.Perennial.fmt.bytesArgOwn; simp only [h]; iempintro
    · iexact H

/-- **A `[]byte` lent after one argument not lent** (``fmt.Errorf(`...%w...%s`, err, b)``). -/
theorem fmt.bytesOwn_lend1_pair (x : GoInterface) (b : GoSlice) (bs : GoString) (dq : DFrac)
    (hne : x ≠ interface.mkOk (go.SliceType go.byte) #b) :
    b ↦*{dq} bs ⊣⊢ _root_.Perennial.fmt.bytesOwn (GF := GF) dq
      (fmt.lend1 (interface.mkOk (go.SliceType go.byte) #b) bs)
      [x, interface.mkOk (go.SliceType go.byte) #b] := by
  constructor
  · exact (fmt.bytesOwn_lend1 b bs dq).1.trans (fmt.bytesOwn_cons_none _ _ (fmt.lend1_ne bs hne)).2
  · exact (fmt.bytesOwn_cons_none _ _ (fmt.lend1_ne bs hne)).1.trans (fmt.bytesOwn_lend1 b bs dq).2

/-- **The arguments of a format, all lent, are `argsOkB`.** -/
theorem fmt.argsOkB_allLent {B : GoInterface → Option _root_.Perennial.fmt.Lent} {mv : List w8}
    {format : GoString} {ds : List _root_.Perennial.fmt.Directive} {xs : List GoInterface}
    (hds : _root_.Perennial.fmt.fmtDirectives format = some ds) (hall : ∀ x ∈ xs, (B x).isSome = true) :
    ⊢ _root_.Perennial.fmt.argsOkB (GF := GF) B mv format xs := by
  have aux : ∀ (xs : List GoInterface) (ds : List _root_.Perennial.fmt.Directive),
      (∀ x ∈ xs, (B x).isSome = true) → ⊢ _root_.Perennial.fmt.argsOkAtB (GF := GF) B mv ds xs := by
    intro xs
    induction xs with
    | nil => intro ds _; cases ds <;> (unfold _root_.Perennial.fmt.argsOkAtB; itrivial)
    | cons x xs ih =>
      intro ds hall
      have hx := hall x (by simp)
      have hxs : ∀ y ∈ xs, (B y).isSome = true := fun y hy => hall y (by simp [hy])
      cases ds <;>
      · unfold _root_.Perennial.fmt.argsOkAtB _root_.Perennial.fmt.argOkAtB
        isplitl
        · iright; ipureintro; exact hx
        · iapply (ih _ hxs)
  unfold _root_.Perennial.fmt.argsOkB
  iright
  iexists ds
  isplitr
  · ipureintro; exact hds
  iapply (aux xs ds hall)

variable [_root_.Perennial.fmt.Assumptions] [_root_.Perennial.errors.Assumptions]

theorem fmt.argOkAtB_of_errArgAtB (B : GoInterface → Option _root_.Perennial.fmt.Lent)
    (errs : List GoInterfaceOk) (d : fmt.Directive) (a : GoInterface) (h : fmt.errArgAtB B errs d a) :
    ([∗list] e ∈ errs, errOk (GF := GF) e) ⊢ _root_.Perennial.fmt.argOkAtB B fmt.errorfVerbs d a := by
  iintro #Herrs
  unfold _root_.Perennial.fmt.argOkAtB
  rcases h with h | h
  · ileft; iapply (fmt.argOkAt_of_errArgAt errs d a h); iexact Herrs
  · iright; ipureintro; exact h

theorem fmt.argsOkAtB_of_errArgsAtB (B : GoInterface → Option _root_.Perennial.fmt.Lent)
    (errs : List GoInterfaceOk) (ds : List fmt.Directive)
    (xs : List GoInterface) (h : fmt.errArgsAtB B errs ds xs) :
    ([∗list] e ∈ errs, errOk (GF := GF) e) ⊢ _root_.Perennial.fmt.argsOkAtB B fmt.errorfVerbs ds xs := by
  induction xs generalizing ds with
  | nil => iintro -; cases ds <;> (unfold _root_.Perennial.fmt.argsOkAtB; itrivial)
  | cons a xs ih =>
    iintro #Herrs
    cases ds with
    | nil =>
      obtain ⟨h1, h2⟩ := h
      unfold _root_.Perennial.fmt.argsOkAtB
      isplitl []
      · iapply (fmt.argOkAtB_of_errArgAtB B errs _ a h1); iexact Herrs
      · iapply (ih [] h2); iexact Herrs
    | cons d ds =>
      obtain ⟨h1, h2⟩ := h
      unfold _root_.Perennial.fmt.argsOkAtB
      isplitl []
      · iapply (fmt.argOkAtB_of_errArgAtB B errs d a h1); iexact Herrs
      · iapply (ih ds h2); iexact Herrs

/-- `fmt.wp_Errorf_wrap1` with lent arguments: an `errOk` `*fmt.wrapError` holding `e`, the lent contents back. -/
theorem fmt.wp_Errorf_wrap1B (B : GoInterface → Option _root_.Perennial.fmt.Lent) (dqb : DFrac)
    (format : GoString) (args_sl : GoSlice) (args : List GoAny)
    (errs : List GoInterfaceOk) (e : GoInterfaceOk)
    (hwf : fmt.errArgsWfB B errs format args) (hw : fmt.wrapsErr format args e) (he : e ∈ errs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        _root_.Perennial.fmt.bytesOwn dqb B args ∗ ([∗list] e ∈ errs, errOk e) }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l);
        _root_.Perennial.fmt.bytesOwn dqb B args ∗
        errOk ⟨go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty, #l⟩ ∗
        l.[fmt.wrapError, go!"err"] ↦□ GoInterface.ok e }} := by
  obtain ⟨-, ds, hds, hargs⟩ := hwf
  obtain ⟨ds', j, hds', hj, hjx⟩ := hw
  rw [hds] at hds'
  cases hds'
  iintro %Φ ⟨#Hpkg, Hsl, Hbs, #Herrs⟩ HΦ
  ihave #He := BigSepL.bigSepL_mem (Φ := fun e => errOk (GF := GF) e) he $$ Herrs
  ihave %hm : ⌜methodSet e.ty !! go!"Error" = some _root_.Perennial.fmt.noArgStringSig⌝ $$ [He]
  · iunfold errOk at He; icases He with ⟨%h, -⟩; ipureintro; exact h.2
  ihave Hargs := fmt.argsOkAtB_of_errArgsAtB (GF := GF) B errs ds args hargs $$ Herrs
  ihave Hok : _root_.Perennial.fmt.argsOkB (GF := GF) B fmt.errorfVerbs format args $$ [Hargs]
  · unfold _root_.Perennial.fmt.argsOkB
    iright; iexists ds
    isplitr
    · ipureintro; exact hds
    · iexact Hargs
  wp_apply (_root_.Perennial.fmt.wp_Errorf_bytes B dqb format args_sl args (DFrac.own 1))
    $$ [$Hpkg $Hsl $Hbs $Hok] as %err ⟨-, Hbs, %s, -, Herr⟩
  iunfold _root_.Perennial.fmt.errorfErr at Herr
  icases Herr with ⟨%hp, #HE, Hw⟩
  simp only [hds, hj, hjx, Option.getD_some, fmt.asError_errOk e hm]
  icases Hw with ⟨%l, %hl, -, #Hc⟩
  subst hl
  iapply HΦ
  iframe Hc Hbs
  unfold errOk
  isplitr
  · ipureintro; exact ⟨hp.2.1, hp.2.2.1⟩
  imodintro
  iintro %Ψ HΨ
  iapply HE
  inext
  iapply HΨ

end lemmas

end EtcdGrove
end Perennial
