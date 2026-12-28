/-
**`Sprintf(text + "%" + verb, x)`, one argument under one directive, from what printing the argument needs**: Perennial's
`fmt.Sprintf.spec` fixes the arguments it covers (`fmt.isArg`), and its `doPrintf` proof takes `printArg`'s spec at
those arguments only. `fmt.Sprintf.wp_proofOne` takes instead the triple of the one call `p.printArg(x, verb)` the format
makes (`fmt.pp.printsArg`), with whatever resource `R` it reads, so that an argument `isArg` does not have (a `[]string`)
needs only that call proved. It says nothing of the text: the result is some string. The proof is that of
`fmt.pp.doPrintf` (Perennial) at this format. Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Perennial.Proof.fmt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

open fmt in
/-- `p.printArg(x, verb)`, as `doPrintf` calls it for `%verb`, appends some string, reading `R`. -/
def fmt.pp.printsArg (x : GoInterface) (verb : w8) (R : IProp GF) : Prop :=
  ∀ (p : Loc) (bs : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs noFlags (W64 0) (W64 0) ∗ R }}
      (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printArg")) (Val #x)) (Val #(W32 (uint.nat verb))))
    {{ RET #(); ∃ o : GoString, isPrinter p (bs ++ o) noFlags (W64 0) (W64 0) ∗ R }}

open fmt in
set_option maxHeartbeats 4000000 in
theorem fmt.pp.doPrintf.wp_proofOne {x : GoInterface} {verb : w8} {R : IProp GF} (h : fmt.pp.printsArg x verb R)
    (hverb : DirVerb verb) (p : Loc) (bs text format : GoString) (args_sl : GoSlice) (dq : DFrac) (htext : W8 37 ∉ text)
    (hformat : text ++ [W8 37, verb] = format) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinterAny p bs ∗ args_sl ↦*{dq} [x] ∗ R }}
      (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"doPrintf")) (Val #format)) (Val #args_sl))
    {{ RET #(); ∃ out : GoString, isPrinterAny p (bs ++ out) ∗ args_sl ↦*{dq} [x] ∗ R }} := by
  wp_start as ⟨Hp, Hargs, HR⟩
  unfold isPrinterAny isPrinter
  icases Hp with ⟨%Hpnn, %F0, %wid0, %prec0, %x0, Hp⟩
  unfold isPrinterA
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, Hval, ⟨%reord, Hreord⟩, Hgood, Hpanicking, Herroring, Hwrap, Hwe⟩
  ihave %Hsllen0 := ownSlice_len $$ Hargs
  have Hsllen : sint.Z args_sl.len = 1 := by
    have h1 : ([x] : List GoInterface).length = 1 := rfl
    rw [h1] at Hsllen0
    word
  clear Hsllen0
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hflen
  have hfl : format.length = text.length + 2 := by rw [← hformat]; simp
  ihave Hp : isPrinterA p x0 bs F0 wid0 prec0 $$ [Hbuf Hfmt Hib Harg Hval Hreord Hgood Hpanicking Herroring Hwrap Hwe]
  · unfold isPrinterA
    iframe
  ihave HI : (∃ (i argNum : w64) (od : GoString) (F : fmtFlags) (wid prec : w64) (y : GoInterface),
      "i" ∷ i_ptr ↦ i ∗ "argNum" ∷ argNum_ptr ↦ argNum ∗ "afterIndex" ∷ afterIndex_ptr ↦ false ∗
      "Hp" ∷ isPrinterA p y (bs ++ od) F wid prec ∗
      "%Hinv" ∷ ⌜(i = W64 0 ∧ argNum = W64 0) ∨ (sint.Z i = format.length ∧ argNum = W64 1)⌝ : IProp GF)
      $$ [i argNum afterIndex Hp]
  · iexists W64 0, W64 0, [], F0, wid0, prec0, x0
    simp only [List.append_nil]
    iframe
    ipureintro
    simp
  irename «end» => Hend
  wp_for HI
  cleanup_bool_decide
  wp_if_destruct
  · -- the directive
    obtain ⟨rfl, rfl⟩ : i = W64 0 ∧ argNum = W64 0 := by
      rcases Hinv with h | ⟨h, _⟩
      · exact h
      · exfalso; word
    unfold isPrinterA
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, Hval, Hreord, ⟨%gd, Hgood⟩, Hpanicking, Herroring, Hwrap, Hwe⟩
    wp_auto
    have hsplit : format.drop 0 = text ++ [W8 37, verb] := by rw [← hformat]; rfl
    have hhead : ∀ c, ([W8 37, verb] : GoString).head? = some c → c = W8 37 := by
      intro c hc; simp at hc; exact hc.symm
    ihave HJ : (∃ j : w64, "i" ∷ i_ptr ↦ j ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.nat j ≤ text.length⌝ : IProp GF) $$ [i]
    · iexists (W64 0); iframe; ipureintro; exact ⟨by word, by word⟩
    wp_for HJ
    have hj0 : 0 ≤ sint.Z j := Hj.1
    wp_join (Q := fun v => iprop(⌜v = #(decide (sint.nat j < text.length))⌝ ∗
        "format" ∷ format_ptr ↦ format ∗ "i" ∷ i_ptr ↦ j)) at (if: _ then _ else _) with [format i]
    · wp_if_destruct
      · list_elem format (sint.nat j) as b
        simp only [hj0, ite_true, Hb_lookup]
        wp_auto
        iframe
        ipureintro
        rw [fmt.scan_byte (i := 0) hsplit htext hhead (by word) (by simpa using Hj.2) Hb_lookup, Nat.zero_add]
      · exfalso; word
    iintro ⟨%hv, format, i⟩
    subst hv
    cleanup_bool_decide
    wp_if_destruct
    · wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      constructor <;> word
    have hjL : sint.nat j = text.length := by omega
    clear Hj
    wp_join iprop("Hbuf" ∷ bufferOwn (p.[pp, go!"buf"]) (bs ++ (od ++ text)) ∗
        "format" ∷ format_ptr ↦ format ∗ "i" ∷ i_ptr ↦ j ∗ "lasti" ∷ lasti_ptr ↦ W64 0 ∗ "p" ∷ p_ptr ↦ p)
      with [Hbuf format i lasti p] as ⟨Hbuf, format, i, lasti, p⟩
    · have hsl : (format.drop (sint.nat (W64 0))).take (sint.nat j - sint.nat (W64 0)) = text := by
        rw [show sint.nat (W64 0) = 0 by word, hsplit, hjL, Nat.sub_zero, List.take_left]
      have hsl0 : List.take (sint.nat j - 0) (List.drop 0 format) = text := hsl
      simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z j ∧ sint.Z j ≤ format.length from
        ⟨by word, by word, by word⟩, _root_.and_self, ite_true, hsl0]
      wp_auto
      wp_apply fmt.buffer.wp_writeString $$ Hbuf as Hbuf
      rw [List.append_assoc]
      wp_join_done
    · have : text = [] := by
        apply List.eq_nil_of_length_eq_zero; word
      rw [this, List.append_nil]
      iframe
    wp_if_destruct
    · exfalso; word
    have hdropj : format.drop (sint.nat j) = [W8 37, verb] := by
      rw [hjL, ← hformat, List.drop_left]
    have hf1 : format[sint.nat j + 1]? = some verb := by
      rw [← List.getElem?_drop, hdropj]; rfl
    wp_apply fmt.fmt.wp_clearflags $$ Hfmt as Hfmt
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have hj1z : 0 ≤ sint.Z (j + W64 1) := by word
    wp_for
    cleanup_bool_decide
    wp_if_destruct; rotate_left
    · exfalso; word
    simp only [hj1z, ite_true, hj1, hf1]
    wp_auto
    obtain ⟨h35, h48, h43, h45, h32, h119, h37, h46, h42, h91, h97, h122, h128, hnd⟩ := fmt.verb_bytes hverb
    have hanz : sint.Z (W64 0) < sint.Z args_sl.len := by word
    rw [decide_eq_false h35]; wp_auto
    rw [decide_eq_false h48]; wp_auto
    rw [decide_eq_false h43]; wp_auto
    rw [decide_eq_false h45]; wp_auto
    rw [decide_eq_false h32]; wp_auto
    rw [decide_eq_true h97]; wp_auto
    rw [decide_eq_true h122]; wp_auto
    rw [decide_eq_true hanz]; wp_auto
    rw [decide_eq_false h119]; wp_auto
    unfold fmtOwn
    icases Hfmt with ⟨Hfbuf, Hflags, Hwid, Hprec⟩
    wp_join iprop("Hflags" ∷ p.[pp, go!"fmt"].[fmt.fmt, go!"fmtFlags"] ↦ noFlags ∗ "p" ∷ p_ptr ↦ p)
      with [Hflags p] as ⟨Hflags, p⟩
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z args_sl.len from ⟨by word, hanz⟩]
    wp_apply (wp_load_slice_index args_sl (sint.Z (W64 0)) [x] dq x (by word)) $$ [Hargs] as Hargs
    · iframe; ipureintro; rfl
    rw [show W32 (uint.Z verb) = W32 ((uint.nat verb : Nat) : Int) by word]
    ihave Hpr : isPrinter p (bs ++ (od ++ text)) noFlags (W64 0) (W64 0) $$
        [Hbuf Hfbuf Hflags Hwid Hprec Hib Harg Hval Hreord Hgood Hpanicking Herroring Hwrap Hwe]
    · unfold isPrinter isPrinterA fmtOwn
      iexists y
      iframe
    wp_apply (h p (bs ++ (od ++ text))) $$ [Hpr HR] as ⟨%o, Hp, HR⟩
    · iframe
    iunfold isPrinter at Hp
    icases Hp with ⟨%x', Hp⟩
    wp_for_post
    wp_for_post
    ihave Hp : isPrinterA p x' (bs ++ (od ++ text ++ o)) noFlags (W64 0) (W64 0) $$ [Hp]
    · iExactEq Hp; simp
    iframe
    iexists (j + W64 1 + W64 1), (W64 1), od ++ text ++ o
    iexists _, _, _, _
    iframe
    isplitl [Hp]
    · iExactEq Hp; rfl
    ipureintro
    exact Or.inr ⟨by word, rfl⟩
  · -- the end of the format
    have hn : argNum = W64 1 := by
      rcases Hinv with ⟨h, _⟩ | ⟨_, h⟩
      · exfalso; subst h; word
      · exact h
    subst hn
    unfold isPrinterA
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, Hval, ⟨%reord', Hreord⟩, Hgood, Hpanicking, Herroring, Hwrap, Hwe⟩
    have hlt : ¬ sint.Z (W64 1) < sint.Z args_sl.len := by word
    cases reord' <;> wp_auto
    · rw [decide_eq_false hlt]
      wp_auto
      iapply HΦ
      iexists od
      iframe
      ipureintro; exact Hpnn
    · iapply HΦ
      iexists od
      iframe
      ipureintro; exact Hpnn

open fmt in
/-- **`fmt.Sprintf(text + "%" + verb, x)`** returns some string, and gives back what printing `x` reads. -/
theorem fmt.Sprintf.wp_proofOne {x : GoInterface} {verb : w8} {R : IProp GF} (h : fmt.pp.printsArg x verb R)
    (hverb : DirVerb verb) (text : GoString) (args_sl : GoSlice) (dq : DFrac) (htext : W8 37 ∉ text) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} [x] ∗ R }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(text ++ [W8 37, verb]))) (Val #args_sl))
    {{ (s : GoString), RET #s; args_sl ↦*{dq} [x] ∗ R }} := by
  wp_start as ⟨Hsl, HR⟩
  wp_auto
  wp_apply fmt.wp_newPrinter as %p Hp
  wp_apply fmt.pp.doPrintf.wp_proofOne h hverb p [] text _ args_sl dq htext rfl $$ [Hp Hsl HR] as ⟨%out, Hp, Hsl, HR⟩
  · iframe
  unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA fmt.bufferOwn
  icases Hp with ⟨%hnn, %F, %wid, %prec, %x', ⟨%sl, Hb, Hbs, Hcap⟩, Hrest⟩
  wp_auto
  wp_apply wp_bytes_to_string sl ([] ++ out) (DFrac.own 1) $$ Hbs as Hbs
  wp_apply fmt.pp.wp_free p ([] ++ out) $$ [Hb Hbs Hcap Hrest]
  · iframe
    unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA fmt.bufferOwn
    isplitr
    · ipureintro; exact hnn
    iexists F, wid, prec, x'
    iframe
  iapply HΦ
  iframe

end proof

end Perennial
