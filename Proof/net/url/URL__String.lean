/-
The proof of `URL.String.spec` (`Spec/net/url/URL__String.lean`), over `escape`, `URL.EscapedPath`,
`Userinfo.Username`/`Password` and Perennial's `strings.Builder`.
-/
module

public import Spec.net.url.URL__String
public import Spec.net.url.URL__EscapedPath
public import Spec.net.url.escape
public import Spec.net.url.Userinfo__Username
public import Spec.net.url.Userinfo__Password
public import Perennial.Spec.strings.Builder__Grow
public import Perennial.Spec.strings.Builder__WriteByte
public import Perennial.Spec.strings.Builder__WriteString
public import Perennial.Spec.strings.Builder__Len
public import Perennial.Spec.strings.Builder__String
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len wp_string_len_maxAddr)

namespace net.url

/-- `escape` at most triples a string. -/
theorem escapeF_length_le (l : List w8) (mode : w8) : (escapeF l mode).length ≤ 3 * l.length := by
  induction l with
  | nil => simp [escapeF]
  | cons c l ih =>
    unfold escapeF at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    split <;> (try split) <;> (try simp only [List.length_cons, List.length_nil]) <;> omega

theorem w64_len_ne_zero (l : List w8) (h1 : l ≠ []) (h2 : l.length < 2 ^ 63) :
    W64 (l.length : Int) ≠ W64 0 := by
  have : 0 < l.length := List.length_pos_iff.mpr h1
  intro h
  have := congrArg (fun w : w64 => w.toNat) h
  word

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]
variable [package_sem_strings : _root_.Perennial.strings.Assumptions]

set_option hygiene false in
/-- Evaluate the branches the premises decide. -/
local macro "ustep" : tactic => `(tactic| (
  repeat (simp only [hO, hU, hOH, hF, hS, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte]; wp_auto)))

/-- Rewrite a `decide` the hypotheses settle (each `h : P` or `h : ¬P`). -/
syntax "dec_step" "[" term,* "]" : tactic
macro_rules
  | `(tactic| dec_step [$hs,*]) => do
    let mut t ← `(tactic| simp only [Bool.not_true, Bool.not_false, ↓reduceIte])
    for h in hs.getElems do
      t ← `(tactic| first | simp only [decide_eq_true $h] | simp only [decide_eq_false $h] | ($t:tactic))
    return t

theorem URL.String.wp_proof
    (wp_Username : Userinfo.Username.spec (GF := GF) (hG := hG))
    (wp_Password : Userinfo.Password.spec (GF := GF) (hG := hG))
    (wp_escape : escape.spec (GF := GF) (hG := hG))
    (wp_EscapedPath : URL.EscapedPath.spec (GF := GF) (hG := hG))
    (wp_Grow : _root_.Perennial.strings.Builder.Grow.spec (GF := GF) (hG := hG))
    (wp_WriteByte : _root_.Perennial.strings.Builder.WriteByte.spec (GF := GF) (hG := hG))
    (wp_WriteString : _root_.Perennial.strings.Builder.WriteString.spec (GF := GF) (hG := hG))
    (wp_Len : _root_.Perennial.strings.Builder.Len.spec (GF := GF) (hG := hG))
    (wp_String : _root_.Perennial.strings.Builder.String.spec (GF := GF) (hG := hG)) :
    URL.String.spec (GF := GF) (hG := hG) := by
  intro p dq u hS hO hU hOH hF
  wp_start as Hp
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  wp_auto
  wp_apply wp_string_len_maxAddr as %HlS
  ustep
  wp_apply wp_Username null (DFrac.own 1) (Userinfo.mk [] [] false)
  · simp only [↓reduceIte]; itrivial
  simp only [↓reduceIte]
  iintro -
  wp_auto
  wp_apply wp_Password null (DFrac.own 1) (Userinfo.mk [] [] false)
  · simp only [↓reduceIte]; itrivial
  simp only [↓reduceIte]
  iintro -
  wp_auto
  wp_apply wp_string_len_maxAddr as %Hl1
  wp_apply wp_string_len_maxAddr as %Hl2
  wp_apply wp_string_len_maxAddr as %HlH
  wp_apply wp_string_len_maxAddr as %HlP
  wp_apply wp_string_len_maxAddr as %HlQ
  wp_apply wp_string_len_maxAddr as %HlF
  ihave Hb := strings.ownBuilder_zero buf_ptr $$ buf
  wp_apply wp_Grow buf_ptr [] _ $$ [$Hb] as Hb
  · ipureintro; unfold maxAddr at HlS HlH HlP HlQ HlF
    simp only [List.length_nil, Int.natCast_zero, Int.zero_add]
    constructor <;> word
  ustep
  wp_apply wp_WriteString buf_ptr [] u.Scheme' $$ [$Hb] as Hb
  wp_apply wp_WriteByte buf_ptr _ (W8 58) $$ [$Hb] as Hb
  ustep
  wp_join iprop(strings.ownBuilder buf_ptr ([] ++ u.Scheme' ++ [W8 58] ++
      (if u.Host' ≠ [] ∨ u.Path' ≠ [] then go!"//" else [])) ∗
      typedPointsto (structFieldRef URL go!"Path" p) u.Path' dq ∗
      typedPointsto (structFieldRef URL go!"User" p) null dq ∗ u_ptr ↦ p)
    at next with [Hb Path User u] as ⟨Hb, Path, User, u⟩
  · by_cases hH : u.Host' = [] <;> by_cases hP : u.Path' = [] <;>
    · repeat (dec_step [hH, hP]; wp_auto)
      try wp_apply wp_WriteString buf_ptr _ _ $$ [$Hb] as Hb
      simp only [hH, hP, ne_eq, not_true_eq_false, not_false_eq_true, or_false, false_or, or_true,
        true_or, ↓reduceIte, List.append_nil]
      wp_join_done
  wp_join iprop(strings.ownBuilder buf_ptr (([] ++ u.Scheme' ++ [W8 58] ++
      (if u.Host' ≠ [] ∨ u.Path' ≠ [] then go!"//" else [])) ++ escapeF u.Host' mHost))
    at next with [Hb h] as Hb
  · by_cases hH : u.Host' = []
    · rw [decide_eq_true hH]
      wp_auto
      rw [hH]
      simp only [escapeF, List.flatMap_nil, List.append_nil]
      wp_join_done
    · rw [decide_eq_false hH]
      wp_auto
      wp_apply wp_escape u.Host' mHost (by decide)
      wp_apply wp_WriteString buf_ptr _ _ $$ [$Hb] as Hb
      wp_join_done
  ihave Hp : (p ↦{dq} u) $$ [Scheme Opaque User Host Path Fragment RawQuery RawPath RawFragment
      ForceQuery OmitHost]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef, hO, hU, hOH, hF]
    iframe
  wp_apply wp_EscapedPath p dq u $$ [$Hp] as Hp
  iStructNamed Hp
  ustep
  wp_join iprop(strings.ownBuilder buf_ptr ((([] ++ u.Scheme' ++ [W8 58] ++
      (if u.Host' ≠ [] ∨ u.Path' ≠ [] then go!"//" else [])) ++ escapeF u.Host' mHost) ++
      (if escapedPathF u.RawPath' u.Path' ≠ [] ∧ (escapedPathF u.RawPath' u.Path').head? ≠ some (W8 47) ∧
        u.Host' ≠ [] then go!"/" else [])) ∗
      path_ptr ↦ escapedPathF u.RawPath' u.Path' ∗
      typedPointsto (structFieldRef URL go!"Host" p) u.Host' dq ∗ u_ptr ↦ p)
    at next with [Hb path Host u] as ⟨Hb, path, Host, u⟩
  · generalize escapedPathF u.RawPath' u.Path' = ep
    rcases ep with _ | ⟨c, rest⟩
    · simp only [decide_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, List.append_nil]
      wp_auto
      wp_join_done
    · simp only [reduceCtorEq, decide_false, Bool.not_false, ↓reduceIte]
      wp_auto
      by_cases hc : c = W8 47 <;> by_cases hH : u.Host' = [] <;>
      · repeat (dec_step [hc, hH]; wp_auto)
        try wp_apply wp_WriteByte buf_ptr _ _ $$ [$Hb] as Hb
        simp only [hc, hH, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, List.head?_cons,
          Option.some.injEq, true_and, and_true, and_false, false_and, ↓reduceIte, List.append_nil,
          List.append_assoc]
        wp_join_done
  wp_apply wp_Len buf_ptr _ $$ [$Hb] as Hb
  have hE := escapeF_length_le u.Host' mHost
  unfold maxAddr at HlS HlH
  rw [decide_eq_false (w64_len_ne_zero _ ?ne ?lt)]
  case ne => simp [hS]
  case lt =>
    simp only [List.length_append, List.length_nil, List.length_cons]
    split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega
  wp_auto
  ustep
  wp_apply wp_WriteString buf_ptr _ _ $$ [$Hb] as Hb
  wp_join iprop(strings.ownBuilder buf_ptr (((([] ++ u.Scheme' ++ [W8 58] ++
      (if ¬u.Host' = [] ∨ ¬u.Path' = [] then go!"//" else [])) ++ escapeF u.Host' mHost ++
      (if ¬escapedPathF u.RawPath' u.Path' = [] ∧ ¬(escapedPathF u.RawPath' u.Path').head? = some (W8 47) ∧
        ¬u.Host' = [] then go!"/" else [])) ++ escapedPathF u.RawPath' u.Path') ++
      (if u.ForceQuery' = true ∨ u.RawQuery' ≠ [] then go!"?" ++ u.RawQuery' else [])) ∗
      typedPointsto (structFieldRef URL go!"ForceQuery" p) u.ForceQuery' dq ∗
      typedPointsto (structFieldRef URL go!"RawQuery" p) u.RawQuery' dq ∗ u_ptr ↦ p)
    at next with [Hb ForceQuery RawQuery u] as ⟨Hb, ForceQuery, RawQuery, u⟩
  · cases hfq : u.ForceQuery' <;> by_cases hq : u.RawQuery' = [] <;> wp_auto <;>
    · repeat (dec_step [hq]; wp_auto)
      try wp_apply wp_WriteByte buf_ptr _ _ $$ [$Hb] as Hb
      try wp_apply wp_WriteString buf_ptr _ _ $$ [$Hb] as Hb
      simp only [hq, ne_eq, not_true_eq_false, not_false_eq_true, or_false, false_or, or_true,
        true_or, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
      wp_join_done
  wp_apply wp_String buf_ptr _ $$ [$Hb] as Hb
  have h58 : (go!":" : GoString) = [W8 58] := rfl
  simp only [urlStringF, ne_eq, List.nil_append, List.append_assoc, h58]
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, hO, hU, hOH, hF]
  iframe

end proof

end net.url
end Perennial
