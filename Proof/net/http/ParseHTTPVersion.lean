/-
The proof of `http.ParseHTTPVersion` over `strings.HasPrefix` and `strconv.ParseUint`.
-/
module

public import Spec.net.http.ParseHTTPVersion
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Spec.strconv.ParseUint
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

/-- `net/http` initialized `strings` and `strconv`. -/
theorem http.strings_init :
    isPkgInit (PROP := IProp GF) pkg_id.net.http ⊢ isPkgInit pkg_id.strings ∗ isPkgInit pkg_id.strconv := by
  refine (isPkgInit_unfold_deps (PROP := IProp GF) pkg_id.net.http).trans ?_
  show iprop(isPkgInit pkg_id.context ∗ isPkgInit pkg_id.crypto.tls ∗ isPkgInit pkg_id.io ∗ isPkgInit pkg_id.net.url ∗
    isPkgInit pkg_id.strings ∗ isPkgInit pkg_id.sync ∗ isPkgInit pkg_id.sync.atomic ∗ isPkgInit pkg_id.time ∗
    isPkgInit pkg_id.net ∗ isPkgInit pkg_id.mime.multipart ∗ isPkgInit pkg_id.net.textproto ∗
    isPkgInit pkg_id.strconv ∗ isPkgInit pkg_id.container.list ∗ True) ⊢ _
  iintro ⟨-, -, -, -, H1, -, -, -, -, -, -, H2, -⟩
  iframe

/-- `ParseUint` of one byte, in base 10: a digit. -/
theorem http.parseUint_digit (c : w8) :
    (∃ x : Nat, x ≤ 9 ∧ c = W8 (48 + x : Nat) ∧ internal.strconv.parseUint [c] 10 0 = .ok x) ∨
    ((¬ ∃ x : Nat, x ≤ 9 ∧ c = W8 (48 + x : Nat)) ∧ internal.strconv.parseUint [c] 10 0 = .errSyntax) := by
  rw [internal.strconv.parseUint_of_ne (by simp)]
  by_cases h : 48 ≤ uint.nat c ∧ uint.nat c ≤ 57
  · left
    refine ⟨uint.nat c - 48, by omega, by word, ?_⟩
    have hd : internal.strconv.digitVal c = some (uint.nat c - 48) := by
      unfold internal.strconv.digitVal; rw [ite_eq_left h]
    rw [internal.strconv.parseDigits_cons_ok hd (by omega) (by simp [internal.strconv.effBitSize]; omega)]
    simp [internal.strconv.parseDigits]
  · right
    refine ⟨fun ⟨x, hx, hc⟩ => h (by subst hc; word), ?_⟩
    rcases hd : internal.strconv.digitVal c with _ | d
    · exact internal.strconv.parseDigits_cons_none hd
    · refine internal.strconv.parseDigits_cons_ge hd ?_
      unfold internal.strconv.digitVal at hd
      rw [ite_eq_right h] at hd
      split at hd
      · cases hd; omega
      · cases hd

theorem http.ParseHTTPVersion.wp_proof (wp_HasPrefix : strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_ParseUint : strconv.ParseUint.spec (GF := GF) (hG := hG)) :
    http.ParseHTTPVersion.spec (GF := GF) (hG := hG) := by
  intro vers
  wp_start as #Hpkg
  ihave ⟨#Hstr, #Hconv⟩ := http.strings_init $$ Hpkg
  wp_auto
  by_cases h1 : vers = go!"HTTP/1.1"
  · subst h1
    simp (config := { decide := true }) only
    wp_auto
    iapply HΦ; ipureintro
    exact .inl ⟨rfl, 1, 1, ⟨by decide, by decide, by decide⟩, rfl, rfl⟩
  by_cases h0 : vers = go!"HTTP/1.0"
  · subst h0
    simp (config := { decide := true }) only
    wp_auto
    iapply HΦ; ipureintro
    exact .inl ⟨rfl, 1, 0, ⟨by decide, by decide, by decide⟩, rfl, rfl⟩
  simp only [decide_eq_false h1]
  wp_auto
  simp only [decide_eq_false h0]
  wp_auto
  wp_apply wp_HasPrefix $$ Hstr
  try wp_auto
  have hno : ∀ {x y : Nat}, http.isVersion vers x y → go!"HTTP/" <+: vers ∧ vers.length = 8 := by
    rintro x y ⟨-, -, h⟩; subst h; exact ⟨List.prefix_append _ _, rfl⟩
  wp_if_destruct
  rotate_left
  · iapply HΦ; ipureintro
    exact .inr ⟨rfl, rfl, rfl, fun ⟨x, y, h⟩ => Hif (hno h).1⟩
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len vers with %Hl
  wp_if_destruct
  rotate_left
  · iapply HΦ; ipureintro
    refine .inr ⟨rfl, rfl, rfl, fun ⟨x, y, h⟩ => Hif (by rw [(hno h).2]; rfl)⟩
  -- eight bytes
  have hlen : vers.length = 8 := by word
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : w8, vers = go!"HTTP/" ++ [a, b, c] := by
    obtain ⟨t, rfl⟩ := ‹_ <+: vers›
    match t, hlen with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have hv : ∀ x y : Nat, http.isVersion (go!"HTTP/" ++ [a, b, c]) x y →
      x ≤ 9 ∧ a = W8 (48 + x : Nat) ∧ b = W8 46 ∧ y ≤ 9 ∧ c = W8 (48 + y : Nat) := by
    rintro x y ⟨hx, hy, h⟩
    simp only [List.append_cancel_left_eq, List.cons.injEq] at h
    exact ⟨hx, h.1, h.2.1, hy, h.2.2.1⟩
  have hx6 : (go!"HTTP/" ++ [a, b, c])[6]? = some b := rfl
  have h56 : List.take (6 - 5) (List.drop 5 (go!"HTTP/" ++ [a, b, c])) = [a] := rfl
  have h78 : List.take (8 - 7) (List.drop 7 (go!"HTTP/" ++ [a, b, c])) = [c] := rfl
  rw [hx6]
  wp_auto
  wp_if_destruct
  rotate_left
  · iapply HΦ; ipureintro
    exact .inr ⟨rfl, rfl, rfl, fun ⟨x, y, h⟩ => Hif (hv x y h).2.2.1⟩
  rw [h56]
  wp_apply wp_ParseUint [a] (W64 10) (W64 0) (by decide) (by decide) (by decide) (by decide) $$ Hconv as %maj %e1 Hr1
  rcases http.parseUint_digit a with ⟨x, hx, ha, hp⟩ | ⟨hna, hp⟩
  rotate_left
  · -- the major version is no digit
    rw [hp]
    simp only
    iunfold strconv.numErrorOf at Hr1
    icases Hr1 with ⟨-, %l, %e, %he, -⟩
    subst he
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ; ipureintro
    exact .inr ⟨rfl, rfl, rfl, fun ⟨x, y, h⟩ => hna ⟨x, (hv x y h).1, (hv x y h).2.1⟩⟩
  rw [hp]
  simp only
  icases Hr1 with %h
  obtain ⟨rfl, rfl⟩ := h
  wp_auto
  rw [h78]
  wp_apply wp_ParseUint [c] (W64 10) (W64 0) (by decide) (by decide) (by decide) (by decide) $$ Hconv as %min %e2 Hr2
  rcases http.parseUint_digit c with ⟨y, hy, hc, hp2⟩ | ⟨hnc, hp2⟩
  rotate_left
  · -- the minor version is no digit
    rw [hp2]
    simp only
    iunfold strconv.numErrorOf at Hr2
    icases Hr2 with ⟨-, %l, %e, %he, -⟩
    subst he
    simp only
    wp_auto
    iapply HΦ; ipureintro
    exact .inr ⟨rfl, rfl, rfl, fun ⟨x, y, h⟩ => hnc ⟨y, (hv x y h).2.2.2.1, (hv x y h).2.2.2.2⟩⟩
  rw [hp2]
  simp only
  icases Hr2 with %h
  obtain ⟨rfl, rfl⟩ := h
  wp_auto
  iapply HΦ; ipureintro
  exact .inl ⟨rfl, x, y, ⟨hx, hy, by rw [ha, hc]⟩, rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
