/-
**Proved** (2026-12-23, #102; a trust-boundary axiom before, with the same statement): `(*Event).Float64(k, x)`, with the event's
token, returns its receiver with the token (the field `EventSpecs.Event_Float64` of `Spec.lean`). As `Event__Str.lean`: on a `nil`
event at once; otherwise it appends the key (`internal/json`'s `AppendKey`) and `x` to the event's buffer, which only the token's holder
uses (`eventTok`, `EventTok.lean`): `"NaN"`, `"+Inf"` and `"-Inf"` quoted, any other value by `strconv.AppendFloat(dst, x, 'f', -1, 64)`.
-/
module

public import Rabia.Proof.github_com.rs.zerolog.EventTok
public import Rabia.Proof.github_com.rs.zerolog.internal.json.AppendString
public import Perennial.Spec.math.IsNaN
public import Perennial.Spec.math.IsInf
public import Perennial.Spec.strconv.AppendFloat

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.rs.zerolog.Assumptions]

/-- `internal/json`'s `appendFloat` at 64 bits: `"NaN"`, `"+Inf"`, `"-Inf"` quoted, else the shortest `'f'` form. -/
private theorem appendFloat64
    (wp_IsNaN : math.IsNaN.spec (GF := GF) (hG := hG)) (wp_IsInf : math.IsInf.spec (GF := GF) (hG := hG))
    (wp_AppendFloat : strconv.AppendFloat.spec (GF := GF) (hG := hG))
    (e : github_com.rs.zerolog.internal.json.Encoder) (dst : GoSlice) (bs : List w8) (x : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.rs.zerolog.internal.json ∗
        dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (Val (e @!! github_com.rs.zerolog.internal.json.Encoder.ty @!! go!"AppendFloat64")) (Val #dst)) (Val #x))
    {{ (dst' : GoSlice), RET #dst';
        ∃ q : List w8, dst' ↦* (bs ++ q) ∗ ownSliceCap w8 dst' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_IsNaN
  generalize float64IsNaN x = b1
  cases b1
  rotate_left
  · wp_auto
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hsl] as %d3 ⟨Hb, Hcap, -⟩
    iapply HΦ; iexists _; iframe
  wp_auto
  wp_apply wp_IsInf as %bI -
  cases bI
  rotate_left
  · wp_auto
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hsl] as %d3 ⟨Hb, Hcap, -⟩
    iapply HΦ; iexists _; iframe
  wp_auto
  wp_apply wp_IsInf as %bI -
  cases bI
  rotate_left
  · wp_auto
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hsl] as %d3 ⟨Hb, Hcap, -⟩
    iapply HΦ; iexists _; iframe
  wp_auto
  wp_apply wp_AppendFloat _ _ _ $$ [$Hb $Hcap] as %d' ⟨%q, Hb, Hcap, -⟩
  iapply HΦ; iexists q; iframe

theorem github_com.rs.zerolog.Event.Float64.wp_proof
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_IsNaN : math.IsNaN.spec (GF := GF) (hG := hG)) (wp_IsInf : math.IsInf.spec (GF := GF) (hG := hG))
    (wp_AppendFloat : strconv.AppendFloat.spec (GF := GF) (hG := hG)) :
  ∀ (e : Loc) (k : GoString) (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.rs.zerolog ∗ github_com.rs.zerolog.eventTok e }}
      (App (App (Val (e @!! go.GoType.PointerType github_com.rs.zerolog.Event.ty @!! go!"Float64")) (Val #k)) (Val #x))
    {{ RET #e; github_com.rs.zerolog.eventTok e }} := by
  intro e k x
  wp_start as Htok
  ihave #Hi := github_com.rs.zerolog.zerologInit_access $$ Hpkg
  unfold github_com.rs.zerolog.eventTok
  icases Htok with (%Hnull | ⟨%v, %bs, %w, He, Hb, Hcap, %Hne, #HD, %Hv⟩)
  · subst Hnull
    wp_auto
    iapply HΦ
    ileft
    ipureintro; rfl
  · icases typedPointsto_not_null_dup _ _ _ $$ He with ⟨He, %Hnn⟩
    wp_auto
    rw [decide_eq_false Hnn]
    unfold github_com.rs.zerolog.zerologInit
    icases Hi with ⟨-, -, -, #Henc, -, -, -⟩
    wp_auto
    wp_apply (github_com.rs.zerolog.internal.json.Encoder.AppendKey.wp_proof wp_DecodeRuneInString) $$ [$Hb $Hcap]
      as %d1 ⟨%q1, Hb, Hcap⟩
    · exact Hne
    try wp_auto
    wp_apply (appendFloat64 wp_IsNaN wp_IsInf wp_AppendFloat) $$ [$Hb $Hcap] as %d2 ⟨%q2, Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iright
    iexists _, bs ++ q1 ++ q2, w
    iframe He Hb Hcap HD
    ipureintro
    exact ⟨by simp [Hne], Hv⟩

end proof

end Perennial
