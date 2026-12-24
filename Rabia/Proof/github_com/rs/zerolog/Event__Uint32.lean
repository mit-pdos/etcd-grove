/-
**Proved** (2026-12-23, #102; a trust-boundary axiom before, with the same statement): `(*Event).Uint32(k, x)`, with the event's token,
returns its receiver with the token (the field `EventSpecs.Event_Uint32` of `Spec.lean`). As `Event__Str.lean`: on a `nil` event at
once; otherwise it appends the key (`internal/json`'s `AppendKey`) and the decimal digits of `x` (`strconv.AppendUint`) to the event's
buffer, which only the token's holder uses (`eventTok`, `EventTok.lean`).
-/
module

public import Rabia.Proof.github_com.rs.zerolog.EventTok
public import Rabia.Proof.github_com.rs.zerolog.internal.json.AppendString
public import Perennial.Spec.strconv.AppendUint

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.rs.zerolog.Assumptions]

/-- `internal/json`'s `Encoder.AppendUint32` is `strconv.AppendUint`. -/
private theorem appendUint32
    (wp_AppendUint : strconv.AppendUint.spec (GF := GF) (hG := hG)) (e : github_com.rs.zerolog.internal.json.Encoder)
    (dst : GoSlice) (bs : List w8) (b : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.rs.zerolog.internal.json ∗
        dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (Val (e @!! github_com.rs.zerolog.internal.json.Encoder.ty @!! go!"AppendUint32")) (Val #dst)) (Val #b))
    {{ (dst' : GoSlice), RET #dst';
        ∃ q : List w8, dst' ↦* (bs ++ q) ∗ ownSliceCap w8 dst' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_apply wp_AppendUint _ _ _ (W64 10) (by decide) (by decide) $$ [$Hb $Hcap] as %d ⟨Hb, Hcap, -⟩
  try wp_auto
  iapply HΦ
  iexists _
  iframe Hb Hcap

theorem github_com.rs.zerolog.Event.Uint32.wp_proof
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_AppendUint : strconv.AppendUint.spec (GF := GF) (hG := hG)) :
  ∀ (e : Loc) (k : GoString) (x : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.rs.zerolog ∗ github_com.rs.zerolog.eventTok e }}
      (App (App (Val (e @!! go.GoType.PointerType github_com.rs.zerolog.Event.ty @!! go!"Uint32")) (Val #k)) (Val #x))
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
    icases Hi with ⟨-, -, -, #Henc, -, -⟩
    wp_auto
    wp_apply (github_com.rs.zerolog.internal.json.Encoder.AppendKey.wp_proof wp_DecodeRuneInString) $$ [$Hb $Hcap]
      as %d1 ⟨%q1, Hb, Hcap⟩
    · exact Hne
    try wp_auto
    wp_apply (appendUint32 wp_AppendUint) $$ [$Hb $Hcap] as %d2 ⟨%q2, Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iright
    iexists _, bs ++ q1 ++ q2, w
    iframe He Hb Hcap HD
    ipureintro
    exact ⟨by simp [Hne], Hv⟩

end proof

end Perennial
