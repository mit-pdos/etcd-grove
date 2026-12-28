/-
Proof of `Spec/go_uber_org/zap/zapcore/Level__Set.lean`, over the bodies of `UnmarshalText` and `unmarshalText`. Lean-first.
-/
module

public import Spec.go_uber_org.zap.zapcore.Level__Set
public import Spec.bytes.ToLower
public import Spec.fmt.ErrorfStrs
public import Proof.fmt.ErrorfBytes
public import Proof.fmt.StrArgs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_uber_org.zap.zapcore.Assumptions]

/-- `(*Level).unmarshalText`: the level of a name in lower case, or false. -/
theorem zapcore.Level.wp_unmarshalText (l : Loc) (v : _root_.Perennial.go_uber_org.zap.zapcore.Level) (sl : GoSlice)
    (xs : List w8) (dq : DFrac) :
    {{ (l ↦ v ∗ sl ↦*{dq} xs : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType _root_.Perennial.go_uber_org.zap.zapcore.Level.ty @!! go!"unmarshalText")) (Val #sl))
    {{ (b : Bool), RET #b; (∃ v' : _root_.Perennial.go_uber_org.zap.zapcore.Level, l ↦ v') ∗ sl ↦*{dq} xs }} := by
  wp_start as ⟨Hl, Hsl⟩
  wp_auto
  wp_apply (wp_bytes_to_string sl _ _) $$ Hsl as Hsl
  try wp_auto
  repeat' (wp_if_destruct)
  all_goals
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.DebugLevel
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.InfoLevel
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.WarnLevel
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.ErrorLevel
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.DPanicLevel
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.PanicLevel
    try unfold _root_.Perennial.go_uber_org.zap.zapcore.FatalLevel
    try wp_auto
    iapply HΦ
    iframe Hsl
    iexists _
    iexact Hl

theorem zapcore.Level.Set.wp_proof (wp_ToLower : bytes.ToLower.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) : zapcore.Level.Set.spec (GF := GF) (hG := hG) := by
  intro l v s
  wp_start as Hl
  wp_auto
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, Hcap⟩
  try wp_auto
  wp_method_call
  wp_call
  wp_auto
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hl
  simp only [hnn, decide_false]
  wp_auto
  wp_apply zapcore.Level.wp_unmarshalText l v sl _ _ $$ [$Hl $Hsl] as %b ⟨⟨%v1, Hl⟩, Hsl⟩
  cases b
  rotate_left
  · wp_auto
    iapply HΦ
    iexists v1
    iexact Hl
  wp_auto
  wp_apply wp_ToLower $$ [$Hsl] as %r %ys ⟨Hsl, Hr⟩
  wp_apply zapcore.Level.wp_unmarshalText l v1 r ys _ $$ [$Hl $Hr] as %b ⟨⟨%v2, Hl⟩, Hr⟩
  cases b
  rotate_left
  · wp_auto
    iapply HΦ
    iexists v2
    iexact Hl
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_auto
  ihave Hb := (fmt.bytesOwn_lend1 sl s (DFrac.own 1)).1 $$ Hsl
  wp_apply (wp_Errorf go!"unrecognized level: %q" _ [interface.mkOk (go.GoType.SliceType go.byte) #sl] (DFrac.own 1) (DFrac.own 1)
    (fmt.lend1 (interface.mkOk (go.GoType.SliceType go.byte) #sl) s) [⟨W8 113, false⟩] (by decide)
    ⟨.inr (.inl (by rw [fmt.lend1_self]; rfl)), trivial⟩) $$ [$Hasl $Hb] as %err -
  iapply HΦ
  iexists v2
  iexact Hl

end proof

end EtcdGrove
end Perennial
