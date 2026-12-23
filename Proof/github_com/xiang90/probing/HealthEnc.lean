/-
The generated probing.Health encoding path. The only timestamp fact needed by the
consumer is that a successful call returns a quoted plain string. The time library
can also reject the year or zone. Either error is reported before the first write.
-/
module

public import Spec.github_com.xiang90.probing.HealthEnc
public import Net.Spec.models_lab.jsoncodec.AppendCompact
public import Net.Spec.models_lab.jsoncodec.AppendBool
public import Net.Spec.models_lab.jsoncodec.AppendRaw
public import Net.Spec.models_lab.jsoncodec.Nesting
public import Net.Proof.models_lab.jsoncodec.DecPlain

@[expose] public section

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

/-- Contract needed of the standard library's timestamp method. The generated
encoder dispatches to that method on a value receiver even at depth one. -/
abbrev probing.timeMarshalSpec : Prop :=
  ∀ (t : time.Time) (l : Loc), t.loc' = l →
  {{ (globalAddr time.Local ↦□ l : IProp GF) }}
    (App (Val #(methods time.Time.ty go!"MarshalJSON" #t)) (Val #()))
  {{ (x : GoSlice) (err : GoInterface), RET (PairV #x #err);
      (⌜err = interface.nil⌝ ∗ ∃ s : List w8,
        x ↦* (34#8 :: (s ++ [34#8])) ∗ ⌜∀ c ∈ s, JsonScan.plainEnc c⌝) ∨
      ⌜err ≠ interface.nil⌝ }}

/-- Contracts for the JSON helpers used on this path. -/
structure probing.HealthEncSpecs : Prop where
  valid : Valid.spec (GF := GF) (hG := hG)
  nesting : Nesting.spec (GF := GF) (hG := hG)
  compact : AppendCompact.spec (GF := GF) (hG := hG)
  raw : AppendRaw.spec (GF := GF) (hG := hG)
  bool : AppendBool.spec (GF := GF) (hG := hG)

set_option goose.wp.extras true

/-- On a quoted timestamp the validator accepts, nesting is zero, and the
compact form is the original input. Only the top-level field depth is needed. -/
theorem probing.jencValue.wp_proof (H : probing.HealthEncSpecs (GF := GF) (hG := hG))
    (b : GoSlice) (bs : List w8) (x : GoSlice) (s : List w8) (hs : ∀ c ∈ s, JsonScan.plainEnc c) :
    {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ x ↦* (34#8 :: (s ++ [34#8])) : IProp GF) }}
      (App (App (App (Val (@! github_com.xiang90.probing.jencValue)) (Val #b)) (Val #x)) (Val #(W64 1)))
    {{ (b' : GoSlice), RET (PairV #b' #(interface.nil : GoInterface));
        b' ↦* (bs ++ (34#8 :: (s ++ [34#8]))) ∗ ownSliceCap w8 b' (DFrac.own 1) }} := by
  let rs := 34#8 :: (s ++ [34#8])
  have hok : ∀ c ∈ s, JsonScan.okB c := by
    intro c hc
    obtain ⟨h1, h2, h3, h4, -⟩ := hs c hc
    refine ⟨h1, h2, ?_, ?_⟩
    · intro e; subst c; exact h3 rfl
    · intro e; subst c; exact h4 rfl
  have hsc : JsonScan.scanL rs true = (0, rs.length) := by
    simpa [rs, Nat.add_assoc] using JsonScan.scanL_str s [] hok
  have hc : cmpRun false rs = some false := by
    unfold rs
    rw [cmpRun_str s [] hs]
    rfl
  have hl : rs.getLast? ≠ some 92#8 := by
    change ((34#8 :: s) ++ [34#8]).getLast? ≠ _
    rw [List.getLast?_concat]
    decide
  have hn : nestRun (W64 0) (W64 0) false rs = W64 0 := by
    unfold rs
    rw [nestRun_str _ _ s [] hs, nestRun.eq_def]
  wp_start as ⟨Hb, Hcap, Hx⟩
  wp_auto
  wp_apply (Valid.spec_ok H.valid x (DFrac.own 1) rs hsc) $$ Hx as Hx
  wp_apply (H.nesting x (DFrac.own 1) rs hl) $$ Hx as Hx
  rw [hn]
  wp_auto
  wp_apply (H.compact b bs x (DFrac.own 1) rs hsc hc) $$ [$Hb $Hcap $Hx] as %b' ⟨Hb, Hcap, -⟩
  iapply HΦ
  iframe

theorem probing.jenc_p0_time_Time.wp_proof (H : probing.HealthEncSpecs (GF := GF) (hG := hG))
    (hTime : probing.timeMarshalSpec (GF := GF) (hG := hG))
    (b : GoSlice) (bs : List w8) (t : time.Time) (l : Loc) (he : t.loc' = l) :
    {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ globalAddr time.Local ↦□ l : IProp GF) }}
      (App (App (App (Val (@! github_com.xiang90.probing.jenc_p0_time_Time)) (Val #b)) (Val #t)) (Val #(W64 1)))
    {{ (s : GoSlice) (err : GoInterface), RET (PairV #s #err);
      (⌜err = interface.nil⌝ ∗ ∃ bs : List w8, s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1)) ∨
      ⌜err ≠ interface.nil⌝ }} := by
  wp_start as ⟨Hb, Hcap, #Hl⟩
  wp_auto
  wp_apply (hTime t l he) $$ Hl as %x %err Herr
  icases Herr with (⟨%h, %s, Hx, %hs⟩ | %h)
  · subst err
    wp_auto
    wp_apply (probing.jencValue.wp_proof H b bs x s hs) $$ [$Hb $Hcap $Hx] as %b' ⟨Hb, Hcap⟩
    iapply HΦ
    ileft
    isplit
    · ipureintro; rfl
    iexists _
    iframe
  · rcases err with ei | _
    · wp_auto
      iapply HΦ
      iright
      ipureintro; exact h
    contradiction

theorem probing.jenc_Health.wp_proof (H : probing.HealthEncSpecs (GF := GF) (hG := hG))
    (hTime : probing.timeMarshalSpec (GF := GF) (hG := hG))
    (b : GoSlice) (bs : List w8) (h : github_com.xiang90.probing.Health) (l : Loc) (he : h.Now'.loc' = l) :
    {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ globalAddr time.Local ↦□ l : IProp GF) }}
      (App (App (App (Val (@! github_com.xiang90.probing.jenc_Health)) (Val #b)) (Val #h)) (Val #(W64 0)))
    {{ (s : GoSlice) (err : GoInterface), RET (PairV #s #err);
      (⌜err = interface.nil⌝ ∗ ∃ bs : List w8, s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1)) ∨
      ⌜err ≠ interface.nil⌝ }} := by
  wp_start as ⟨Hb, Hcap, #Hl⟩
  wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w8) (t := go.byte) [W8 123]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlit] as %b' ⟨Hb, Hcap, -⟩
  wp_apply (H.raw _ _ _) $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
  wp_apply (H.bool _ _ _) $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
  wp_apply (H.raw _ _ _) $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
  rw [show W64 0 + W64 1 = W64 1 from rfl]
  wp_apply (probing.jenc_p0_time_Time.wp_proof H hTime _ _ h.Now' l he) $$ [$Hb $Hcap $Hl] as %b' %err Herr
  icases Herr with (⟨%herr, %s, Hb, Hcap⟩ | %herr)
  · subst err
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := w8) (t := go.byte) [W8 125]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlit] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    ileft
    isplit
    · ipureintro; rfl
    iexists _
    iframe
  · rcases err with ei | _
    · wp_auto
      iapply HΦ
      iright
      ipureintro; exact herr
    contradiction

theorem probing.Health.JSONModelMarshal.wp_proof (H : probing.HealthEncSpecs (GF := GF) (hG := hG))
    (hTime : probing.timeMarshalSpec (GF := GF) (hG := hG)) :
    probing.Health.JSONModelMarshal.spec (GF := GF) (hG := hG) := by
  intro h l he
  wp_start as #Hl
  wp_auto
  wp_apply wp_slice_make2 (V := w8) (W64 0) $$ [] as %b ⟨Hb, Hcap⟩
  · ipureintro; decide
  simp only [List.replicate_zero]
  wp_apply (probing.jenc_Health.wp_proof H hTime b [] h l he) $$ [$Hb $Hcap $Hl] as %b' %err Herr
  icases Herr with (⟨%herr, %s, Hb, Hcap⟩ | %herr)
  · subst err
    wp_auto
    iapply HΦ
    ileft
    isplit
    · ipureintro; rfl
    iexists _
    iframe
  · rcases err with ei | _
    · wp_auto
      iapply HΦ
      iright
      ipureintro; exact herr
    contradiction

end proof
end EtcdGrove
end Perennial
