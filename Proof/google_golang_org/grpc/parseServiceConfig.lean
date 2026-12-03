/-
The proof of `grpc.parseServiceConfig`
(`Spec/google_golang_org/grpc/parseServiceConfig.lean`).
-/
module

public import Spec.google_golang_org.grpc.parseServiceConfig
public import Perennial.Spec.strings.Fields
public import Perennial.Spec.strings.Join

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

/-- The model's compaction (`strings.Join(strings.Fields(js), "")`) of a config it accepts is one of its
two compacted forms. -/
theorem grpcScJsonOk_compact (js : GoString) (h : grpcScJsonOk js) :
    (go!"").intercalate (_root_.Perennial.strings.splitFields js) = go!"{\"loadBalancingPolicy\":\"round_robin\"}" ∨
      (go!"").intercalate (_root_.Perennial.strings.splitFields js) = go!"{}" := by
  unfold grpcScJsonOk at h
  rcases h with rfl | rfl | rfl
  · left; decide
  · left; decide
  · right; decide

theorem grpc.parseServiceConfig.wp_proof
    (wp_Fields : _root_.Perennial.strings.Fields.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    grpc.parseServiceConfig.spec (GF := GF) (hG := hG) := by
  intro js n
  wp_start as %Hjs
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply wp_Fields $$ [] as %sl ⟨Hsl, -⟩
  have hc := grpcScJsonOk_compact js Hjs
  wp_apply wp_Join $$ [$Hsl] as Hsl
  · ipureintro
    rcases hc with h | h <;> rw [h] <;> decide
  rcases hc with h | h <;> rw [h] <;> repeat (first | (exfalso; exact Hif rfl) | wp_if_destruct)
  all_goals
    icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨Hr, %Hnn⟩
    ipersist «$v0»
    ipersist Hr
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; exact Hnn
    iunfold grpcScOk
    iright
    iexists «$v0_ptr», js
    iframe #
    ipureintro; exact Hjs

end proof

end EtcdGrove
end Perennial
