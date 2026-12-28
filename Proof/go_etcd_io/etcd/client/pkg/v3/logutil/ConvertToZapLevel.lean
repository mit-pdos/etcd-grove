/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/logutil/ConvertToZapLevel.lean`: zapcore's `Level.Set`, stepped into for each name.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapLevel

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
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]
theorem logutil.ConvertToZapLevel.wp_proof : logutil.ConvertToZapLevel.spec (GF := GF) (hG := hG) := by
  intro name l hl
  wp_start
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, Hcap⟩
  try wp_auto
  wp_method_call
  wp_call
  wp_auto
  ihave ⟨level, %hnn⟩ := typedPointsto_not_null_dup _ _ _ $$ level
  simp only [hnn, decide_false]
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_bytes_to_string sl _ _) $$ Hsl as Hsl
  try wp_auto
  simp only [logutil.levelNames, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hl
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    wp_auto
    first
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.DebugLevel
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.InfoLevel
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.WarnLevel
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.ErrorLevel
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.DPanicLevel
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.PanicLevel
      | unfold _root_.Perennial.go_uber_org.zap.zapcore.FatalLevel
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
