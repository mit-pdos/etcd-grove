/- Proof of `Spec/go_etcd_io/etcd/client/v3/ClientLogLevel.lean` (#102 item 3, 2026-12-28). Lean-first. -/
module

public import Spec.go_etcd_io.etcd.client.v3.ClientLogLevel
public import Spec.go_uber_org.zap.zapcore.Level__Set
public import Spec.log.Print

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem ClientLogLevel.wp_proof (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG)) :
    ClientLogLevel.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX Hoff
  wp_start
  wp_auto
  wp_apply wp_Getenv
  unfold clientDebugOff at Hoff
  rcases Hoff with h | h <;> rw [h] <;> wp_auto <;> (iapply HΦ; itrivial)

/-- Every value. Not linked: `log.Print` and `bytes.ToLower` (which `Level.Set` calls) have no body in Perennial. -/
theorem ClientLogLevel.wp_proofAll (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG))
    (wp_Set : zapcore.Level.Set.spec (GF := GF) (hG := hG)) (wp_Print : log.Print.spec (GF := GF) (hG := hG)) :
    ClientLogLevel.specAll (GF := GF) (hG := hG) := by
  intro _S _ok _hX
  wp_start
  wp_auto
  wp_apply wp_Getenv
  generalize Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_CLIENT_DEBUG" = ev
  by_cases h : ev = go!"" ∨ ev = go!"true"
  · rcases h with rfl | rfl <;> wp_auto <;> (iapply HΦ; itrivial)
  have h1 : ev ≠ go!"" := fun e => h (.inl e)
  have h2 : ev ≠ go!"true" := fun e => h (.inr e)
  simp only [h1, decide_false]
  wp_auto
  simp only [h2, decide_false]
  wp_auto
  wp_apply wp_Set _ _ ev $$ [$l] as %err ⟨%v, l⟩
  cases err
  rotate_left
  · wp_auto
    iapply HΦ; itrivial
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_auto
  wp_apply wp_Print _ _ _ (.cons_string _ _ .nil) $$ [$Hasl] as -
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
