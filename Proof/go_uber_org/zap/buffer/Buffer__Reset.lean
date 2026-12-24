/-
Proof of `Spec/go_uber_org/zap/buffer/Buffer__Reset.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Buffer__Reset

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.buffer.Assumptions]

theorem zap.buffer.Buffer.Reset.wp_proof :
    zap.buffer.Buffer.Reset.spec (GF := GF) (hG := hG) := by
  intro b
  wp_start as Hb
  unfold zap.buffer.pooledBuffer
  icases Hb with ⟨%v, %bs, Hb, Hbs, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hbs
  have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z v.bs'.len := by
    refine ⟨by decide, by decide, ?_⟩; exact Hwf.1
  wp_auto
  have hc : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z v.bs'.cap := by
    refine ⟨by decide, by decide, ?_⟩; exact Int.le_trans Hwf.1 Hwf.2
  rw [ite_eq_left hc]
  wp_auto
  ihave ⟨-, Hbs, Hcap⟩ := ownSlice_slice_with_cap (W64 0) (W64 0) v.bs' bs h0 $$ [$Hbs $Hcap]
  iapply HΦ
  iexists _, _
  iframe Hb Hbs Hcap

end proof

end EtcdGrove
end Perennial
