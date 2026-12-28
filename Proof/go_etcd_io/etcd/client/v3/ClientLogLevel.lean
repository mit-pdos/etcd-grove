/- Proof of `Spec/go_etcd_io/etcd/client/v3/ClientLogLevel.lean` (#102 item 3, 2026-12-28). Lean-first. -/
module

public import Spec.go_etcd_io.etcd.client.v3.ClientLogLevel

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

end proof

end EtcdGrove
end Perennial
