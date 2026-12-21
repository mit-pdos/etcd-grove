/-
Proof of `Spec/go_etcd_io/etcd/client/v3/RangeStreamResponse__Err.lean` (#101 item 7). Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.RangeStreamResponse__Err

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
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem RangeStreamResponse.Err.wp_proof : RangeStreamResponse.Err.spec (GF := GF) (hG := hG) := by
  intro r e dq
  wp_start as He
  wp_auto
  iapply HΦ
  iexact He

end proof

end EtcdGrove
end Perennial
