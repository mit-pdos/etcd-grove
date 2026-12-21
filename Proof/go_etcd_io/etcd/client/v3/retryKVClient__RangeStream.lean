/-
Proof of `Spec/go_etcd_io/etcd/client/v3/retryKVClient__RangeStream.lean` (#101 item 7). Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__RangeStream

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

theorem retryKVClient.RangeStream.wp_proof : retryKVClient.RangeStream.spec (GF := GF) (hG := hG) := by
  intro rkv kc ctx inp opts P Q
  wp_start as ⟨#Hkc, HP, #Hcall⟩
  wp_method_call
  wp_auto
  wp_method_call
  wp_apply Hcall $$ [$HP] as %st %err HQ
  iapply HΦ
  iexact HQ

end proof

end EtcdGrove
end Perennial
