/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Cmp__WithKeyBytes.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithKeyBytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Cmp.WithKeyBytes.wp_proof : Cmp.WithKeyBytes.spec (GF := GF) (hG := hG) := by
  intro cmpp c v b
  wp_start as ⟨Hc, Hv⟩
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hv
  wp_auto
  wp_method_call
  wp_auto
  rw [decide_eq_false Hn]
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
