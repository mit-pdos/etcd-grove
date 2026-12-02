/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Metadata__GetClusterID.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Metadata__GetClusterID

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem Metadata.GetClusterID.wp_proof :
    Metadata.GetClusterID.spec (GF := GF) (hG := hG) := by
  intro l pf dq dq' v
  wp_start as ⟨%Hnn, Hf, Hv⟩
  ihave ⟨Hv, %Hpn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hv
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  · wp_if_destruct
    · exact absurd rfl Hpn
    · try wp_auto
      iapply HΦ
      iframe

end proof

end EtcdGrove
end Perennial
