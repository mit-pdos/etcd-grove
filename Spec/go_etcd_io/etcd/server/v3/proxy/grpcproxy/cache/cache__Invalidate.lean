module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.NewCache
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Index

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

abbrev cache.Invalidate.spec : Prop :=
  ∀ (c : Loc) (max : w64) (k e : GoSlice) (b d : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache ∗
      isProxyCache c max reverseIndex ∗ k ↦*□ b ∗ e ↦*□ d }}
    (App (App (Val (c @!! go.GoType.PointerType cache.ty @!! go!"Invalidate")) (Val #k)) (Val #e))
  {{ RET #(); True }}

end Perennial.EtcdGrove.grpcproxy
