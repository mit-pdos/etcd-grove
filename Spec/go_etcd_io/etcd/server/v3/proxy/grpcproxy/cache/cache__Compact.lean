/- Lazy compaction only advances the signed revision floor. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

abbrev cache.Compact.spec : Prop :=
  ∀ (c : Loc) (rev : w64) (R : Qp → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache ∗
     cacheGuard c R }}
    (App (Val (c @!! go.GoType.PointerType cache.ty @!! go!"Compact")) (Val #rev))
  {{ RET #(); True }}

end Perennial.EtcdGrove.grpcproxy
