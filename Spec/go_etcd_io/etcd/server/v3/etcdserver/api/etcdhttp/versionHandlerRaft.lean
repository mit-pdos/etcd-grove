/-
The peer mux's `/version` route with its reader resources.
The former draft axiom is retired. Distributed members link the proved version handler
using `verRouteOk_of_spec` in `RouteAxCheck.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. -/
abbrev etcdhttp.versionHandler.specRaft : Prop :=
  ∀ (γn : NetNames GF) (pa : GoString) (sp lg : Loc) (γ : mvcc.api.MvccName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg ∗ etcdhttp.verStoreOk sp γ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp)))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f;
      ⌜f ≠ func.nil⌝ ∗ □ ∀ pats : List GoString,
        http.handlerFnFor (raftHttpNet (netRh γn)) pa iprop(▷ (srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1))
          pats etcdhttp.verPath f }}

end spec

end EtcdGrove
end Perennial
