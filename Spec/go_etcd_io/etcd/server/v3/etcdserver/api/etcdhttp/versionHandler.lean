/-
`versionHandler(s, serveVersion)` (`server/etcdserver/api/etcdhttp/version.go:34-47`; #85,
2026-12-04), at `s` the server `sp` (a `*EtcdServer` as an `etcdserver.Server`): a non-nil function
that handles any request the mux routes to `/version` (`http.handlerFnFor`, for any patterns), on an
address whose protocol admits the handler's answers (`verProtoOk`), each request borrowing a reader
slot of `sp.bemu` (`StorageVersion`'s) and giving it back; lent under a later (#85 h39, 2026-12-05, ledger: as
the route axiom `versionHandler.specRaft`, which the peer mux can lend from the gRPC run pool; the call's first step
strips it). It reads the cluster's and the storage's
versions (`ClusterVersion()`, `StorageVersion()`; `"not_decided"`, `"unknown"` when nil) and answers
by `serveVersion`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.VersionDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.net.http.MuxLemmas
public import Spec.go_uber_org.zap.Defs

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

/-- **Per-request resource of `versionHandler`** (`/version` Stage C): under a later (stripped at
the handler call's first step), a named `bemu` reader slot, a share of the server's live flag
`γlv = false` (excluding `Cleanup`), and `levelTok 0` (for `backend.rdPool`). -/
def etcdhttp.verReqRes (sp : Loc) (γbe γlv : GName) (r : Qp) : IProp GF :=
  iprop(▷ (srvBemuReaderAt sp γbe γlv ∗ dghostVar γlv (DFrac.own r) false ∗ levelTok 0))

/-- See the file header. -/
abbrev etcdhttp.versionHandler.spec : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (sp lg : Loc) (γbe γlv : GName) (r : Qp),
  etcdhttp.verProtoOk (H.proto a) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp)))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f;
      ⌜f ≠ func.nil⌝ ∗ □ ∀ pats : List GoString,
        http.handlerFnFor H a (etcdhttp.verReqRes sp γbe γlv r) pats etcdhttp.verPath f }}

end spec

end EtcdGrove
end Perennial
