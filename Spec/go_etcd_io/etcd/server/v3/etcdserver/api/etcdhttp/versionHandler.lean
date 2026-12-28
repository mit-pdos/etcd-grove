/-
`versionHandler(s, serveVersion)` (`server/etcdserver/api/etcdhttp/version.go:34-47`; #85,
2026-12-04), at `s` the server `sp` (a `*EtcdServer` as an `etcdserver.Server`): a non-nil function
that handles any request the mux routes to `/version` (`http.handlerFnFor`, for any patterns), on an
address whose protocol admits the handler's answers (`verProtoOk`), each request borrowing a reader
slot of `sp.bemu` (`StorageVersion`'s) and giving it back; lent under a later (#85 h39, 2026-12-05, ledger: the peer
mux can lend it so from the gRPC run pool; the call's first step strips it). It reads the cluster's and the storage's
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
the handler call's first step), a named `bemu` reader slot, what `StorageVersion` attaches
with (`srvAttachRes`; #102 item 6, 2026-12-27), and `levelTok 0` (for `backend.rdPool`). -/
def etcdhttp.verReqRes (sp : Loc) (γg : GoNames) (γ : mvcc.api.MvccName) (γbe γlv : GName) (nv : Bool) : IProp GF :=
  iprop(▷ (srvBemuReaderAt sp γbe γlv ∗ srvAttachRes sp γg γ γlv nv ∗ levelTok 0))

/-- See the file header. -/
abbrev etcdhttp.versionHandler.spec : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (sp lg : Loc) (γg : GoNames) (γ : mvcc.api.MvccName) (γbe γlv : GName) (nv : Bool),
  etcdhttp.verProtoOk (H.proto a) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp)))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f;
      ⌜f ≠ func.nil⌝ ∗ □ ∀ pats : List GoString,
        http.handlerFnFor H a (etcdhttp.verReqRes sp γg γ γbe γlv nv) pats etcdhttp.verPath f }}

end spec

end EtcdGrove
end Perennial
