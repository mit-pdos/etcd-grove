/-
**The interim route axioms' vocabulary** (#85 S5/S6, h33, 2026-12-05; `notes/newpeerhandler-assembly.md`, §4):
what the route-level axioms of the peer mux's still-unproved routes are written in, and the obligations through which
the composed `etcdhttp.newPeerHandler.spec` would consume the two routes the mux builds itself (`/version`,
`/members`; the promote route's is `etcdhttp.promoteRouteOk`, `PeerAssembly.lean`). No trusted text: definitions.
Lean-first (no Rocq counterpart).

* `etcdhttp.verStoreOk sp γ`: the server `sp`'s KV field holds an mvcc store of names `γ` (read-only). What ties a
  request's store reader token (`mvccReaders γ 1`) to the store `sp.Cleanup()` closes.
* `etcdhttp.verRouteOk H a Rs sp`: the call `versionHandler(sp, serveVersion)` returns a function handling, lending
  `Rs`, what the mux routes to `/version` (the `/version` route's obligation).
* `etcdhttp.membersRouteOk H a Rs lg cl`: every members handler `newPeerHandler` builds handles, lending `Rs`, what the
  mux routes to `/members` (the `/members` route's obligation).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerAssembly
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvPeerHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The server `sp`'s store** (persistent): its `kv` field holds `kv` (read-only), an mvcc store of names `γ`
(`mvcc.api.isMvcc`, boxed as `hkvSrvOk` boxes it). `s.Cleanup()`'s precondition names the store by the same field
(`EtcdServer.Cleanup.spec`: `srvKVAddr s ↦□ kv ∗ isMvcc kv γ ∗ mvccReaders γ mvccReaderN`). -/
def etcdhttp.verStoreOk (sp : Loc) (γ : mvcc.api.MvccName) : IProp GF :=
  iprop(∃ kv : GoInterface, srvKVAddr sp ↦□ kv ∗ □ mvcc.api.isMvcc kv γ)

instance etcdhttp.verStoreOk_persistent (sp : Loc) (γ : mvcc.api.MvccName) :
    Persistent (etcdhttp.verStoreOk (GF := GF) sp γ) := by
  unfold etcdhttp.verStoreOk; infer_instance

/-- **The `/version` route's obligation** (persistent): `versionHandler(sp, serveVersion)` (`peer.go:78`) returns a
non-nil function that handles, lending `Rs`, what the mux routes to `/version`. Met by `versionHandler.spec` (with
`verSrvOk`, `verProtoOk` and `Rs` lending `srvBemuReader sp`: `etcdhttp.verRouteOk_of_spec`), or, at the raft
network's protocol, by the interim axiom `versionHandler.specRaft` (`etcdhttp.verRouteOk_of_specRaft`). -/
def etcdhttp.verRouteOk (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (sp : Loc) : IProp GF :=
  iprop(□ {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp)))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f; ⌜f ≠ func.nil⌝ ∗ □ ∀ pats : List GoString,
      http.handlerFnFor H a Rs pats etcdhttp.verPath f }})

instance etcdhttp.verRouteOk_persistent (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (sp : Loc) :
    Persistent (etcdhttp.verRouteOk H a Rs sp) := by
  unfold etcdhttp.verRouteOk; infer_instance

/-- **The `/members` route's obligation** (persistent): every members handler `newPeerHandler` builds
(`newPeerMembersHandler(lg, s.Cluster())`, `peer.go:59,82-87`: read-only, its `lg` the mux's, its `cluster` the
server's cluster `cl`) handles, lending `Rs`, what the mux routes to `/members`. Met at the raft network's protocol
by the interim axiom `peerMembersHandler.ServeHTTP.specRaft` (`etcdhttp.membersRouteOk_of_specRaft`), or by
`peerMembersHandler.ServeHTTP`'s proof (branch `peermembers/2026-12-04`). -/
def etcdhttp.membersRouteOk (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg cl : Loc) : IProp GF :=
  iprop(□ ∀ (hl : Loc) (hv : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler),
    hl ↦□ hv -∗ ⌜hv.lg' = lg ∧ hv.cluster' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl⌝ -∗
    ∀ pats : List GoString,
      http.handlerFor H a Rs pats membersPath
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler.ty) #hl))

instance etcdhttp.membersRouteOk_persistent (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg cl : Loc) :
    Persistent (etcdhttp.membersRouteOk H a Rs lg cl) := by
  unfold etcdhttp.membersRouteOk; infer_instance

end defs

end EtcdGrove
end Perennial
