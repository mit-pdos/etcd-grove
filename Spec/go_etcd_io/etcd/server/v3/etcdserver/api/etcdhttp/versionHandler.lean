/-
**DRAFT (#85, not linked)**: `versionHandler(s, serveVersion)` (`version.go`): a non-nil function
that handles any request routed to it (`http.handlerFnFor`, route-independent: it reads no path).
(No `isPkgInit` of etcdhttp yet: its `Base.lean` does not build on this branch since the
#85 translation added its imports; to add once it does.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs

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

abbrev etcdhttp.versionHandler.spec (srvOk : GoInterface → IProp GF) : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (s : GoInterface),
  etcdhttp.peerVersionProtoOk (H.proto a) →
  {{ □ srvOk s }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler)) (Val #s))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f;
      ⌜f ≠ func.nil⌝ ∗ □ ∀ (pats : List GoString) (pat : GoString),
        http.handlerFnFor H a Rs pats pat f }}

end spec

end EtcdGrove
end Perennial
