/-
`(*hashKVHandler).ServeHTTP(w, r)` (`corrupt.go:522-581`): the peer mux's `/members/hashkv` handler,
a peer's request for the hash of the store's `Key` bucket at a revision (the corruption checker's
`getPeerHashKVHTTP`). Lean-first (no Rocq counterpart); #85 hashkv3 (2026-12-05), for
`etcdhttp.newPeerHandler`'s proof. Not linked: its proof takes `mvcc.api.hashByRev.law`
(`store.hashByRev`'s spec, not proved yet).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerSource
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`h.ServeHTTP(w, r)`** of a request to `a` routed to `PeerHashKVPath`, on any network `H` whose protocol at `a`
admits the handler's answers with the content of an answer contract `Hk` (`hkvProtoOkC`; #99, helper "http",
2026-12-19: was `hkvProtoOk`, which admitted a `200` of any body) and does not stream its body, for a store `γ`
whose reads give `Hk`'s answers (`hkvAnsSrc γ Hk`, persistent: each `HashByRev` read's atomic update), with the
request's body (`bodyReader`, closed by the handler's deferred `Close`), a level-0 token (what `HashByRev` borrows a reader
slot of the hash storage's lock with) and what it attaches with (`srvAttachRes`; #102 item 6, 2026-12-27: `h.hashByRev`
reads the store attached; in lean's text a reader token of the store), both given back, under the thread bound the hash storage's lock needs: it answers and
returns, the writer committed (`handlerDone`). A method other than `GET` gets `405` (`Allow: GET`); a
`X-Etcd-Cluster-ID` header other than empty or the cluster's id a `412`; a failed read of the body, a body
`json.Unmarshal` rejects, an error of `HashByRev` (`ErrCompacted`, `ErrFutureRev`) a `400`, a `503` once the server has stopped (`ErrStopped`); else a `200` of the
marshalled `HashKVResponse` (`X-Etcd-Cluster-ID` the cluster's id, `Content-Type: application/json`), the JSON of
an answer of `Hk` at the request's revision (`hkvBodyOk Hk R`). -/
abbrev hashKVHandler.ServeHTTP.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (H : http.HttpNet GF) (a : GoString) (s : Loc)
    (γ : mvcc.api.MvccName) (γlv : GName) (γg : GoNames) (nv : Bool) (h : Loc) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName)
    (rd : GoInterface) (Hk : HkvAns GF),
  hkvProtoOkC (H.proto a) Hk → R.path = hkvPath →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    hkvHandlerOk s γ h -∗ hkvAnsSrc γ Hk -∗ http.reqAt r R rd -∗ http.bodyReader rd R [] -∗
    http.respWriter H (GoInterface.ok wi) a R γk none [] -∗ http.respHdrs (GoInterface.ok wi) [] -∗
    ▷ (levelTok 0 ∗ srvAttachRes s γg γ γlv nv) -∗
    WP (App (App (Val (h @!! go.GoType.PointerType hashKVHandler.ty @!! go!"ServeHTTP"))
      (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, ▷ (levelTok 0 ∗ srvAttachRes s γg γ γlv nv) ∗ http.handlerDone H (GoInterface.ok wi) a R γk v }}

end spec

end EtcdGrove
end Perennial
