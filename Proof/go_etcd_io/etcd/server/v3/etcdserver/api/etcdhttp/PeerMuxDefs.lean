/-
**DRAFT (#85, not linked): the vocabulary of `etcdhttp.newPeerHandler`'s spec**, generic in the
network `H`, the address `a` and the resource `Rs` each request borrows. The protocol premises
(`protoAdmits`, `peerMuxProtoOk`, ...) say `H.proto a` admits what the mux and each handler write;
`optHandlerOk` is a handler argument Go checks for `nil`. Open: the premises admit their statuses at
any request and body (the handlers' own specs may narrow them to their routes), and
`peerPromoteProtoOk`'s statuses do not yet cover `writeError`'s `v2error`/`HTTPError` codes.
-/
module

public import Proof.net.http.MuxLemmas
public import Spec.go_uber_org.zap.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdhttp

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A protocol admits a handler's answers**: every status of `sts` at any body, and every header
list whose keys are among `keys`. -/
def protoAdmits (P : http.Proto GF) (sts : List w64) (keys : List GoString) : Prop :=
  (∀ (R : http.HReq) (γk : GName) (st : w64) (w : List w8), st ∈ sts → ⊢ P.resp R γk st w) ∧
  ∀ (R : http.HReq) (hs : List (GoString × GoString)), (∀ kv ∈ hs, kv.1 ∈ keys) → P.rhdr R hs

/-- What `ServeMux` itself (`404`, `307` with `Location`) and `http.NotFound` (`404`, no header)
write: `mux_handlerOk_spec`'s and `NotFound.spec`'s premises. -/
def peerMuxProtoOk (P : http.Proto GF) : Prop :=
  protoAdmits P [W64 404, W64 307] [go!"Location"]

/-- What `peerMembersHandler.ServeHTTP` writes: `405` (`allowMethod`, `Allow`), `400` (bad path),
`200` (the members' JSON, `Content-Type`), with `X-Etcd-Cluster-ID`. The keys are as `Header().Set` stores
them, canonical (2026-12-04: `X-Etcd-Cluster-Id`; was `X-Etcd-Cluster-ID`, which no header list holds).
A `200` is admitted only at `/members` and at a body `raftProto`'s `/members` clause allows
(`membersBodyOk`, `membersElemsOk`: D2, #85 7425551366; was: at any body), which the handler's
encoding of its members meets. A `405` is admitted only at a request that is not a `GET` (`allowMethod`'s)
and a `400` only off `/members` (2026-12-05, #85 7429462919: was at every request, which `raftProto`'s `/members`
clause refutes at `GET /members`), each at any body; a `200` only at a `GET` (the lead's review, #85 7429753828).
(#99 mux, 2026-12-20) The `405` and `400` at a body shorter than `2^60` bytes (the handler's are `http.Error`'s of
constant messages), since the handler's spec is of any request, `/members/hashkv` included, where raft's protocol bounds
the answers' length under the narrowed mux law (`raftRespOk`). (#102 item 11, 2026-12-22) The `400` at a
`version.versionsBodyOk` body (the handler's starts with `b`), since that request may be a `GET /version`, whose
answers raft's protocol bounds so (`raftRespOk`). -/
def peerMembersProtoOk (P : http.Proto GF) : Prop :=
  (∀ (R : http.HReq) (γk : GName) (w : List w8), R.meth ≠ go!"GET" → w.length < 2 ^ 60 →
    ⊢ P.resp R γk (W64 405) w) ∧
  (∀ (R : http.HReq) (γk : GName) (w : List w8), R.path ≠ membersPath → w.length < 2 ^ 60 →
    version.versionsBodyOk w →
    ⊢ P.resp R γk (W64 400) w) ∧
  (∀ (R : http.HReq) (hs : List (GoString × GoString)),
    (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-Id", go!"Content-Type"]) → P.rhdr R hs) ∧
  ∀ (R : http.HReq) (γk : GName) (w : List w8), R.meth = go!"GET" → R.path = membersPath →
    membersBodyOk w → membersElemsOk w → ⊢ P.resp R γk (W64 200) w

/-- What `peerMemberPromoteHandler.ServeHTTP` writes: `405`, `400`, `404` (unparsable id, or
`ErrIDNotFound`), `412` (not a learner, or not ready), `500` (`writeError`'s default), `200`.
(Open: `writeError` of a `v2error.Error` or an `httptypes.HTTPError` writes that error's code.) -/
def peerPromoteProtoOk (P : http.Proto GF) : Prop :=
  protoAdmits P [W64 405, W64 400, W64 404, W64 412, W64 500, W64 200]
    [go!"Allow", go!"X-Etcd-Cluster-Id", go!"Content-Type"]

/-- What the `/version` handler (`versionHandler(s, serveVersion)`) writes: `405`, `200` (implicit,
by `Write`), `Content-Type`. -/
def peerVersionProtoOk (P : http.Proto GF) : Prop :=
  protoAdmits P [W64 405, W64 200] [go!"Allow", go!"Content-Type"]

/-- **A handler argument Go checks for `nil`** (`leaseHandler`, `hashKVHandler`,
`downgradeEnabledHandler`): `nil`, or a handler of `a` that `Handle` accepts. -/
def optHandlerOk (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface) :
    IProp GF :=
  iprop(⌜h = GoInterface.nil⌝ ∨ (⌜http.handlerRegOk h⌝ ∗ http.handlerOk H a Rs h))

instance optHandlerOk_persistent (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (h : GoInterface) : Persistent (optHandlerOk H a Rs h) := by
  unfold optHandlerOk http.handlerOk; infer_instance

end defs

end etcdhttp
end EtcdGrove
end Perennial
