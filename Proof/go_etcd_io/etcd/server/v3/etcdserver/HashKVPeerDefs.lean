/-
**The content of a peer's `/members/hashkv` answer** (#99, helper "http", 2026-12-19; Phase A, spec-first): the
vocabulary of the corruption checker's peer HTTP path, the client (`HashByRev`, `corrupt.go:579-625`, and
`EtcdServer.getPeerHashKVs`, `:456-503`) and the server (`hashKVHandler.ServeHTTP`, `:522-576`). Untrusted:
definitions only. Lean-first.

* `HkvAnsM`: what the checker reads of a `HashKVResponse` (`Header.Revision`, `Hash`, `CompactRevision`,
  `HashRevision`). The handler sets no other header field (`Header: &pb.ResponseHeader{Revision: rev}`), so the
  answer's `ClusterId`, `MemberId`, `RaftTerm` and `LeaderId` are `0`.
* `hkvJson x`: the bytes `json.Marshal` writes for the handler's response (jsongen's same-package encoder,
  `jencA_HashKVResponse`, `jenc_P_ResponseHeader`, `jencA_ResponseHeader`: struct order, `omitempty` on every
  field, the non-nil `Header` always written; `int64` by `AppendInt` (`decI64`), `uint32` by `AppendUint`
  (`decNat`)). `hkvReqJson rev`: `json.Marshal(&HashKVRequest{Revision: rev})`'s.
* `HkvAns GF`: an answer contract, `Hk rq x`, of the request's revision `rq` and the answer `x`; the deployment's
  is a member's hash answer (`etcd_dist`'s `hkvMemberAns`, `HashKVPeerAns.lean`).
* `hkvReqRev R`: the revision the handler reads from a request's body (`json.Unmarshal` into a zero
  `HashKVRequest`, `etcdserverpb.hkvDecode`).
* `hkvBodyOk Hk R w`: a `200`'s body at `hkvPath` is `hkvJson x` of an answer with `□ Hk (hkvReqRev R) x`.
* `hkvProtoContent P Hk` (the client's law of a protocol): every `200` at `hkvPath` has such a body.
  `hkvProtoOkC P Hk` (the handler's, `hkvProtoOk` with the `200` narrowed to `hkvBodyOk`): the protocol admits
  the handler's `405`/`400`/`412` with any body and a `200` with a content body. `hkvReqAdmit P`: the
  protocol takes the client's `GET` (fixed body, any headers among `Content-Type`, `X-Etcd-Cluster-ID`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVHandlerDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
public import Net.Proof.models_lab.jsoncodec.DecInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The answer and its JSON (pure) -/

section pure
variable [GooseExts]

/-- **What the checker reads of a peer's `HashKVResponse`**: `Header.Revision` (`cur`), `Hash`,
`CompactRevision`, `HashRevision`. -/
structure HkvAnsM where
  cur : w64
  hash : w32
  crev : w64
  hrev : w64

/-- The answer of a response `v` with header `h`. -/
def hkvAnsOf (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader) : HkvAnsM :=
  ⟨h.Revision', v.Hash', v.CompactRevision', v.HashRevision'⟩

/-- A member `"key":value` (a plain key, written as it is). -/
def hkvJMember (k v : List w8) : List w8 := [W8 34] ++ k ++ [W8 34, W8 58] ++ v

/-- An object of its members, in order (`{`, members separated by `,`, `}`). -/
def hkvJObj (ms : List (List w8 × List w8)) : List w8 :=
  [W8 123] ++ List.intercalate [W8 44] (ms.map fun m => hkvJMember m.1 m.2) ++ [W8 125]

/-- An `int64` field with `omitempty`: absent at `0`. -/
def hkvOptI (k : List w8) (x : w64) : List (List w8 × List w8) :=
  if x = W64 0 then [] else [(k, models_lab.jsoncodec.decI64 x)]

/-- A `uint32` field with `omitempty`: absent at `0`. -/
def hkvOptU32 (k : List w8) (x : w32) : List (List w8 × List w8) :=
  if x = W32 0 then [] else [(k, models_lab.jsoncodec.decNat x.toNat)]

/-- **The bytes of the handler's response** (see the file header): `{"header":{"revision":R},"hash":H,
"compact_revision":C,"hash_revision":V}`, each number field absent at `0`. -/
def hkvJson (x : HkvAnsM) : List w8 :=
  hkvJObj ([(go!"header", hkvJObj (hkvOptI go!"revision" x.cur))] ++
    hkvOptU32 go!"hash" x.hash ++ hkvOptI go!"compact_revision" x.crev ++
    hkvOptI go!"hash_revision" x.hrev)

/-- **The bytes of `HashByRev`'s request** (`json.Marshal(&pb.HashKVRequest{Revision: rev})`): `{"revision":N}`,
or `{}` at `0`. -/
def hkvReqJson (rev : w64) : List w8 := hkvJObj (hkvOptI go!"revision" rev)

/-- **The revision the handler reads from a request's body**: `json.Unmarshal(b, &pb.HashKVRequest{})`'s
`Revision` (`etcdserverpb.hkvDecode` from `0`). -/
def hkvReqRev (R : http.HReq) : w64 := (etcdserverpb.hkvDecode (W64 0) R.body).rev

end pure

/-! ## Answer contracts and protocols -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An answer contract**: `Hk rq x`, of the request's revision `rq` and the answer `x` (see the file header). -/
abbrev HkvAns (GF : BundledGFunctors) := w64 → HkvAnsM → IProp GF

/-- **A `200`'s body at `hkvPath`** (persistent): the JSON of an answer `x` with `□ Hk (hkvReqRev R) x`. -/
def hkvBodyOk (Hk : HkvAns GF) (R : http.HReq) (w : List w8) : IProp GF :=
  iprop(∃ x : HkvAnsM, ⌜w = hkvJson x⌝ ∗ □ Hk (hkvReqRev R) x)

instance hkvBodyOk_persistent (Hk : HkvAns GF) (R : http.HReq) (w : List w8) :
    Persistent (hkvBodyOk Hk R w) := by
  unfold hkvBodyOk; infer_instance

/-- **The client's law of a protocol at `hkvPath`**: a `200` there has a content body (`hkvBodyOk`). -/
def hkvProtoContent (P : http.Proto GF) (Hk : HkvAns GF) : Prop :=
  ∀ (R : http.HReq) (γk : GName) (w : List w8), R.path = hkvPath →
    P.resp R γk (W64 200) w ⊢ hkvBodyOk Hk R w

/-- **The client's request is admitted** (what `ClientDo` asks of the host's protocol): a `GET` to `hkvPath`,
its headers among `Content-Type` and `X-Etcd-Cluster-ID`, is not streamed and is in `req` with no premise. -/
def hkvReqAdmit (P : http.Proto GF) : Prop :=
  ∀ R : http.HReq, R.meth = go!"GET" → R.path = hkvPath →
    (∀ kv ∈ R.hdr, kv.1 ∈ [go!"Content-Type", go!"X-Etcd-Cluster-ID"].map http.canonKey) →
    ¬ P.streamed R ∧ ∀ γk, ⊢ P.req R γk

/-- **What a client of `hkvPath` needs of the host's protocol**: the request admitted and the `200`s'
content (`hkvReqAdmit`, `hkvProtoContent`). -/
def hkvClientOk (P : http.Proto GF) (Hk : HkvAns GF) : Prop :=
  hkvReqAdmit P ∧ hkvProtoContent P Hk

/-- **What the handler writes, with the `200`'s content** (the strengthening of `hkvProtoOk`, which it
implies but for the `200` with any body): `405`, `400`, `412` with any body, a `200` with a content body
(`hkvBodyOk`), the handler's headers, and no streamed request at `hkvPath`. -/
def hkvProtoOkC (P : http.Proto GF) (Hk : HkvAns GF) : Prop :=
  protoAdmitsAt P hkvPath [W64 405, W64 400, W64 412]
    [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"] ∧
  (∀ (R : http.HReq) (γk : GName) (w : List w8), R.path = hkvPath →
    hkvBodyOk Hk R w ⊢ P.resp R γk (W64 200) w) ∧
  ∀ R : http.HReq, R.path = hkvPath → ¬ P.streamed R

/-- `hkvProtoOkC` asks less of a protocol than `hkvProtoOk` (a `200` only with a content body), so a handler
proved under it serves every protocol `hkvProtoOk`'s did. -/
theorem hkvProtoOkC_of_hkvProtoOk (P : http.Proto GF) (Hk : HkvAns GF) (h : hkvProtoOk P) :
    hkvProtoOkC P Hk := by
  obtain ⟨⟨hs, hh⟩, hn⟩ := h
  refine ⟨⟨fun R γk st w hp hst => hs R γk st w hp (List.mem_append_left [W64 200] hst), hh⟩, ?_, hn⟩
  intro R γk w hp
  iintro -
  iapply (hs R γk (W64 200) w hp (by simp))

/-! ## The checker's peers -/

/-- **The other members' peer URLs serve hash answers** (persistent; `getPeerHashKVs`'s premise): every peer
URL `ep` of a member `pid ≠ me` of the cluster's URL map `U` (`membership.isRaftClusterU`) is `http://host`, a
grammar host whose protocol `P` takes the client's request and carries `pid`'s answers (`hkvClientOk P (Hk
pid)`). The dist deployment's: `U` the boot members' URLs, `P` the peer address's registered protocol. -/
def hkvPeersOk (U : w64 → Option (List GoString)) (me : w64) (Hk : w64 → HkvAns GF) : IProp GF :=
  iprop(□ ∀ (pid : w64) (us : List GoString) (ep : GoString),
    ⌜U pid = some us ∧ pid ≠ me ∧ ep ∈ us⌝ -∗
    ∃ (host : GoString) (P : http.Proto GF),
      ⌜ep = go!"http://" ++ host ∧ http.urlHostOk host ∧ hkvClientOk P (Hk pid)⌝ ∗ http.httpProtoAt host P)

instance hkvPeersOk_persistent (U : w64 → Option (List GoString)) (me : w64) (Hk : w64 → HkvAns GF) :
    Persistent (hkvPeersOk U me Hk) := by
  unfold hkvPeersOk; infer_instance

/-- **A received answer** (`HashByRev`'s success): a fresh response `r` (owned) whose `Header` is set (owned),
with `□ Hk rev` of its answer. What `InitialCheck` (`p.resp.Header.MemberId`) and `PeriodicCheck`
(`p.resp.Header.Revision`) dereference, and what they compare. -/
def hkvRespRcvd (Hk : HkvAns GF) (rev : w64) (r : Loc) : IProp GF :=
  iprop(∃ (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader),
    r ↦ v ∗ v.Header' ↦ h ∗ ⌜r ≠ null ∧ v.Header' ≠ null⌝ ∗ □ Hk rev (hkvAnsOf v h))

/-- **An entry of `getPeerHashKVs`'s result** at `l`: a peer `pid ≠ me` of the URL map `U`, its URLs `us`
(the `eps` slice, read-only), and either a received answer of `pid` at `rev` (`resp ≠ nil`, `err` nil) or no
response and a non-nil error whose `Error()`, `Unwrap` and `Is` return (`http.errStrOk`: what `zap.Error` and
`errors.Is` ask). -/
def hkvPeerEntry (U : w64 → Option (List GoString)) (me : w64) (Hk : w64 → HkvAns GF) (rev : w64)
    (l : Loc) : IProp GF :=
  iprop(∃ (p : go_etcd_io.etcd.server.v3.etcdserver.peerHashKVResp) (us : List GoString),
    l ↦ p ∗ p.peerInfo'.eps' ↦*□ us ∗ ⌜U p.peerInfo'.id' = some us ∧ p.peerInfo'.id' ≠ me⌝ ∗
    ((⌜p.err' = GoInterface.nil⌝ ∗ hkvRespRcvd (Hk p.peerInfo'.id') rev p.resp') ∨
     (⌜p.resp' = null ∧ p.err' ≠ GoInterface.nil⌝ ∗ http.errStrOk p.err')))

end defs

end EtcdGrove
end Perennial
