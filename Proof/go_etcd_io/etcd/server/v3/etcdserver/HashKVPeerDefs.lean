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
* `hkvErrOk err`: a peer request's error, as the checker logs and walks it (`http.errStrOk`, and `errors.Is` against
  `rpctypes.EtcdError` values, `hkvEtcdIsOk`); `transportErrEtcdTree.law`: net/http's errors are such errors (NOT
  PROVED, a hypothesis pending E).
* `hkvProtoContent P Hk` (the client's law of a protocol): every `200` at `hkvPath` has such a body.
  `hkvProtoOkC P Hk` (the handler's, `hkvProtoOk` with the `200` narrowed to `hkvBodyOk`): the protocol admits
  the handler's `405`/`400`/`412` with any body and a `200` with a content body. `hkvReqAdmit P`: the
  protocol takes the client's `GET` (fixed body, any headers among `Content-Type`, `X-Etcd-Cluster-ID`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVHandlerDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
public import Net.Proof.models_lab.jsoncodec.DecInt
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonEncHashKV
public import Perennial.Proof.errors.Base
public import GeneratedProof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The answer and its JSON (pure) -/

section pure
variable [GooseExts]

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

/-- **Every answer at `hkvPath` is shorter than `2^60` bytes** (the client's `io.ReadAll` of the body, which reads
with no limit, needs a bound on what it reads: `io.ReadAll.spec`). The handler's bodies are a few hundred bytes
at most (its `http.Error` messages and `hkvJson`), the server's own answers (`http.srvAnswers`) shorter. -/
def hkvProtoLen (P : http.Proto GF) : Prop :=
  ∀ (R : http.HReq) (γk : GName) (st : w64) (w : List w8), R.path = hkvPath →
    P.resp R γk st w ⊢ ⌜w.length < 2 ^ 60⌝

/-- **What a client of `hkvPath` needs of the host's protocol**: the request admitted, the `200`s' content and
the answers' bound (`hkvReqAdmit`, `hkvProtoContent`, `hkvProtoLen`). -/
def hkvClientOk (P : http.Proto GF) (Hk : HkvAns GF) : Prop :=
  hkvReqAdmit P ∧ hkvProtoContent P Hk ∧ hkvProtoLen P

/-- **What the handler writes, with the `200`'s content** (the strengthening of `hkvProtoOk`): `405`, `400`,
`412` with any body shorter than `2^60` bytes, a `200` with a content body (`hkvBodyOk`), the handler's headers,
and no streamed request at `hkvPath`. -/
def hkvProtoOkC (P : http.Proto GF) (Hk : HkvAns GF) : Prop :=
  (∀ (R : http.HReq) (γk : GName) (st : w64) (w : List w8), R.path = hkvPath →
    st ∈ [W64 405, W64 400, W64 412] → w.length < 2 ^ 60 → ⊢ P.resp R γk st w) ∧
  (∀ (R : http.HReq) (hs : List (GoString × GoString)), R.path = hkvPath →
    (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"].map http.canonKey) →
    P.rhdr R hs) ∧
  (∀ (R : http.HReq) (γk : GName) (w : List w8), R.path = hkvPath →
    hkvBodyOk Hk R w ⊢ P.resp R γk (W64 200) w) ∧
  ∀ R : http.HReq, R.path = hkvPath → ¬ P.streamed R

/-- `hkvProtoOkC` asks less of a protocol than `hkvProtoOk` (bounded bodies, a `200` only with a content
body), so a handler proved under it serves every protocol `hkvProtoOk`'s did. -/
theorem hkvProtoOkC_of_hkvProtoOk (P : http.Proto GF) (Hk : HkvAns GF) (h : hkvProtoOk P) :
    hkvProtoOkC P Hk := by
  obtain ⟨⟨hs, hh⟩, hn⟩ := h
  refine ⟨fun R γk st w hp hst _ => hs R γk st w hp (List.mem_append_left [W64 200] hst), hh, ?_, hn⟩
  intro R γk w hp
  iintro -
  iapply (hs R γk (W64 200) w hp (by simp))

/-! ## The checker's peers -/

/-- **The cluster's peer URLs serve hash answers** (persistent; `getPeerHashKVs`'s premise): every peer URL `ep` of
the cluster's URL map `U` (`membership.isRaftClusterU`; any key: `Members()` states no tie between the members
map's keys and the members' ids) is `http://host`, a grammar host whose protocol `P` takes the client's request
and carries the answer contract `Hk` (`hkvClientOk P Hk`). The dist deployment's: `U` the boot members' URLs, `P`
the peer address's registered protocol, `Hk` the cluster's (`hkvMemberAns` of the history names). -/
def hkvPeersOk (U : w64 → Option (List GoString)) (Hk : HkvAns GF) : IProp GF :=
  iprop(□ ∀ (k : w64) (us : List GoString) (ep : GoString),
    ⌜U k = some us ∧ ep ∈ us⌝ -∗
    ∃ (host : GoString) (P : http.Proto GF),
      ⌜ep = go!"http://" ++ host ∧ http.urlHostOk host ∧ hkvClientOk P Hk⌝ ∗ http.httpProtoAt host P)

instance hkvPeersOk_persistent (U : w64 → Option (List GoString)) (Hk : HkvAns GF) :
    Persistent (hkvPeersOk U Hk) := by
  unfold hkvPeersOk; infer_instance

/-- **`errors.Is(err, x)` can run for every `rpctypes.EtcdError` value `x`** (persistent): `err`'s error tree `S`,
with relations `I`, `U` for its `Is` and `Unwrap` (`errorWalkTree`), in which `x` is a comparable target
(`ComparableTarget`: every error of the tree of `EtcdError`'s type holds an `EtcdError`). `InitialCheck` calls
`errors.Is(p.err, rpctypes.ErrFutureRev)` (`ErrCompacted`, `ErrClusterIDMismatch`), `EtcdError` values. -/
def hkvEtcdIsOk (err : GoInterface) : IProp GF :=
  iprop(□ ∀ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
    ∃ (S : GoInterface → Prop) (I : GoInterfaceOk → Bool → Prop) (U : GoInterfaceOk → List GoInterface → Prop),
      ⌜S err ∧ _root_.Perennial.errors.ComparableTarget (GF := GF) S
        (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x)⌝ ∗
      _root_.Perennial.errors.errorWalkTree (GF := GF) S I U
        (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x))

instance hkvEtcdIsOk_persistent (err : GoInterface) : Persistent (hkvEtcdIsOk (GF := GF) err) := by
  unfold hkvEtcdIsOk; infer_instance

/-- **A peer request's error, as the checker uses it** (persistent): its `Error()` returns and its tree is walkable
for pointer targets (`http.errStrOk`: `zap.Error`), and for `rpctypes.EtcdError` targets (`hkvEtcdIsOk`:
`InitialCheck`'s `errors.Is`). -/
def hkvErrOk (err : GoInterface) : IProp GF := iprop(http.errStrOk err ∗ hkvEtcdIsOk err)

instance hkvErrOk_persistent (err : GoInterface) : Persistent (hkvErrOk (GF := GF) err) := by
  unfold hkvErrOk; infer_instance

/-- **net/http's errors have no `rpctypes.EtcdError` in their trees** (#99, the lead and E, 2026-12-19; NOT
PROVED: a law over the opaque `http.transportErr` and `http.readErrOf`, which state no law of their trees,
`Proof/net/http/Boundary.lean`; `HashByRev.wp_proof` takes it as a hypothesis, and nothing links over it until E
rules). An error `Client.Do` returns for a request of context `ctx`, or a `Read` of a response body `rd` returns,
is walkable for `EtcdError` targets. Go evidence: `examples/premisefix/transporterrtree` (connection refused, a
deadline and a cancel through `Request.Cancel`, a body cut mid-way or timed out, a bad host: no `EtcdError` in the
tree, `errors.As`). -/
def transportErrEtcdTree.law : Prop :=
  (∀ (ctx : GoInterfaceOk) (err : GoInterface), http.transportErr (GF := GF) ctx err ⊢ hkvEtcdIsOk err) ∧
  ∀ (rd err : GoInterface), http.readErrOf (GF := GF) rd err ⊢ hkvEtcdIsOk err

/-- **`context.Background()`'s causes are context errors** (#99, the lead and E, 2026-12-19; NOT PROVED: the opaque
`v3rpc.ctxCauseOk` has no producer for `Background()`, `SrvCtxWeak.lean`; `getPeerHashKVs.wp_proof` takes it as a
hypothesis, and nothing links over it until E rules). `Background()` is never canceled (its `Err()` is `nil`, it holds
no `*cancelCtx`), so a `WithTimeout` child stores its own `Canceled`/`DeadlineExceeded` as its cause. Go evidence:
`examples/premisefix/transporterrtree`'s `TestBackgroundTimeoutCause`. -/
def ctxCauseOkBackground.law : Prop :=
  ⊢ v3rpc.ctxCauseOk (GF := GF) context.backgroundCtxVal

/-- **A received answer** (`HashByRev`'s success): a fresh response `r` (owned) whose `Header` is set (owned),
with `□ Hk rev` of its answer. What `InitialCheck` (`p.resp.Header.MemberId`) and `PeriodicCheck`
(`p.resp.Header.Revision`) dereference, and what they compare. -/
def hkvRespRcvd (Hk : HkvAns GF) (rev : w64) (r : Loc) : IProp GF :=
  iprop(∃ (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader),
    r ↦ v ∗ v.Header' ↦ h ∗ ⌜r ≠ null ∧ v.Header' ≠ null⌝ ∗ □ Hk rev (hkvAnsOf v h))

/-- **An entry of `getPeerHashKVs`'s result** at `l`: a peer, another member than `me`, its URLs `us` (the `eps`
slice, read-only) a member's of the URL map `U`, and either a received answer at `rev` (`resp ≠ nil`, `err` nil) or
no response and a non-nil error the checker can log and walk (`hkvErrOk`). -/
def hkvPeerEntry (U : w64 → Option (List GoString)) (me : w64) (Hk : HkvAns GF) (rev : w64)
    (l : Loc) : IProp GF :=
  iprop(∃ (p : go_etcd_io.etcd.server.v3.etcdserver.peerHashKVResp) (us : List GoString),
    l ↦ p ∗ p.peerInfo'.eps' ↦*□ us ∗ ⌜(∃ k, U k = some us) ∧ p.peerInfo'.id' ≠ me⌝ ∗
    ((⌜p.err' = GoInterface.nil⌝ ∗ hkvRespRcvd Hk rev p.resp') ∨
     (⌜p.resp' = null ∧ p.err' ≠ GoInterface.nil⌝ ∗ hkvErrOk p.err')))

end defs

end EtcdGrove
end Perennial
