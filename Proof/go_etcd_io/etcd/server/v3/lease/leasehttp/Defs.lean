/-
**The peer lease handler's vocabulary** (#85, 2026-12-04): `leasehttp.NewHandler(waitch, renew, timeToLive)`'s
handler (`server/lease/leasehttp/http.go:48-165`), mounted by etcd's peer mux at `LeasePrefix` and
`LeaseInternalPrefix` (`etcdhttp.newPeerHandler`). Lean-first.

* `leasePath R`: a request the mux routes to the handler.
* `leaseProtoOk P` (pure): the protocol `P` admits every answer the handler gives a request on a lease
  path (the #85 plan's per-handler form, issuecomment-7397436128: a handler spec is parametric in the
  network and address, with this premise), at any body but a time-to-live's `200`, which must be
  `leaseTTLBodyOk` (#89 Q1, 2026-12-04), and does not stream its body.
  `raftProto_leaseProtoOk`: raft's peer protocol does.
* `waitchOk wc` (persistent): `waitch()` returns a broadcast channel (`waitBcast`); etcd passes
  `s.ApplyWaitCommit` (`EtcdServer.ApplyWaitCommit.spec`).
* `waitBcast_receive`: a receive from `waitch()`'s channel returns.
* (lease timing S5, 2026-12-06: the fix moved the lessor calls into the server, and the handler keeps two
  functions instead of the lessor) `renewFnOk X rf`, `ttlFnOk X tf` (persistent): what the handler asks of its
  `renew` and `timeToLive` functions, etcd's `s.leaseRenewAsPrimary` and `s.leaseTimeToLiveAsPrimary`, which it
  lends the request's resource `X` (2026-12-07, ledger: a parameter, was `levelTok 0`; etcd's is the level-0
  token and a reader slot of the read loop's lock); `handlerErrOk err`, the errors they may return.
* `leaseHandlerOk X h` (persistent): `h` is `NewHandler`'s result over such functions (until S5
  `leaseHandlerOk h γl`, over the lessor of `γl`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Base
public import Proof.net.http.ReqContextInterim
public import Proof.errors.ErrStr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeList
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease

namespace leasehttp

/-- The handler's paths (`LeasePrefix`, `LeaseInternalPrefix`). -/
def leasePath (R : http.HReq) : Prop :=
  R.path = go!"/leases" ∨ R.path = go!"/leases/internal"

/-- Every error status the handler answers with: `405` (not a `POST`), `413` (a body over
`maxLeaseHTTPRequestSize`), `400` (a body unread or undecodable, or an unknown path), `408` (the
applied index's wait timed out), `404` (no such lease), `500` (a renewal's other error, an encoding
error, or a demoted lease). Its other status is `200` (the encoded answer). -/
def leaseErrStatuses : List w64 :=
  [W64 400, W64 404, W64 405, W64 408, W64 413, W64 500]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The protocol `P` admits the lease handler's answers** (see the file header): on a lease path,
the body is not streamed, every status of `leaseErrStatuses` is a response at any body, a `200` is
one on the keep-alive path (`LeasePrefix`) at a `leaseKABodyOk` body (#90 R2 (D)(a), 2026-12-12: what a forwarding
member's `RenewHTTP` decodes; was: any body) and at a `leaseTTLBodyOk` body (#89 Q1,
2026-12-04: what a forwarding member's `leaseTimeToLive` decodes; was: any body), and the
headers the handler commits are the protocol's: none, then `Content-Type` set to anything, and the
server's own `Connection: close` (`http.MaxBytesReader` past its limit,
`notes/axiom-review/http-connclose.md`). (lease 7(b) Phase A, 2026-12-09, coordinator-E #84 7554378994) And its
request knowledge of a `POST` to the time-to-live path gives a body with the time-to-live request set
(`rafthttp`'s `raftLeaseReqOk`): what the handler's `nil`-request arm needs
(`nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`). (#90 R2 texts 3+4, 2026-12-12) A `200` to a `POST` on the
keep-alive path: the request knowledge gives a send time `oτ0` with `realTimeLbX oτ0`, and the encoding of a
decodable `c` is an answer once it carries the promise `rp c.id τ0 c.ttl` at `oτ0 = some τ0` (raft's: the network's
`renewP`, `raftProto`'s `/leases` clauses). -/
def leaseProtoOk (P : http.Proto GF) (rp : w64 → Rat → w64 → IProp GF) : Prop :=
  ∀ R : http.HReq, leasePath R →
    ¬ P.streamed R ∧
    (∀ (γk : GName) (st : w64) (w : List w8), st ∈ leaseErrStatuses → ⊢ P.resp R γk st w) ∧
    (∀ γk : GName, R.meth = go!"POST" → R.path = go!"/leases" →
      P.req R γk ⊢ ∃ oτ0 : Option Nat, lease.realTimeLbX oτ0 ∗
        □ ∀ c : EtcdPb.LeaseKeepAliveRespC,
          ⌜EtcdPb.leaseKeepAliveRespUfValid c ∧ EtcdPb.leaseKeepAliveRespSize c < 2 ^ 63 ∧ 0 < sint.Z c.ttl⌝ -∗
          □ (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp c.id (τ0 : Rat) c.ttl) -∗
          P.resp R γk (W64 200) (EtcdPb.leaseKeepAliveRespEnc c)) ∧
    (∀ (γk : GName) (w : List w8), R.path = leaseInternalPath → leaseTTLBodyOk w → ⊢ P.resp R γk (W64 200) w) ∧
    P.rhdr R [] ∧
    (∀ hs v, P.rhdr R hs → P.rhdr R (http.hdrSet hs go!"Content-Type" v)) ∧
    (∀ hs, P.rhdr R hs → P.rhdr R (http.hdrSet hs go!"Connection" go!"close")) ∧
    (∀ γk : GName, P.req R γk ⊢ ⌜raftLeaseReqOk R⌝)

/-- **`waitch()` returns a broadcast channel** (persistent). -/
def waitchOk (wc : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #wc) (Val #())) {{ (ch : Loc), RET #ch; ∃ Q : IProp GF, waitBcast ch Q }})

instance waitchOk_persistent (wc : GoFunc) : Persistent (waitchOk (GF := GF) wc) := by
  unfold waitchOk; infer_instance

/-- **An error the handler can classify and print** (persistent): `nil`, or a value whose `Error()`
returns some string and which is of a well-formed error tree (`http.errTreeOk`), so that
`errors.Is(err, lease.ErrLeaseNotFound)` returns (`errors.Is.spec`). An `errors.New` error is one
(`http.errorString_errStrOk`). -/
def handlerErrOk (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ ∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei⌝ ∗
    (□ ∀ Φ : val → IProp GF, ▷ (∀ s : GoString, Φ #s) -∗
      WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }}) ∗
    http.errTreeOk ei)

instance handlerErrOk_persistent (err : GoInterface) : Persistent (handlerErrOk (GF := GF) err) := by
  unfold handlerErrOk; infer_instance

/-- **The handler's `renew` function** (persistent; lease timing S5, 2026-12-06): what etcd's
`s.leaseRenewAsPrimary` must give. Called, any number of times and concurrently, at the context of a
request the server handed the handler, a context (`http.srvReqCtxOk`, `r.Context()`; 2026-12-07) and some lease id, with the
request's resource `X` the handler lends it (2026-12-07, ledger: was `levelTok 0`; etcd's server needs the
level-0 token and a reader slot of its read loop's lock), it returns some TTL and an error, with `X`
back and the error one the handler can classify and print (`handlerErrOk`). Nothing is asked of
the TTL: the handler encodes whatever it is. (#90 R2 text 6, 2026-12-12) Called with the request's send time
`oτ0` (`realTimeLbX oτ0`), its `nil` error carries the renewal promise `rp id τ0 ttl` at `oτ0 = some τ0` (etcd's
`rp`: the KV's `renewPromiseK`, or the network's `renewP` behind the tie; text 6's `N.renewP`, abstracted; persistent,
`□`, as the handler's answer that carries it). -/
def renewFnOk (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (rf : GoFunc) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (id : w64) (oτ0 : Option Nat),
    {{ http.srvReqCtxOk ctx ∗ X ∗ lease.realTimeLbX oτ0 }}
      (App (App (Val #rf) (Val #(GoInterface.ok ctx))) (Val #id))
    {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err); X ∗ handlerErrOk err ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜0 < sint.Z ttl⌝ ∗ □ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp id (τ0 : Rat) ttl) }})

instance renewFnOk_persistent (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (rf : GoFunc) :
    Persistent (renewFnOk (GF := GF) X rp rf) := by
  unfold renewFnOk; infer_instance

/-- **`renewFnOk` is monotone in the promise** (#90 R2): a function giving `rp'` gives every `rp` it implies. -/
theorem renewFnOk_mono (X : IProp GF) (rp rp' : w64 → Rat → w64 → IProp GF) (rf : GoFunc) :
    □ (∀ id τ0 ttl, rp' id τ0 ttl -∗ rp id τ0 ttl) ⊢ renewFnOk X rp' rf -∗ renewFnOk X rp rf := by
  iintro #Hc #Hf
  iunfold renewFnOk at Hf
  iunfold renewFnOk
  iintro !> %ctx %id %oτ0 %Φ !> Hpre HΦ
  iapply Hf $$ %ctx %id %oτ0 %Φ Hpre
  inext
  iintro %ttl %err ⟨HX, He, Hp⟩
  iapply HΦ
  iframe HX He
  iintro %hn
  ihave ⟨%Ht, #Hp'⟩ := Hp $$ %hn
  isplitr
  · ipureintro; exact Ht
  imodintro
  iintro %τ0 %ho
  iapply Hc
  iapply Hp' $$ %τ0 %ho

/-- **The handler's `timeToLive` function** (persistent; lease timing S5, 2026-12-06): what etcd's
`s.leaseTimeToLiveAsPrimary` must give. Called at a server request's context, a context (`http.srvReqCtxOk`) with the
request's resource `X` (2026-12-07, ledger: was `levelTok 0`) and a `*pb.LeaseTimeToLiveRequest` the
handler built (`req ↦ v`, owned, which it keeps), it returns `X` and either no error and a response frozen at a value `c`
(`leaseTTLRespRoC`: what `proto.Marshal` reads of the handler's
`&leasepb.LeaseInternalResponse{LeaseTimeToLiveResponse: resp}`) with its header set (what
`leaseTTLBodyOk` asks) and whose `LeaseInternalResponse` encoding is below `proto.Marshal`'s `2^48`
bytes, or a non-`nil` error the handler can classify and print (`handlerErrOk`). -/
def ttlFnOk (X : IProp GF) (tf : GoFunc) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (req : Loc)
      (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest),
    {{ http.srvReqCtxOk ctx ∗ X ∗ req ↦ v }}
      (App (App (Val #tf) (Val #(GoInterface.ok ctx))) (Val #req))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); X ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.LeaseTTLRespC, EtcdPb.leaseTTLRespRoC resp c ∗
            ⌜(∃ hd, c.header = some hd) ∧ EtcdPb.leaseIntRespSize ⟨some c, []⟩ < 2 ^ 48⌝) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ handlerErrOk err)) }})

instance ttlFnOk_persistent (X : IProp GF) (tf : GoFunc) : Persistent (ttlFnOk (GF := GF) X tf) := by
  unfold ttlFnOk; infer_instance

/-- **`h` is the lease handler over `waitch`, `renew` and `timeToLive` functions keeping `waitchOk`,
`renewFnOk` and `ttlFnOk`** (persistent; lease timing S5, 2026-12-06: until then over the lessor of
`γl`). -/
def leaseHandlerOk (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (h : Loc) : IProp GF :=
  iprop(∃ hv : go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler, h ↦□ hv ∗
    waitchOk hv.waitch' ∗ renewFnOk X rp hv.renew' ∗ ttlFnOk X hv.timeToLive')

instance leaseHandlerOk_persistent (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (h : Loc) :
    Persistent (leaseHandlerOk (GF := GF) X rp h) := by
  unfold leaseHandlerOk; infer_instance

/-- **`leaseHandlerOk` is monotone in the promise** (`renewFnOk_mono`). -/
theorem leaseHandlerOk_mono (X : IProp GF) (rp rp' : w64 → Rat → w64 → IProp GF) (h : Loc) :
    □ (∀ id τ0 ttl, rp' id τ0 ttl -∗ rp id τ0 ttl) ⊢ leaseHandlerOk X rp' h -∗ leaseHandlerOk X rp h := by
  iintro #Hc #Hh
  iunfold leaseHandlerOk at Hh
  iunfold leaseHandlerOk
  icases Hh with ⟨%hv, #Hhv, #Hwc, #Hrf, #Htf⟩
  iexists hv
  iframe Hhv Hwc Htf
  iapply renewFnOk_mono X rp rp' $$ Hc Hrf

open Iris.ProofMode in
/-- **A receive from `waitBcast`** returns, with `□ Q` (as the read loop's `bcastOrClosed_receive`,
which this package cannot import): the select on `h.waitch()`. -/
theorem waitBcast_receive (ch : Loc) (Q : IProp GF) :
    waitBcast ch Q ⊢ ∃ γ : ChanNames, isChan ch γ Unit ∗
      □ (∀ Φ : Unit → Bool → IProp GF, (□ Q -∗ Φ () false) -∗ recvAu γ Unit Φ) := by
  iintro #H
  iunfold waitBcast at H
  icases H with (⟨%γ, #Hb⟩ | ⟨%γ, #Hc, #Hi, #HQ⟩)
  · iexists γ
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hb
    iintro !> %Φ HΦ
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hb
    iintro ⟨#HQ', -⟩
    iapply HΦ $$ HQ'
  · iexists γ
    iframe Hc
    iintro !> %Φ HΦ
    ihave HΦ' := HΦ $$ HQ
    unfold recvAu
    iapply ncfupd_of_fupd
    iinv Hi with Hst Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists .Closed []
    iframe Hst
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ Hch with -
    imodintro
    iexact HΦ'

/-- **Raft's peer protocol admits the lease handler's answers**: no `403` or `410` among them, a
lease path is neither `/raft` nor the snapshot path (so not streamed) nor under the stream prefix,
a `200` at the keep-alive path is not at `leaseInternalPath` and one at a `leaseTTLBodyOk` body meets
its clause, and `verHdrOk` reads only `X-Server-Version`. (#90 R2 (iv-b), interim) Its `404` to a `POST /leases`
over a vacuous not-found evidence (`raftNfVac`): the lease handler's own evidence (`srvNet_nfP_intro`) is the next
step. -/
theorem raftProto_leaseProtoOk (Rh : RaftHttp GF) (hnf : raftNfVac Rh) :
    leaseProtoOk (raftProto Rh) Rh.γn.N.renewP := by
  intro R hR
  have hraft : R.path ≠ go!"/raft" := by rcases hR with h | h <;> rw [h] <;> decide
  have hsnap : R.path ≠ snapPath := by rcases hR with h | h <;> rw [h] <;> decide
  have hstr : ¬ streamPfx <+: R.path := by
    rcases hR with h | h <;> rw [h] <;> decide
  have hmem : R.path ≠ membersPath := by rcases hR with h | h <;> rw [h] <;> decide
  -- every answer of a status other than `403`, `410` whose time-to-live clause holds
  have hgen : ∀ γk st w, st ≠ W64 403 → st ≠ W64 410 →
      (R.meth = go!"POST" ∧ R.path = leaseInternalPath ∧ st = W64 200 → leaseTTLBodyOk w) →
      ¬ (R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200) →
      ⊢ (raftProto Rh).resp R γk st w := by
    intro γk st w h403 h410 hl hk0
    show ⊢ iprop(⌜raftRespOk R st w⌝ ∗
      (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
      (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
        □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
          ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
          leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
          ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
    iintro
    isplitr
    · ipureintro; exact ⟨fun _ => h403, h410, fun h => absurd h.2 hmem, hl, fun h => absurd h hk0⟩
    isplitr
    · iintro %h
      exfalso
      exact hstr h.2
    isplitr
    · iintro %h
      exfalso
      exact hk0 h
    · iintro %_
      imodintro
      iintro %oτ0 %i -
      iapply hnf i
  refine ⟨fun h => hsnap h.2.1, fun γk st w hst => ?_, fun γk hm hp => ?_, fun γk w hR' hw => ?_,
    verHdrOk_nil, fun hs v h => verHdrOk_set hs _ v (by decide) h,
    fun hs h => verHdrOk_set hs _ _ (by decide) h, fun γk => raftProto_req_leaseInternal Rh R γk⟩
  · have h200 : st ≠ W64 200 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    have h403 : st ≠ W64 403 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    exact hgen γk st w h403 h410 (fun h => absurd h.2.2 h200) (fun h => h200 h.2.2)
  · -- (#90 R2 texts 3+4) the request's registration gives the send time; the promise, persistent, at it
    iintro #Hq
    ihave H := raftProto_req_renew Rh R γk hm hp $$ Hq
    icases H with ⟨%oτ0, #Hs, #Hlb⟩
    iexists oτ0
    isplitr
    · iexact Hlb
    imodintro
    iintro %c %hc #Hp
    iapply raftProto_resp_of_renew Rh R γk _ c hm hp rfl hc.1 hc.2.1 hc.2.2
    imodintro
    iintro %o' #Hs' %τ1 %hτ
    ihave %he := renewSent_agree Rh.γn.rnw γk _ _ $$ Hs Hs'
    subst he
    iapply Hp $$ %τ1 %hτ
  · exact hgen γk _ w (by decide) (by decide) (fun _ => hw)
      (fun h => absurd (h.2.1.symm.trans hR') (by unfold leaseInternalPath; decide))

/-- **A `200` of `P` to `POST /leases/internal` is an answer `TimeToLiveHTTP` can decode** (pure; T5(b),
2026-12-05, ledger): its body is `leaseTTLBodyOk` (the encoding of a `LeaseInternalResponse` with its
time-to-live response and header set, unknown fields valid), what `TimeToLiveHTTP.spec` takes of its host's
protocol beside `leaseProtoOk`. -/
def ttlProtoOk (P : http.Proto GF) : Prop :=
  ∀ (R : http.HReq) (γk : GName) (w : List w8), R.meth = go!"POST" → R.path = leaseInternalPath →
    P.resp R γk (W64 200) w ⊢ ⌜leaseTTLBodyOk w⌝

/-- **Raft's peer protocol answers `/leases/internal` decodably** (`raftProto_resp_leaseInternal`). -/
theorem raftProto_ttlProtoOk (Rh : RaftHttp GF) : ttlProtoOk (raftProto Rh) :=
  fun R γk w hm hp => raftProto_resp_leaseInternal Rh R γk w hm hp

end defs

end leasehttp

end EtcdGrove
end Perennial
