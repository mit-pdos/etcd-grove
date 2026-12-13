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
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr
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
`□`, as the handler's answer that carries it). (#90 R2, lease handler, 2026-12-14) Called with a flag `ob` whose
`true` carries the grant witness `gw id` (the request's sender has seen `id`'s grant), its non-`nil` error is one
`errors.Is` tells apart from `lease.ErrLeaseNotFound` (`notLeaseNotFound`), or carries the not-found evidence `nf id`
at `ob = true` (etcd's: the lease revoked, or its KV authenticated). -/
def renewFnOk (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF) (rf : GoFunc) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (id : w64) (oτ0 : Option Nat) (ob : Bool),
    {{ http.srvReqCtxOk ctx ∗ X ∗ lease.realTimeLbX oτ0 ∗ □ (⌜ob = true⌝ -∗ gw id) }}
      (App (App (Val #rf) (Val #(GoInterface.ok ctx))) (Val #id))
    {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err); X ∗ handlerErrOk err ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜0 < sint.Z ttl⌝ ∗ □ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp id (τ0 : Rat) ttl) ∗
        (⌜err ≠ GoInterface.nil⌝ -∗ leasehttp.notLeaseNotFound err ∨ □ (⌜ob = true⌝ -∗ nf id)) }})

instance renewFnOk_persistent (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF)
    (rf : GoFunc) : Persistent (renewFnOk (GF := GF) X rp nf gw rf) := by
  unfold renewFnOk; infer_instance

/-- **`renewFnOk` is monotone in the promise** (#90 R2): a function giving `rp'` gives every `rp` it implies; and
in the evidence (`nf'` implies `nf`) and the witness (`gw` implies `gw'`). -/
theorem renewFnOk_mono (X : IProp GF) (rp rp' : w64 → Rat → w64 → IProp GF) (nf nf' gw gw' : w64 → IProp GF)
    (rf : GoFunc) :
    □ (∀ id τ0 ttl, rp' id τ0 ttl -∗ rp id τ0 ttl) ⊢ □ (∀ i, nf' i -∗ nf i) -∗ □ (∀ i, gw i -∗ gw' i) -∗
      renewFnOk X rp' nf' gw' rf -∗ renewFnOk X rp nf gw rf := by
  iintro #Hc #Hn #Hg #Hf
  iunfold renewFnOk at Hf
  iunfold renewFnOk
  iintro !> %ctx %id %oτ0 %ob %Φ !> ⟨Hcx, HX, Hlb, #Hw⟩ HΦ
  iapply Hf $$ %ctx %id %oτ0 %ob %Φ [Hcx HX Hlb]
  · iframe Hcx HX Hlb
    imodintro; iintro %hb; iapply Hg; iapply Hw $$ %hb
  inext
  iintro %ttl %err ⟨HX, He, Hp, Hnf⟩
  iapply HΦ
  iframe HX He
  isplitl [Hp]
  rotate_left
  · iintro %hn
    icases Hnf $$ %hn with (#Hl | #Hr)
    · ileft; iexact Hl
    · iright; imodintro; iintro %hb; iapply Hn; iapply Hr $$ %hb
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
def leaseHandlerOk (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF) (h : Loc) :
    IProp GF :=
  iprop(∃ hv : go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler, h ↦□ hv ∗
    waitchOk hv.waitch' ∗ renewFnOk X rp nf gw hv.renew' ∗ ttlFnOk X hv.timeToLive')

instance leaseHandlerOk_persistent (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF)
    (h : Loc) : Persistent (leaseHandlerOk (GF := GF) X rp nf gw h) := by
  unfold leaseHandlerOk; infer_instance

/-- **`leaseHandlerOk` is monotone in the promise, the evidence and the witness** (`renewFnOk_mono`). -/
theorem leaseHandlerOk_mono (X : IProp GF) (rp rp' : w64 → Rat → w64 → IProp GF) (nf nf' gw gw' : w64 → IProp GF)
    (h : Loc) :
    □ (∀ id τ0 ttl, rp' id τ0 ttl -∗ rp id τ0 ttl) ⊢ □ (∀ i, nf' i -∗ nf i) -∗ □ (∀ i, gw i -∗ gw' i) -∗
      leaseHandlerOk X rp' nf' gw' h -∗ leaseHandlerOk X rp nf gw h := by
  iintro #Hc #Hn #Hg #Hh
  iunfold leaseHandlerOk at Hh
  iunfold leaseHandlerOk
  icases Hh with ⟨%hv, #Hhv, #Hwc, #Hrf, #Htf⟩
  iexists hv
  iframe Hhv Hwc Htf
  iapply renewFnOk_mono X rp rp' nf nf' gw gw' $$ Hc Hn Hg Hrf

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

/-- (#90 R2 (B), r2lh 2026-12-14) **The protocol `P` admits the lease handler's answers, with the not-found
evidence `nf` and the grant witness `gw`**: `leaseProtoOk`, but a `404` on the keep-alive path (`LeasePrefix`) is not
an answer at any body: the request knowledge of a `POST /leases` gives, beside its send time `oτ0`, an optional id
`og` whose grant the sender has seen (`gw`, persistent), the body that id's request (`og = some i`), and the `404`
is an answer once it carries the not-found evidence `nf i` at `og = some i` (raft's: the network's `nfP`, `grantW`;
`raftProto`'s `/leases` clauses). Every other error status is an answer at any body, as in `leaseProtoOk`
(`leaseProtoOk_NF`: the old premise gives this at every `nf`, `gw`, with no grant witness, `og = none`). -/
def leaseProtoOkNF (P : http.Proto GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF) : Prop :=
  ∀ R : http.HReq, leasePath R →
    ¬ P.streamed R ∧
    (∀ (γk : GName) (st : w64) (w : List w8), st ∈ leaseErrStatuses → (st = W64 404 → R.path ≠ go!"/leases") →
      ⊢ P.resp R γk st w) ∧
    (∀ γk : GName, R.meth = go!"POST" → R.path = go!"/leases" →
      P.req R γk ⊢ ∃ (oτ0 : Option Nat) (og : Option w64), lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        □ (∀ i : w64, ⌜og = some i⌝ -∗ gw i) ∗
        □ (∀ c : EtcdPb.LeaseKeepAliveRespC,
          ⌜EtcdPb.leaseKeepAliveRespUfValid c ∧ EtcdPb.leaseKeepAliveRespSize c < 2 ^ 63 ∧ 0 < sint.Z c.ttl⌝ -∗
          □ (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp c.id (τ0 : Rat) c.ttl) -∗
          P.resp R γk (W64 200) (EtcdPb.leaseKeepAliveRespEnc c)) ∗
        □ ((□ ∀ i : w64, ⌜og = some i⌝ -∗ nf i) -∗ ∀ w : List w8, P.resp R γk (W64 404) w)) ∧
    (∀ (γk : GName) (w : List w8), R.path = leaseInternalPath → leaseTTLBodyOk w → ⊢ P.resp R γk (W64 200) w) ∧
    P.rhdr R [] ∧
    (∀ hs v, P.rhdr R hs → P.rhdr R (http.hdrSet hs go!"Content-Type" v)) ∧
    (∀ hs, P.rhdr R hs → P.rhdr R (http.hdrSet hs go!"Connection" go!"close")) ∧
    (∀ γk : GName, P.req R γk ⊢ ⌜raftLeaseReqOk R⌝)

/-- **`leaseProtoOk` gives `leaseProtoOkNF` at every `nf`, `gw`**: no grant witness (`og = none`), and its `404` is
an answer at any body. -/
theorem leaseProtoOk_NF (P : http.Proto GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF)
    (hP : leaseProtoOk P rp) : leaseProtoOkNF P rp nf gw := by
  intro R hR
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP R hR
  refine ⟨h1, fun γk st w hst _ => h2 γk st w hst, fun γk hm hp => ?_, h4, h5, h6, h7, h8⟩
  iintro Hq
  ihave ⟨%oτ0, Hlb, #Hf⟩ := h3 γk hm hp $$ Hq
  iexists oτ0, none
  isplitl [Hlb]
  · iexact Hlb
  isplitr
  · ipureintro; intro i h; cases h
  isplitr
  · imodintro; iintro %i %h; cases h
  isplitr
  · imodintro; iexact Hf
  · imodintro
    iintro - %w
    iapply h2 γk (W64 404) w (by simp [leaseErrStatuses])

/-- **A `POST /leases`'s request knowledge in raft's protocol, whole** (`raftProto_req_renew` keeps only the send
time): its registration with the grant id `og`, the body tie and the grant witness. -/
theorem raftProto_req_renewG (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") :
    (raftProto Rh).req R γk ⊢
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i) := by
  show iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i))) ⊢ _
  iintro ⟨-, -, -, -, H⟩
  iapply H
  ipureintro; exact ⟨hm, hp⟩

/-- **An answer of raft's protocol to a request on a lease path**, of a status other than `403`, `410` and a
keep-alive `200`, whose time-to-live clause holds, given its `404` clause (vacuous off `POST /leases` `404`). -/
theorem raftProto_resp_lease (Rh : RaftHttp GF) (R : http.HReq) (hR : leasePath R) (γk : GName) (st : w64)
    (w : List w8) (h403 : st ≠ W64 403) (h410 : st ≠ W64 410)
    (hl : R.meth = go!"POST" ∧ R.path = leaseInternalPath ∧ st = W64 200 → leaseTTLBodyOk w)
    (hk0 : ¬ (R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200)) :
    iprop(⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i) ⊢
    (raftProto Rh).resp R γk st w := by
  have hstr : ¬ streamPfx <+: R.path := by
    rcases hR with h | h <;> rw [h] <;> decide
  have hmem : R.path ≠ membersPath := by rcases hR with h | h <;> rw [h] <;> decide
  show _ ⊢ iprop(⌜raftRespOk R st w⌝ ∗
      (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
      (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
        □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
          ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
          leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
          ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
  iintro Hn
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
  · iexact Hn

/-- (#90 R2 (B), r2lh) **Raft's peer protocol admits the lease handler's answers with the network's not-found
evidence and grant witness** (`nfP`, `grantW`): no vacuity premise (`raftProto_leaseProtoOk`'s `raftNfVac`). The
`404` to a `POST /leases` carries `nfP i` at the request's registered id: `renewSentG_agree` ties the response's
registration to the request's. -/
theorem raftProto_leaseProtoOkNF (Rh : RaftHttp GF) :
    leaseProtoOkNF (raftProto Rh) Rh.γn.N.renewP Rh.γn.N.nfP Rh.γn.N.grantW := by
  haveI : ∀ i, Persistent (Rh.γn.N.grantW i) := Rh.γn.N.grantW_pers
  haveI : ∀ i, Persistent (Rh.γn.N.nfP i) := Rh.γn.N.nfP_pers
  intro R hR
  have hsnap : R.path ≠ snapPath := by rcases hR with h | h <;> rw [h] <;> decide
  refine ⟨fun h => hsnap h.2.1, fun γk st w hst h404 => ?_, fun γk hm hp => ?_, fun γk w hR' hw => ?_,
    verHdrOk_nil, fun hs v h => verHdrOk_set hs _ v (by decide) h,
    fun hs h => verHdrOk_set hs _ _ (by decide) h, fun γk => raftProto_req_leaseInternal Rh R γk⟩
  · have h200 : st ≠ W64 200 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    have h403 : st ≠ W64 403 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    refine BIBase.Entails.trans ?_
      (raftProto_resp_lease Rh R hR γk st w h403 h410 (fun h => absurd h.2.2 h200) (fun h => h200 h.2.2))
    iintro - %h
    exact absurd h.2.1 (h404 h.2.2)
  · iintro #Hq
    ihave H := raftProto_req_renewG Rh R γk hm hp $$ Hq
    icases H with ⟨%oτ0, %og, #Hs, #Hlb, %Ht, #Hg⟩
    iexists oτ0, og
    isplitr
    · iexact Hlb
    isplitr
    · ipureintro; exact Ht
    isplitr
    · imodintro; iexact Hg
    isplitr
    · imodintro
      iintro %c %hc #Hp
      iapply raftProto_resp_of_renew Rh R γk _ c hm hp rfl hc.1 hc.2.1 hc.2.2
      imodintro
      iintro %o' #Hs' %τ1 %hτ
      ihave #Hs0 := renewSent_of_G _ _ _ _ $$ Hs
      ihave %he := renewSent_agree Rh.γn.rnw γk _ _ $$ Hs0 Hs'
      subst he
      iapply Hp $$ %τ1 %hτ
    · imodintro
      iintro #Hn %w
      iapply raftProto_resp_lease Rh R hR γk (W64 404) w (by decide) (by decide)
        (fun h => absurd h.2.2 (by decide)) (fun h => absurd h.2.2 (by decide))
      iintro %_
      imodintro
      iintro %oτ1 %i #Hs'
      ihave %he := renewSentG_agree Rh.γn.rnw γk _ _ _ _ $$ Hs Hs'
      iapply Hn $$ %i %he.2
  · refine BIBase.Entails.trans ?_
      (raftProto_resp_lease Rh R hR γk _ w (by decide) (by decide) (fun _ => hw)
        (fun h => absurd (h.2.1.symm.trans hR') (by unfold leaseInternalPath; decide)))
    iintro - %h
    exact absurd (h.2.1.symm.trans hR') (by unfold leaseInternalPath; decide)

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
