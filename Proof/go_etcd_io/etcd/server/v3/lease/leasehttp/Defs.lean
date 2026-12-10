/-
**The peer lease handler's vocabulary** (#85, 2026-12-04): `leasehttp.NewHandler(l, waitch)`'s handler
(`server/lease/leasehttp/http.go:49-163`), mounted by etcd's peer mux at `LeasePrefix` and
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
* `leaseHandlerOk h γl wc` (persistent): `h` is `NewHandler`'s result over the lessor of `γl`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Base
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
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
one at any body on the keep-alive path (`LeasePrefix`) and at a `leaseTTLBodyOk` body (#89 Q1,
2026-12-04: what a forwarding member's `leaseTimeToLive` decodes; was: any body), and the
headers the handler commits are the protocol's: none, then `Content-Type` set to anything, and the
server's own `Connection: close` (`http.MaxBytesReader` past its limit,
`notes/axiom-review/http-connclose.md`). (lease 7(b) Phase A, 2026-12-09, coordinator-E #84 7554378994) And its
request knowledge of a `POST` to the time-to-live path gives a body with the time-to-live request set
(`rafthttp`'s `raftLeaseReqOk`): what the handler's `nil`-request arm needs
(`nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`). -/
def leaseProtoOk (P : http.Proto GF) : Prop :=
  ∀ R : http.HReq, leasePath R →
    ¬ P.streamed R ∧
    (∀ (γk : GName) (st : w64) (w : List w8), st ∈ leaseErrStatuses → ⊢ P.resp R γk st w) ∧
    (∀ (γk : GName) (w : List w8), R.path = go!"/leases" → ⊢ P.resp R γk (W64 200) w) ∧
    (∀ (γk : GName) (w : List w8), leaseTTLBodyOk w → ⊢ P.resp R γk (W64 200) w) ∧
    P.rhdr R [] ∧
    (∀ hs v, P.rhdr R hs → P.rhdr R (http.hdrSet hs go!"Content-Type" v)) ∧
    (∀ hs, P.rhdr R hs → P.rhdr R (http.hdrSet hs go!"Connection" go!"close")) ∧
    (∀ γk : GName, P.req R γk ⊢ ⌜raftLeaseReqOk R⌝)

/-- **`waitch()` returns a broadcast channel** (persistent). -/
def waitchOk (wc : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #wc) (Val #())) {{ (ch : Loc), RET #ch; ∃ Q : IProp GF, waitBcast ch Q }})

instance waitchOk_persistent (wc : GoFunc) : Persistent (waitchOk (GF := GF) wc) := by
  unfold waitchOk; infer_instance

/-- **`h` is the lease handler of the lessor of `γl`** (persistent): its `l` field the real lessor at
some `lp` (`lessorIface lp`, with its invariant and reader pool), its `waitch` field `wc` keeping
`waitchOk`; and the thread bound the lessor's calls ask (`Renew`, `Remaining`, `Keys`). -/
def leaseHandlerOk (h : Loc) (γl : GName) : IProp GF :=
  iprop(∃ (hv : go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler) (lp : Loc), h ↦□ hv ∗
    ⌜hv.l' = lease.lessorIface lp⌝ ∗ lease.lessorInv lp γl ∗ lease.lessorRdPool γl ∗
    waitchOk hv.waitch' ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝)

instance leaseHandlerOk_persistent (h : Loc) (γl : GName) :
    Persistent (leaseHandlerOk (GF := GF) h γl) := by
  unfold leaseHandlerOk; infer_instance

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

section lemmas
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **A lease found in the history has its `ttl` field read-only**: what `l.TTL()` reads, for the
handler's `GrantedTTL` (as `lease.leaseLiveFrom_ttl`, without the value's tie to the history). -/
theorem leaseLiveFrom_ttlField (γl : GName) (m : Nat) (id : w64) (l : Loc) (E : CoPset)
    (hE : ↑lease.lessorRdN ⊆ E) :
    lease.lessorRdInv (GF := GF) γl ∗ lease.leaseLiveFrom γl m id l ⊢
      |={E}=> ∃ t : w64, lease.lsF go!"ttl" l ↦□ t := by
  unfold lease.lessorRdInv lease.leaseLiveFrom lease.lessorAt
  iintro ⟨⟨%γr, #Hp, #Hinv⟩, #⟨%i, %σ, %Hi, %γr2, #Hp2, #Hidx⟩⟩
  ihave %H2 := lease.lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H2
  iinv Hinv with Hb Hclose
  iunfold lease.lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Ha, >HS, >%Hok, >%Hmono, HU, #>Htie, Hids⟩
  ihave %Hhs := mono_list_auth_idx_lookup γr.1 _ hs i σ $$ Ha Hidx
  ihave #Hσ := BigSepL.bigSepL_lookup (Φ := fun _ σ => lease.ttlTie (GF := GF) σ) Hhs $$ Htie
  iunfold lease.ttlTie at Hσ
  icases Hσ with ⟨-, #Hm⟩
  ihave ⟨%t', -, #Ht2⟩ := BigSepM.bigSepM_lookup (Φ := fun i x => (iprop(∃ t' : w64,
    ⌜σ.2.2.lookup i = some t'⌝ ∗ lease.lsF go!"ttl" x ↦□ t') : IProp GF))
    (show Iris.Std.PartialMap.get? σ.1 id = some l from Hi.2) $$ Hm
  imod Hclose $$ [Ha HS HU Hids] with -
  · inext; iunfold lease.lessorRdBody; iexists hs, Sm; iframe Ha HS HU Htie Hids; ipureintro
    exact ⟨Hok, Hmono⟩
  imodintro
  iexists t'
  iexact Ht2

end lemmas

/-- **Raft's peer protocol admits the lease handler's answers**: no `403` or `410` among them, a
lease path is neither `/raft` nor the snapshot path (so not streamed) nor under the stream prefix,
a `200` at the keep-alive path is not at `leaseInternalPath` and one at a `leaseTTLBodyOk` body meets
its clause, and `verHdrOk` reads only `X-Server-Version`. -/
theorem raftProto_leaseProtoOk (Rh : RaftHttp GF) : leaseProtoOk (raftProto Rh) := by
  intro R hR
  have hraft : R.path ≠ go!"/raft" := by rcases hR with h | h <;> rw [h] <;> decide
  have hsnap : R.path ≠ snapPath := by rcases hR with h | h <;> rw [h] <;> decide
  have hstr : ¬ streamPfx <+: R.path := by
    rcases hR with h | h <;> rw [h] <;> decide
  have hmem : R.path ≠ membersPath := by rcases hR with h | h <;> rw [h] <;> decide
  -- every answer of a status other than `403`, `410` whose time-to-live clause holds
  have hgen : ∀ γk st w, st ≠ W64 403 → st ≠ W64 410 →
      (R.meth = go!"POST" ∧ R.path = leaseInternalPath ∧ st = W64 200 → leaseTTLBodyOk w) →
      ⊢ (raftProto Rh).resp R γk st w := by
    intro γk st w h403 h410 hl
    show ⊢ iprop(⌜raftRespOk R st w⌝ ∗
      (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w))
    iintro
    isplitr
    · ipureintro; exact ⟨fun _ => h403, h410, fun h => absurd h.2 hmem, hl⟩
    · iintro %h
      exfalso
      exact hstr h.2
  refine ⟨fun h => hsnap h.2.1, fun γk st w hst => ?_, fun γk w hp => ?_, fun γk w hw => ?_,
    verHdrOk_nil, fun hs v h => verHdrOk_set hs _ v (by decide) h,
    fun hs h => verHdrOk_set hs _ _ (by decide) h, fun γk => raftProto_req_leaseInternal Rh R γk⟩
  · have h200 : st ≠ W64 200 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    have h403 : st ≠ W64 403 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp [leaseErrStatuses] at hst
    exact hgen γk st w h403 h410 (fun h => absurd h.2.2 h200)
  · exact hgen γk _ w (by decide) (by decide)
      (fun h => absurd (h.2.1.symm.trans hp) (by unfold leaseInternalPath; decide))
  · exact hgen γk _ w (by decide) (by decide) (fun _ => hw)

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
