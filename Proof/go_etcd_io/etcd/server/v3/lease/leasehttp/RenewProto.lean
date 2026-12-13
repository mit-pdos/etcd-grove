/-
**R2's `/leases` hop, the client's vocabulary** (#90 lease timing, R2, 2026-12-12; design `/shared/tmp/lease-renew-r2.md`,
ledger "2026-12-11 R2"). A renewal forwarded by `RenewHTTP` must bring the leader's renewal promise back, at the
follower's send time `oτ0`, which the wire does not carry. So the send time is bound to the request's ticket `γk` in a
registry (`renewSent γr γk oτ0`, as `rafthttp`'s `streamReg` binds a stream's connection), and the protocol of the
leader's host is asked two laws (`renewProtoOk P γr K rp`): the request `RenewHTTP` sends is in the protocol given its
registration and the request knowledge `K oτ0` (etcd's: `lease.realTimeLbX oτ0`), and a decodable `200` answer to it
gives the promise `rp id τ0 ttl` at the registered `oτ0`.

Everything here is abstract in the protocol `P`, the knowledge `K` and the promise `rp`: no trusted text changes.
Raft's peer protocol meets `renewProtoOk` only once `raftProto` gains the `/leases` clauses (ledger texts 3 and 4:
trusted, E's ruling pending).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace leasehttp

/-- **The request `RenewHTTP` sends**, of body `bs`: `POST host/leases`, its one header
`Content-Type: application/protobuf`. -/
abbrev renewHReq (host : GoString) (bs : List w8) : http.HReq :=
  ⟨go!"POST", host, go!"/leases", http.hdrSet [] go!"Content-Type" go!"application/protobuf", bs⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The protocol `P` carries a renewal's send time and its promise** (pure): `RenewHTTP`'s request is not
streamed; registered at `oτ0` with the knowledge `K oτ0`, it is a request of `P`; and `P`'s `200` answer to it, a
decodable `LeaseKeepAliveResponse` `c`, gives the promise `rp c.id τ0 c.ttl` at the registered `oτ0 = some τ0`; (session 3) and every `200` answer to it is
such a body (as `ttlProtoOk` for `/leases/internal`): `RenewHTTP` wraps a decode error with `fmt.Errorf`'s `%w`, of
which nothing says it is not `ErrLeaseNotFound` (`proto.Unmarshal`'s errors are unspecified). -/
def renewProtoOk (P : http.Proto GF) (γr : GName) (K : Option Nat → IProp GF)
    (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF) : Prop :=
  (∀ host bs, ¬ P.streamed (renewHReq host bs)) ∧
  (∀ host bs γk oτ0 (og : Option w64), renewSentG γr γk oτ0 og ∗ K oτ0 ∗
      ⌜∀ i, og = some i → bs = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗ □ (∀ i : w64, ⌜og = some i⌝ -∗ gw i) ⊢
    P.req (renewHReq host bs) γk) ∧
  (∀ host bs γk oτ0 (c : EtcdPb.LeaseKeepAliveRespC), EtcdPb.leaseKeepAliveRespUfValid c →
    P.resp (renewHReq host bs) γk (W64 200) (EtcdPb.leaseKeepAliveRespEnc c) ∗ renewSent γr γk oτ0 ⊢
      ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp c.id (τ0 : Rat) c.ttl) ∧
  (∀ host bs γk w, P.resp (renewHReq host bs) γk (W64 200) w ⊢
    ⌜∃ c : EtcdPb.LeaseKeepAliveRespC, w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝) ∧
  (∀ host bs γk w oτ0 (i : w64), P.resp (renewHReq host bs) γk (W64 404) w ∗ renewSentG γr γk oτ0 (some i) ⊢ nf i)

/-- **`renewProtoOk`'s fourth law at raft's peer protocol** (#90 R2 (D)(a), coordinator-E #84 7643037197): every `200`
to `RenewHTTP`'s `POST /leases` is `leaseKABodyOk` (`raftRespOk`'s clause, `raftProto_resp_leases`). -/
theorem raftProto_renew_decodable (Rh : RaftHttp GF) (host : GoString) (bs : List w8) (γk : GName) (w : List w8) :
    (raftProto Rh).resp (renewHReq host bs) γk (W64 200) w ⊢
      ⌜∃ c : EtcdPb.LeaseKeepAliveRespC, w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ :=
  raftProto_resp_leases Rh _ γk w rfl rfl

/-- (#90 R2, the forwarded `404`) **A registered renewal's `POST /leases`, with its grant witness, is in a member's
protocol**: `raftProto`'s `/leases` request clause at the ticket's `og`, the body tie and the witness. -/
theorem raftProto_req_of_renewG (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") (oτ0 : Option Nat) (og : Option w64) :
    renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
      ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
      □ (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i) ⊢ (raftProto Rh).req R γk := by
  show _ ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  iintro ⟨#Hs, #Hk, %Ht, #Hg⟩
  isplitr
  · iintro %hr
    rw [hp] at hr
    exact absurd hr.2.1 (by decide)
  isplitr
  · iintro %hg
    rw [hm] at hg
    exact absurd hg.1 (by decide)
  isplitr
  · iintro %hs
    rw [hp] at hs
    exact absurd hs.2.1 (by decide)
  isplitr
  · ipureintro; intro hl
    rw [hp] at hl
    exact absurd hl.2 (by unfold leaseInternalPath; decide)
  · iintro -
    iexists oτ0, og
    iframe Hs Hk
    isplitr
    · ipureintro; exact Ht
    · iexact Hg

/-- (#90 R2, the forwarded `404`) **What a client learns of a `POST /leases` answer's `404`**: at every registration of
the ticket with a grant witness `some i`, the network's not-found evidence of `i`. -/
theorem raftProto_resp_404 (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (w : List w8)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") :
    (raftProto Rh).resp R γk (W64 404) w ⊢
      □ ∀ (oτ0 : Option Nat) (i : w64), renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i := by
  show iprop(⌜raftRespOk R (W64 404) w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk (W64 404) w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 404) = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 404) = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨-, -, -, H⟩
  iapply H
  ipureintro; exact ⟨hm, hp, rfl⟩

/-- **Raft's peer protocol carries a renewal's send time and its promise** (#90 R2 texts 3+4): `RenewHTTP`'s
`POST /leases` is not streamed (not the snapshot path), a registered one is a request of the protocol
(`raftProto_req_of_renew`), a `200` to it gives the network's renewal promise at the registered time
(`raftProto_resp_renew`), and is decodable (`raftProto_renew_decodable`). -/
theorem raftProto_renewProtoOk (Rh : RaftHttp GF) :
    renewProtoOk (raftProto Rh) Rh.γn.rnw lease.realTimeLbX Rh.γn.N.renewP Rh.γn.N.nfP Rh.γn.N.grantW := by
  refine ⟨fun host bs h => ?_, fun host bs γk oτ0 og => raftProto_req_of_renewG Rh (renewHReq host bs) γk rfl rfl oτ0 og,
    fun host bs γk oτ0 c hv => ?_, fun host bs γk w => raftProto_renew_decodable Rh host bs γk w,
    fun host bs γk w oτ0 i => ?_⟩
  · have hne : ¬ (go!"/leases" = snapPath) := by decide
    exact hne (show snapStreamed (renewHReq host bs) from h).2.1
  · iintro ⟨Hr, #Hs⟩
    ihave #H := raftProto_resp_renew Rh (renewHReq host bs) γk _ rfl rfl $$ Hr
    have hcw : EtcdPb.leaseKeepAliveRespEnc c = EtcdPb.leaseKeepAliveRespEnc c ∧
        EtcdPb.leaseKeepAliveRespUfValid c := ⟨rfl, hv⟩
    ispecialize H $$ %c %oτ0 %hcw Hs
    iexact H
  · iintro ⟨Hr, #Hs⟩
    ihave #H := raftProto_resp_404 Rh (renewHReq host bs) γk w rfl rfl $$ Hr
    iapply H $$ Hs

end defs

end leasehttp

end EtcdGrove
end Perennial

end
