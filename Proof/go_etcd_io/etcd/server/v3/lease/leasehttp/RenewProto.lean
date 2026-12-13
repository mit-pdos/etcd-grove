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
    (rp : w64 → Rat → w64 → IProp GF) : Prop :=
  (∀ host bs, ¬ P.streamed (renewHReq host bs)) ∧
  (∀ host bs γk oτ0, renewSent γr γk oτ0 ∗ K oτ0 ⊢ P.req (renewHReq host bs) γk) ∧
  (∀ host bs γk oτ0 (c : EtcdPb.LeaseKeepAliveRespC), EtcdPb.leaseKeepAliveRespUfValid c →
    P.resp (renewHReq host bs) γk (W64 200) (EtcdPb.leaseKeepAliveRespEnc c) ∗ renewSent γr γk oτ0 ⊢
      ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp c.id (τ0 : Rat) c.ttl) ∧
  (∀ host bs γk w, P.resp (renewHReq host bs) γk (W64 200) w ⊢
    ⌜∃ c : EtcdPb.LeaseKeepAliveRespC, w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝)

/-- **`renewProtoOk`'s fourth law at raft's peer protocol** (#90 R2 (D)(a), coordinator-E #84 7643037197): every `200`
to `RenewHTTP`'s `POST /leases` is `leaseKABodyOk` (`raftRespOk`'s clause, `raftProto_resp_leases`). -/
theorem raftProto_renew_decodable (Rh : RaftHttp GF) (host : GoString) (bs : List w8) (γk : GName) (w : List w8) :
    (raftProto Rh).resp (renewHReq host bs) γk (W64 200) w ⊢
      ⌜∃ c : EtcdPb.LeaseKeepAliveRespC, w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ :=
  raftProto_resp_leases Rh _ γk w rfl rfl

/-- **Raft's peer protocol carries a renewal's send time and its promise** (#90 R2 texts 3+4): `RenewHTTP`'s
`POST /leases` is not streamed (not the snapshot path), a registered one is a request of the protocol
(`raftProto_req_of_renew`), a `200` to it gives the network's renewal promise at the registered time
(`raftProto_resp_renew`), and is decodable (`raftProto_renew_decodable`). -/
theorem raftProto_renewProtoOk (Rh : RaftHttp GF) :
    renewProtoOk (raftProto Rh) Rh.γn.rnw lease.realTimeLbX Rh.γn.N.renewP := by
  refine ⟨fun host bs h => ?_, fun host bs γk oτ0 => raftProto_req_of_renew Rh _ γk rfl rfl oτ0,
    fun host bs γk oτ0 c hv => ?_, fun host bs γk w => raftProto_renew_decodable Rh host bs γk w⟩
  · have hne : ¬ (go!"/leases" = snapPath) := by decide
    exact hne (show snapStreamed (renewHReq host bs) from h).2.1
  · iintro ⟨Hr, #Hs⟩
    ihave #H := raftProto_resp_renew Rh (renewHReq host bs) γk _ rfl rfl $$ Hr
    iintro %τ0 %hτ
    have hcw : EtcdPb.leaseKeepAliveRespEnc c = EtcdPb.leaseKeepAliveRespEnc c ∧
        EtcdPb.leaseKeepAliveRespUfValid c := ⟨rfl, hv⟩
    ispecialize H $$ %c %oτ0 %hcw Hs %τ0 %hτ
    iexact H

end defs

end leasehttp

end EtcdGrove
end Perennial

end
