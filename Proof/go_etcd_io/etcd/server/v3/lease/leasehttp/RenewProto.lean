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

/-- The renewal registry's invariant namespace. -/
def renewRegN : Namespace := nroot.@"leasehttp_renew_reg"

/-- **The request `RenewHTTP` sends**, of body `bs`: `POST host/leases`, its one header
`Content-Type: application/protobuf`. -/
abbrev renewHReq (host : GoString) (bs : List w8) : http.HReq :=
  ⟨go!"POST", host, go!"/leases", http.hdrSet [] go!"Content-Type" go!"application/protobuf", bs⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The ticket `γk`'s renewal was sent at `oτ0`** (persistent): the registry `γr`'s entry. -/
def renewSent (γr γk : GName) (oτ0 : Option Nat) : IProp GF :=
  ghostMapElem γr γk DFrac.discard oτ0

instance renewSent_persistent (γr γk : GName) (oτ0 : Option Nat) :
    Persistent (renewSent (GF := GF) γr γk oτ0) := by
  unfold renewSent; infer_instance

/-- **The renewal registry** (an invariant): its authority. -/
def renewRegInv (γr : GName) : IProp GF :=
  inv renewRegN iprop(∃ m : GMap GName (Option Nat), ghostMapAuth γr 1 m)

instance renewRegInv_persistent (γr : GName) : Persistent (renewRegInv (GF := GF) γr) := by
  unfold renewRegInv; infer_instance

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

/-- **Allocate a renewal's ticket**, registered at the send time `oτ0`. -/
theorem renew_ticket_alloc (γr : GName) (oτ0 : Option Nat) (E : CoPset) (HE : ↑renewRegN ⊆ E) :
    ⊢ renewRegInv (GF := GF) γr ={E}=∗ ∃ γk, http.reqTicket γk ∗ renewSent γr γk oτ0 := by
  iintro #Hinv
  unfold renewRegInv
  iinv Hinv with ⟨%m, >Ha⟩ Hclose
  obtain ⟨l, hl⟩ := m.finite
  imod dghostVar_alloc_strong (GF := GF) () (· ∉ l) (pred_infinite_not_mem l) with ⟨%γk, %Hγk, Ht⟩
  have Hm : m.lookup γk = none := by
    cases h : m.lookup γk with
    | none => rfl
    | some _ => exact absurd (hl γk (by simp [h])) Hγk
  imod ghost_map_insert_persist γk oτ0 Hm $$ Ha with ⟨Ha, #Hr⟩
  imod Hclose $$ [Ha] with -
  · inext; iexists _; iexact Ha
  imodintro
  iexists γk
  isplitl [Ht]
  · unfold http.reqTicket; iexact Ht
  · unfold renewSent; iexact Hr

/-- **One send time per ticket**: two registrations of a ticket agree. -/
theorem renewSent_agree (γr γk : GName) (o o' : Option Nat) :
    ⊢ renewSent (GF := GF) γr γk o -∗ renewSent γr γk o' -∗ ⌜o = o'⌝ := by
  unfold renewSent
  iintro H1 H2
  iapply ghostMapElem_agree $$ H1 H2

end defs

end leasehttp

end EtcdGrove
end Perennial

end
