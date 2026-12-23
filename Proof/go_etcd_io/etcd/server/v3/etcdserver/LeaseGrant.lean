/-
**The server's lease grant** (the lease-grant plan's D3/D4, 2026-11-02, `notes/lease-grant-plan.md`):
the vocabulary of `EtcdServer.LeaseGrant`'s triple. Lean-first (no Rocq counterpart).

The grant flag permits new leases. A later listing can omit a grant after
revocation, so the revocable protocol records the log prefix of the observation.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactMode

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The cluster accepts lease grants in this mode. -/
def srvGrantsLeases (E : apply.AEnv GF) (ρ : ReqNames) : Prop :=
  ρ.rd.kv.lg = true

/-- **A decoded `*pb.LeaseGrantRequest` `r`** of time to live `ttl` and lease `id`: the codec's owned message
(`LeaseGrant` writes a fresh id there when it is `0`, `v3_server.go:436-439`, then hands the request to
`proto.Marshal`, which writes its size cache; until 2026-12-23 its `TTL`, `ID` and unknown fields only). Its encoded size is below
`EtcdPb.reqSizeMax` (2026-12-23, #91), a real restriction which `reqSizeMax`'s docstring describes: `proto.Marshal` allocates that
size. -/
def leaseGrantReqOwn (r : Loc) (ttl id : w64) : IProp GF :=
  iprop(∃ c : EtcdPb.LeaseGrantReqC, EtcdPb.leaseGrantReqOwnC r c ∗ ⌜c.ttl = ttl ∧ c.id = id ∧
    EtcdPb.leaseGrantReqSize c < EtcdPb.reqSizeMax⌝)

/-- **The server's grant response** `resp` (the apply thread's `LeaseGrant`, `backend.go`), as its
receiver (the Lease service's handler, `v3rpc.leaseHdrAns`) needs it: its lease `id` (not `0`),
`TTL` and `Error` read-only; its header's four id fields owned (`txn.respHdrOwn`: the gRPC layer's
`header.fill` writes them) and its revision read-only, not `0`, a revision the store has reached
(`srvRevLb`: a certified log longer than it, from which the clients' `etcdReached` follows,
`v3rpc.etcdReached_of_certOk`); and the lease live in the lessor's history from an index `i`
(`leaseLiveFrom`; the lease-expiry plan's X2, 2026-11-04: mode-free, until then `leaseGrantedAt`,
which `lease.srvInv_grantedAt` gives back in the monotone mode), and (the lease-expiry plan's
S2–S4, Q-S8, 2026-11-05) the lease's request `reqTTL` (`lease.leaseReqIs`). (Review r1 F12,
2026-11-05: until then also the lease's read-only `ttl` field at least `reqTTL`, E3/R5, which no
consumer reads since `leaseReqIs`.)
(The review's M3, 2026-11-02: until then the applied log itself, its certificate and witness, the
supplier's mechanism.) (#81 D11g, 2026-12-05, ledger of that date) Also the header's and the response's hidden cells
in protobuf's invariant (`pbMsg`, unknown fields `nil`: `apply.grantHdr`'s and `apply.grantRespIs`'), which the
handler's reply needs to be frozen for the wire (`client.leaseGrantRespSend`). -/
def leaseGrantedResp (E : apply.AEnv GF) (resp : Loc) (reqTTL : w64) : IProp GF :=
  iprop(∃ (id ttl : w64) (e : GoString) (i : Nat) (h : Loc) (rv : w64),
    structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" resp ↦□ h ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv ∗ ⌜rv ≠ W64 0⌝ ∗
    srvRevLb E (sint.Z rv) ∗
    txn.respHdrOwn (structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" resp) ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗ ⌜id ≠ W64 0⌝ ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" resp ↦□ ttl ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"Error" resp ↦□ e ∗
    pbMsg etcdserverpb.ResponseHeader h [] ∗ pbMsg etcdserverpb.LeaseGrantResponse resp [] ∗
    ∃ l : Loc, lease.leaseLiveFrom (mvcc.api.mvccLeases E.γ) i id l ∗ lease.leaseReqIs (mvcc.api.mvccLeases E.γ) id reqTTL)

end defs


end EtcdGrove
end Perennial
