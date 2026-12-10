/-
**The one etcd body predicate net/http's boundary names** (lease 7(b) Phase A, 2026-12-09; coordinator-E #84
7554378994, option 1 of 7554349777; ledger "2026-12-09 — lease 7(b)", `notes/decisions.md`, "net/http's boundary
names `leaseTTLReqOk`"). Lean-first.

`leaseTTLReqOk w`: `w` is protobuf-go's encoding of a `leasepb.LeaseInternalRequest` whose `LeaseTimeToLiveRequest`
is set, its unknown fields valid at every level (so that `proto.Unmarshal` of `w` gives that message back,
`UnmarshalPb`'s uniqueness clause). `http.namesOnlyReq` admits a names-only `POST /leases/internal` only with such a
body: etcd's one sender of that request, `leasehttp.TimeToLiveHTTP` (a follower's `leaseTimeToLive`, still an axiom),
always sets the field (`server/lease/leasehttp/http.go`), and raft's protocol (`raftProto`) asks it, so that the lease
handler's `lreq.LeaseTimeToLiveRequest.ID` never dereferences `nil`
(`nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`). Phase B (after the one-triple) can drop it from the
boundary: once `leaseTimeToLive` is proved over `leasehttp.ClientDo`, it takes the protocol's `req` itself.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **A `LeaseInternalRequest` body with its time-to-live request set** (see the file header). -/
def leaseTTLReqOk (w : List w8) : Prop :=
  ∃ c : EtcdPb.LeaseIntReqC, w = EtcdPb.leaseIntReqEnc c ∧ EtcdPb.leaseIntReqUfValid c ∧ c.ttlReq.isSome

end EtcdGrove
end Perennial

end
