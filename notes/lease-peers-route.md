# `leasePeersOk`: the route (#89 step 2)

Decided 2026-12-05 (coordinator-E, #89 7437599709). The opaque premise `leasePeersOk`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/LeaseRead.lean`), a premise of the trusted
`EtcdServer.leaseTimeToLive.wp_proof`, **stays** until #85's item that translates `leasehttp.TimeToLiveHTTP`
with its body and proves `leaseTimeToLive`; then the axiom and the opaque go together.

**Why not the planned interim (#89 PLAN §3, #85 7420890644).** The interim axiom was to take
`srvPeerNet s H ∗ ⌜∀ a, H.proto a = raftProto Rh⌝`, with `srvPeerNet s H = ∃ rt, peerRt ↦□ rt ∗ □
http.roundTripperOk H rt`. That fact constrains nothing about the peers, so the axiom would be **false**:
- `rafthttp.NewRoundTripper.spec` gives `roundTripperOk H rt` for every `H` (outermost `∀ H`; `bootstrap` takes
  `anyNet`), so every server has `srvPeerNet s (raftHttpNet Rh)`;
- `roundTripperOk` (`Proof/net/http/Boundary.lean`) promises `(H.proto host).resp` only to a caller that brings
  `httpProtoAt host (H.proto host)`: exactly what is missing for the leader's peer URLs;
- `examples/axiomcx/leasettl`'s program (a peer answering `POST /leases/internal` with an empty `200`) meets
  it, and its follower panics: `issues/etcd-leasehttp-timetolive-nil-response-panic.md` (and the nil-header
  variant).

**What a true fact needs.** Every URL the follower posts to (the leader's `PeerURLs`, which `waitLeader` reads
from `s.cluster`) has `httpProtoAt a P` with `P`'s `leaseTTLBodyOk` clause (`rafthttp/Stream.lean`). Today no
invariant ties the cluster's members' URLs to the deployment (`membership.memberAt` holds them unconstrained;
`MemberAdd` takes the request's URLs).

**The route.** #85's `TimeToLiveHTTP` item (queued after B4-R; coordinator-E staffs it) carries a
cluster-invariant law: every member's peer URLs answer with the peer protocol (`leaseTTLBodyOk` included),
kept by `applyConfChange`, with `MemberAdd` taking it on the request's URLs (the client side proves what the
server side assumes). Rejected: a per-address premise over a URL set plus a prose "the cluster lists only these
URLs" (the shape refuted on 2026-11-02).

Done in step 2 meanwhile: `bootRTOk` (a premise of the interim `bootstrap.wp_proof_dist`) restated with one
`∃ γn` outside the `□ ∀` (#85 7423295951), so `bootstrap`'s proof can pick one `HttpNet`.
