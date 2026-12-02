---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---

# gryff: with 17 or more replicas, two replicas can use the same ballot for one RMW instance

Gryff's EPaxos RMW handler makes a replica's ballots unique by packing its id into the low 4 bits:
`makeUniqueBallot(b) = (b << 4) | Id` (`src/gryff/epaxosrmwhandler.go:633-635`). `makeBallotLargerThan`
(`:637-639`) builds on it, and `replicaIdFromBallot` (`:645-647`) reads the id back as `ballot & 15`.
Nothing masks or bounds the id. With N >= 17 replicas the id overlaps the round bits. Replica 16's
ballot for round 0 is `0<<4 | 16 = 16`, and replica 0's for round 1 is `1<<4 | 0 = 16`. So two
replicas could recover one instance at the same ballot, which breaks Paxos's assumption that a ballot
has one proposer, and `replicaIdFromBallot(16)` names replica 0.

The SDP RMW handler packs ids the same way. `nextBallot` (`src/gryff/sdprmwhandler.go:373`) is
`(hsb+1) << 4 | Id`, and `startRMW` (`:355`) masks the id (`Id & 0xF`) into its coordinator request
ids, so replicas k and k+16 also share those.

**Why not an issue:** no test can show the collision as a bug of its own.

- **EPaxos handler (the default, and the one we verify):** N >= 17 is unreachable. With N >= 6 the
  first RMW panics, because the dependency arrays have `DS = 5` entries
  ([`../issues/gryff-epaxos-rmw-six-replicas-panic.md`](../issues/gryff-epaxos-rmw-six-replicas-panic.md)).
  Replica ids stay at most 4, below 16.
- **SDP handler (`-rmwHandler sdp`):** N = 17 runs, and the collision happens. In a traced run on
  upstream `faea8bf`, replicas 0 and 16 both prepared, proposed and committed different proposals for
  one key at ballot 16, each counting the other's promises as its own. In the test race (two
  concurrent `CAS(k,5,_)`), both CASes succeeded within 11 rounds in 7 of 7 runs, against 1 failure in
  7 runs of 200 rounds with 16 replicas (`TestSDPBallotCollision17`, `TestSDPControl16` in
  [`../issues/gryff-sdp-rmw-concurrent-cas-both-succeed/sdp_test.go`](../issues/gryff-sdp-rmw-concurrent-cas-both-succeed/sdp_test.go)).
  The SDP handler is already not linearizable with 3 replicas, though
  ([`../issues/gryff-sdp-rmw-concurrent-cas-both-succeed.md`](../issues/gryff-sdp-rmw-concurrent-cas-both-succeed.md)).
  So the collision only makes an existing bug much more likely; it adds no outcome a smaller
  deployment cannot reach.

It remains an unstated precondition (N <= 16) of both handlers' ballot scheme. The verified deployment
meets it: `WellFormed` requires exactly 3 replicas (`examples/dsverify/gryff/examples/gryffnet/deployment.go`,
`NReplicas`, on the gryff branch). Even the code's maximum, 5, is far below 16.

## Proof

no: the deployment has 3 replicas (ids 0..2, below 16), and the proof is over `Fin 3`. A
generalization stops at 5 (`notes/gryff-general-plan.md`), still below 16.
