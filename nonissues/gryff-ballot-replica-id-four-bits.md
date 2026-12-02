---
upstream: none
checked: 2026-12-01
links: []
blocks-proof: no
---

# gryff: with 17 or more replicas, two replicas can use the same ballot for one RMW instance

Gryff's EPaxos RMW handler makes a replica's ballots unique by packing its id into the low 4 bits,
`makeUniqueBallot(b) = (b << 4) | Id` (`src/gryff/epaxosrmwhandler.go:633-635`; `makeBallotLargerThan`
`:637-639`, `replicaIdFromBallot` `:645-647` reads the id back as `ballot & 15`), without masking or
bounding the id. With N >= 17 replicas the id overlaps the round bits: replica 16's ballot for round
0 is `0<<4 | 16 = 16`, replica 0's for round 1 is `1<<4 | 0 = 16`, so two replicas can recover one
instance at the same ballot, which breaks Paxos's assumption that a ballot has one proposer (and
`replicaIdFromBallot(16)` names replica 0). The SDP RMW handler packs the same way:
`nextBallot` (`src/gryff/sdprmwhandler.go:373`) is `(hsb+1) << 4 | Id`, and `startRMW` (`:355`)
masks the id (`Id & 0xF`) into its coordinator request ids, so replicas k and k+16 also share those.

**Why not an issue:** found by code reading, not demonstrated by a test; an unstated precondition
(N <= 16 replicas) that the verified deployment meets: the kit runs exactly `NReplicas` = 3
(`examples/gryffnet/kit.go:49`), and the planned `WellFormed` requires exactly 3 replicas.

## Proof

no: the deployment has 3 replicas (ids 0..2, below 16); the proof is over `Fin 3`.
