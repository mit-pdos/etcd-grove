---
upstream: none
checked: 2026-12-01
links:
blocks-proof: no
---
# quepaxa: a single replica that must fetch a decided batch spins forever looking for another replica

With one replica (`N` = 1), a replica that finds a decided batch missing from its own batch store asks
its proposer to fetch it from another replica; `getRandomClient` (dedis/quepaxa@bd16e25,
`replica/src/proposer.go:136-142`) draws replica names until it finds one that is not itself, and with
one replica there is none: the fetch goroutine spins forever and the replica executes nothing after
that slot. In leader mode 2 this is reached at the first epoch summary (`"Epoch1"`): the proxy does not
put its own summary into its batch store (`proposePreviousEpochSummary`), so once the epoch-summary
crash is fixed (`issues/quepaxa-epoch-summary-few-replicas-panic.md`), a single replica in leader mode
2 stops answering after `2 * epochSize` slots (seen in the fork's `TestDeployment`: with epochs of one
slot, 1 of 40 operations answered by a 1-replica deployment).

**Why not an issue:** liveness only (no crash, no wrong answer; the clients' later requests go
unanswered), and found by code reading and a slow run, with no failing test of its own; upstream's
default configurations have 5 replicas.

## Proof

no: the proof is of safety and no-panic (`quepaxa_robust`); a replica that stops executing only leaves
operations unanswered, which the driver counts as unknown.

## Notes

A fix would put the summary batch into the proxy's own store when proposing it (as client batches are,
`proxyclienthandler.go:19`), so that no fetch is needed, or make `getRandomClient` fail with one replica.
