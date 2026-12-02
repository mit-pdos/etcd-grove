---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---

# gryff: an RMW whose instance a recovery decides as a no-op may never be answered

When a recovery commits a no-op in place of a leader's RMW instance, the leader puts the instance's
client proposals back on `ProposeChan` (`src/gryff/epaxosrmwhandler.go:1429`, `:1568`, `:1739`, `:1807`,
`:1868`, the fork's fix G11). Nothing reads `ProposeChan` on its own, though. Only the next RMW proposal
drains it into its batch (`:1084-1102`), and of a batch the executor runs only the first command and
answers only the first client. A re-proposed request is answered only if it happens to head a later
batch, so a client whose RMW was no-op'd may wait forever. That is liveness only; nothing executes twice
or out of order.

**Why not an issue:** found by code reading (helper h137's review of milestone G0,
`notes/epaxos-optimized-quorum-plan.md` §13.6), with no failing deployment test. It needs a recovery
that decides a no-op while the leader is alive, which `TestDeployment`'s runs did not produce. G0's
EPaxos* recovery decides no-ops more often (l. 56), so G0/G1 should fix the re-proposal path: a loop
that reads `ProposeChan`, or answering every client of an executed batch.

## Proof

no: `gryff_robust` states safety (no stuck thread, no panic); a client waiting on the network for a
reply is not stuck in `Robust`'s sense. To revisit if a liveness statement is wanted (EPaxos*'s E5
question, #76 7342767162).
