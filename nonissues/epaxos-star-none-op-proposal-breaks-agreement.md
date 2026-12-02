---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# epaxos-star: a client proposal of one NONE command can be committed with two different values

`handlePropose` accepts a command of any operation, `NONE` included. A batch of exactly one
`NONE` command is indistinguishable from a recovery no-op (`isNop`: one command, op `NONE`), and
`invalidating` (the Validate check of EPaxos*'s recovery) skips committed no-ops, even though Go's
`state.Conflict` says a `NONE` command on key k conflicts with a `PUT` on k. So with five replicas
(f = 2, e = 2): replica 0 proposes `{NONE, k}` as instance x and fast-commits it with dependencies
D; replica 4 proposes `PUT k` as y without having seen x; a recovery of y validates with replicas
that committed x, finds no invalidating instance (x is skipped) and commits y without x in its
dependencies; a later recovery of x, led by a replica that never saw x's commit, finds y committed,
conflicting and not depending on x, and commits a no-op for x. Instance x is then committed as
`{NONE, k}` with (seq, D) at replica 0 and as `NOOP()` with (0, no dependencies) at the recovering
replica: two replicas commit different values for one instance. (A batch of two `NONE` commands is
not `isNop`, and the scenario fails at the Validate.) Both values execute nothing, so the store's
contents agree, but the instance's attributes, and so the execution order computed from them,
differ between replicas.

**Why not an issue:** found by reasoning on the model of the fork's code
(`examples/dsverify/epaxos-star`), no Go test; no client proposes a `NONE` command: the driver
`examples/epaxosnet` proposes only GET, PUT and SCAN (`epaxosnet.go`, the command built from
`In.Op`), and swiftpaxos's client library builds commands only in `SendWrite` (PUT), `SendRead`
(GET) and `SendScan` (SCAN) (`client/client.go:199-250` of `examples/dsverify/swiftpaxos`); only a
caller of the raw `SendProposal(defs.Propose)` with `Op: state.NONE` would reach it. The `NONE`
operation exists for the protocol's own no-ops (`state.NOOP()`).

## Proof

no: the model's `Step.propose` takes the premise that no proposed command is `NONE`
(`EpaxosStar/Proof/github_com/imdea_software/swiftpaxos_epaxos/Model/Sys.lean`), which M3
discharges from the driver; without it Agreement and the fast path's safety (`fastSafe`) are false
of the model (the trace: n = 5, f = 2, e = 2, ten steps, helper h134's design §0).

## Notes

A fix in the code, if a client of `SendProposal` ever sent `NONE`: `handlePropose` refuses (or
rewrites to a GET) a `NONE` command, or the recovery's no-op gets a representation no client can
propose. Found 2026-12-02 (helper h134 of track
i76), proving EPaxos*'s Agreement.
