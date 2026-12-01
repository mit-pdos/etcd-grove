# epaxos's old driver proofs (set aside, not built)

The proofs of the kit's driver (`examples/epaxosnet`, then `kit.go`: seventeen machines at fixed
addresses, `Orch()`, `Client(c)`, `Server(id)`, `serve(id, addrs, port0)`, `Op(addrs, c, x)`) that no
longer type-check against the driver of phase 1 of notes/epaxos-plain-plan.md (`epaxosnet.go`,
`deployment.go`: `Orch(d)`, `Client(d, c)`, `Master(d)`, `Replica(d, i)`, `Op(reps, c, x)`;
`ServerAddrs()`, `ClientAddrs()`, `Server`, `serve` gone), set aside on 2026-12-01 by the part move
(step A of phase 2), at their paths under the part (`Epaxos/...`), for phase 2 to redo over the
deployment and move back. Nothing reaches this directory (no `lean_lib` glob, no `etc/` script).

What failed, and why (the others import one of these):
- `OpProof.lean`: `Op` takes the replicas' addresses (`reps[c mod len(reps)]`, was
  `addrs[1 + c mod NReplicas]` of `ServerAddrs()`);
- `ServeDefs.lean`: `serve` is gone (its two branches are `Master(d)` and `Replica(d, i)`).

Set aside with them: their importers `ServeHelpers` (`host`, `itoa`, `digit`, `nodeConfig`, still
the Go's), `ServeReplica`, `ServerSpecs`, `ServerProof`, `ClientProof`, `Link` (the machines' specs
from their proofs), and `KitSpecs` (the specs of `Client(c)` and `Orch()`, whose signatures changed).
