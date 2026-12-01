# gryff's old driver proofs (set aside, not built)

The proofs of the kit's driver (`examples/gryffnet`, then `kit.go`: eleven machines at fixed addresses,
`Orch()`, `Client(c)`, `Server(id)`, `serve(id, addrs)`, `ServerAddrs()`, `ClientAddrs()`, `NC`) that no
longer type-check against the driver of phase 1 of notes/gryff-plain-plan.md (`gryffnet.go`,
`deployment.go`: `Orch(d)`, `Client(d, c)`, `Master(d)`, `Replica(d, i)`, `newSys(reps, nc, c)`, `Sys`
with the replicas' addresses and the number of clients, `Start(nc)`), set aside on 2026-12-01 by the part
move (step A of phase 2), for phase 2 to redo over the deployment and delete this directory.
Nothing reaches this directory (no `lean_lib` glob, no `etc/` script).

- `KitProof.lean` (`Codec`, `Gen`, `gens`, `Orch`, `Client`, `newSys`, `connect`, `Op`, `Start`: the old
  signatures), `KitServer.lean` (`Server`, `serve`), `ServerSpec.lean` (`Server`'s spec), `KitOp.lean`
  (`op` over `Client/Op`), `Client/Conn.lean` and `Client/Op.lean` (`connect`'s and `op`'s proofs over
  the old `Sys`: `serverAddrs[1 + c mod 3]`, ids `c + 6g`);
- `Link.lean` and `TopLevelRobustness.lean` (`gryff_remote_robust`, over the commands' `wp_main`s).

Deleted with the kit (not set aside: phase 2 writes their successors from vr's): the statement
`gryff_remote_robust` (`Spec/.../gryffnet/TopLevelRobustness.lean`), `TopLevelDefs`,
`TopLevelWitness`, `Mains`, the eleven commands' `cmd/<n>/{Base,Init,PkgTable,InitLinked}.lean`, the
four servers' `cmd/server*/Boot.lean` (now one `examples/gryffnet/Boot.lean`, `etc/gen-gryff-boot.py`)
and their translations.
