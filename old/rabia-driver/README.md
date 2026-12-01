# rabia's old driver proofs (set aside, not built)

The proofs of the kit's driver (`examples/rabianet`, then `kit.go`: twelve machines at fixed
addresses, `Orch()`, `Client(c)`, `Server(id)`, `New`, `newClient`, `NC`) that no longer type-check
against the driver of phase 1 of notes/rabia-plain-plan.md (`rabianet.go`, `deployment.go`:
`Orch(d)`, `Client(d, c)`, `Server(d, i)`, `choose(ns)`, `decode(b, ns)`, `gens(nc)`; `New`,
`newClient`, `NC` gone), set aside on 2026-12-01 by the part move (step A of phase 2), at their paths
under the part (`Rabia/...`), for phase 2 to redo over the deployment and move back. Nothing reaches
this directory (no `lean_lib` glob, no `etc/` script).

What failed, and why (the others import one of these):
- `Kit.lean`: `examples.rabianet.New` (the kit's constructor) and `newClient` are gone (the
  driver's `mkClient(d, conf, c)` and `runServer(d, conf, i)` take their place);
- `CodecProof.lean`: `gens` takes the number of clients (`gens(nc)`, `NC` gone) and `Gen`'s put
  values are `"v<c>-<j>"` (`digits`), no longer two digits.

Their importers, set aside with them: `KitSpecs` (the entry points' specs), `ConfProof`,
`ClientProof`, `ServerProof`, `OrchProof` (the configuration hand-off and the three entry points),
and `Linked` (the links: rabia's linked results now are `roles/server/Link.lean`'s only).

Deleted with the kit (not set aside: phase 2 writes their successors from vr's): the statement
`rabia_remote_robust` (`Spec/.../rabianet/TopLevelRobustness.lean`) and its proof, `TopLevelDefs`,
`Mains`, `TopLevelWitness`, `NonVacuityLinked`, the twelve commands' `cmd/<n>/{Base,Init,PkgTable}.lean`
and their translations. `Addrs.lean` (the literal addresses) stays in the part: `Core/Proto.lean`
imports it until phase 2's deployment class (§5, item 1).

Moved back (phase 2, D1, 2026-12-01): `Kit.lean` and `KitSpecs.lean`, renamed by content
(`Rabia/Proof/rabia/examples/rabianet/ClientSpec.lean`, `Specs.lean`; the entry points' specs to
`Rabia/Spec/rabia/examples/rabianet/{Orch,Client,Server}.lean`), over the deployment (`RbCfg`);
`CodecProof.lean`, `ConfProof.lean`, `OrchProof.lean` redone over it (`gens(nc)`, `choose(ns)`,
`decode(b, ns)`, `Configure(d, conf)`, `Orch(d)`). Left here: `Linked`.

Moved back (phase 2, D2, 2026-12-01): `ServerProof.lean` (redone over the deployment, the old one
deleted) and `ClientProof.lean`'s `newClient`/`Client` part (redone as `mkClient`, `runClient`,
`Client` in `Rabia/Proof/rabia/examples/rabianet/ClientProof.lean`), then its `command`/`op1`/`Op`
over remote's call budget (`MaxClients = 2^27`; notes/rabia-plain-plan.md §8, D2): the old file deleted.
