# paxos's old driver proofs (set aside, not built)

The proofs of the kit's driver (`examples/paxosnet`, then `kit.go`: ten machines at fixed addresses,
`Orch()`, `Client(c)`, `Server(id)`, `PaxosAddrs()`, `ClientAddrs()`) that no longer type-check against
the driver of phase 1 of notes/paxos-plain-plan.md (`paxosnet.go`, `deployment.go`: `Orch(d)`,
`Client(d, c)`, `Acceptor(d, i)`, `Learner(d, j)`, `PaxosAddrs(d)`, `serveAddrs(d)`, `WellFormed(d)`;
`Server`, `ClientAddrs()` gone, `Gen(c)` now `"v<c+1>"` by `digits`), set aside on 2026-12-01 by the
part move (step A of phase 2), with their paths under the part (`Paxos/...`) in their imports, for
phase 2 to redo over the deployment and move back. Nothing reaches this directory (no `lean_lib` glob,
no `etc/` script).

- `KitSpecs.lean`: the kit's `Kit.lean` as it was (its register part is now
  `Paxos/Proof/github_com/xiang90/paxos/examples/paxosnet/Register.lean`, its `Model`/`Codec`/`Gen`
  specs `Specs.lean` there); what no longer elaborates is the specs of `Orch()`, `Client(c)` and
  `Server(id)` (`Server` is gone; the entry points take the deployment).
- `KitProof.lean`: the proofs of `PaxosAddrs()`, `ClientAddrs()`, `Codec`, `Gen`, `Server`, `Orch`,
  `Client`. `Codec.wp_proof` still holds as written (the codec is unchanged) and comes back with the
  driver's proofs; `Gen`'s values are now `digits`'.
- `Linked.lean`: the links of the three entry points.

Deleted with the kit (not set aside: phase 2 writes their successors from vr's): the statement
`paxos_remote_robust` (`Spec/.../paxosnet/TopLevelRobustness.lean`) and its proof, `TopLevelDefs`,
`Mains`, `TopLevelWitness`, the ten commands' `cmd/<n>/{Base,Init,PkgTable}.lean` and their
translations (frozen copies of `TopLevelDefs`, `Addrs` and the translations of the commands for
kitlibs-check's fixtures: `etc/kitlibs-check-test/lean/KitLibsCheckTest/paxoskit/`). `Addrs.lean`
(the literal addresses) stays in the part: `Deploy.lean` imports it until phase 2's deployment class
(§5, item 3).
