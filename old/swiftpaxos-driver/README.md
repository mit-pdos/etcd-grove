# swiftpaxos's old driver proofs (set aside, not built)

The proofs of the kit's driver (`examples/swiftnet`, then `kit.go`: thirteen machines at fixed
addresses, `Orch()`, `Client(c)`, `Server(id)`) that no longer type-check against the driver of
phase 1 of notes/swiftpaxos-plain-plan.md (`swiftnet.go`, `deployment.go`: `Orch(d)`, `Client(d, c)`,
`Master(d)`, `Replica(d, i)`, `decode(b, n)`; `Addrs()`, `at`, `New` gone), set aside on 2026-12-01 by
the part move (step A of phase 2), at their paths under the part (`SwiftPaxos/...`), for phase 2 to
redo over the deployment and move back. Nothing reaches this directory (no `lean_lib` glob, no
`etc/` script).

What failed, and why (the others import one of these):
- `KitDeps.lean`: `examples.swiftnet.New` (the kit's constructor) is gone;
- `ServersSpecs.lean`, `ClientNodeDefs.lean`: `examples.swiftnet.Addrs`, `at` are gone (the
  addresses are the deployment's); `ServersSpecs`'s `setMaxDesc.spec`, which the replica's linked
  results prove, stays in the part (`examples/swiftnet/MaxDescSpec.lean`);
- `Decode.lean`, `OrchParts.lean`: `decode` takes the replica count (`decode(b, n)`);
- `BootLinked.lean` (the machine's first-run boot): `swiftnet`'s initializer runs its imports in
  another order (remote, dlog, config, then `client`, before `swift`): `client`'s first run (and
  net/rpc's, net/http's inside it) now comes before `swift`'s, whose closure then finds `client`
  initialized, so the boot's tables (`bootS1`..`bootSR`) and `boot_swift`/`boot_client` are to be
  restructured (phase 2, with the four entry points). Its switch to the main tree's
  `Proof/runtime/PkgInitFirst.lean` (`EtcdGrove.wp_package_init_first`, the same statement as the
  kit's copy `InitFirst.lean`, deleted) and to the generated `BootTable.lean`'s `BootG` is done.

Moved back (step B3b-0, 2026-12-01, notes/swiftpaxos-plain-plan.md §8 "B3b-0"): `KitDeps` (as
`Deps.lean`), `ServersSpecs`, `ClientNodeDefs`, `Decode`, `Addr` (as `NodeConfig.lean`), `AwaitConf`,
`RegisterCodec`, `ServeDefs`. Moved back (step B3b-cl, 2026-12-01, §8 "B3b-cl"): `ClientNodeShare`,
`ClientConnect`, `ClientLeaders`, `ClientOp`, `ClientMachine`; `ClientNodeAddr` deleted (its Go is gone).
`RegisterCodec`, `ServeDefs`. Moved back (step B3b-os, 2026-12-01, §8 "B3b-os"): `OrchParts`, `OrchSend`,
`OrchNew`, `OrchProof`, `Register`, `ServeProof` (the orchestrator's and the servers' proofs).

Their importers, set aside with them: `Addr`, `AwaitConf`, `ClientConnect`, `ClientLeaders`,
`ClientMachine`, `ClientNodeAddr`, `ClientNodeShare`, `ClientOp`, `Link` (the machines' specs from
their proofs), `OrchNew`, `OrchProof`, `OrchSend`, `Register`, `RegisterCodec`, `ServeDefs`,
`ServeProof`.
