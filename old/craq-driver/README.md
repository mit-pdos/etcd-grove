# craq's old driver proofs (set aside, not built)

The proofs of the kit's driver (`examples/craqnet`, then `kit.go`: twelve machines at fixed
addresses, `Orch()`, `Client(c)`, `Server(id)`, `ServerAddrs()`, `ClientAddrs()`, `ConfAddrs()`, `NC`)
that no longer type-check against the driver of phase 1 of notes/craq-plain-plan.md (`craqnet.go`,
`deployment.go`: `Orch(d)`, `Client(d, c)`, `Coordinator(d)`, `Node(d, i)`, `choose(n)`, `plan(conf,
nc)`, `decode(b, n)`, `configure(d, conf, rs)`, `awaitConf(addr, n, ch)`, `runNode(d, i, conf)`;
`Server`, the address functions and `NC` gone), set aside on 2026-12-01 by the part move (step A of
phase 2), at their paths under the part (`Craq/...`), for phase 2 to redo over the deployment and
move back. Nothing reaches this directory (no `lean_lib` glob, no `etc/` script).

What failed, and why (the others import it): `KitDefs.lean`'s `wp_ServerAddrs`, `wp_ClientAddrs`,
`wp_ConfAddrs` (the functions are gone; the three theorems are deleted, `KitDefs` stays in the part).
Set aside, as they name the literal addresses (`serverAddrs`, `clientAddrs`, `confAddrs`, `cfgKit`)
or the old entry points: `ConfProof` (`configure`, `awaitConf`, `decode`, `choose`, `plan` over the
old signatures), `KitSpecs` (the entry points' specs, `codecFresh`, `rpcBootRes`, `wp_Register`),
`ClientProof`, `ServerProof`, `BootLinked` (imports `KitSpecs`; the boot itself is unchanged) and
`Link`.

Deleted with the kit (not set aside: phase 2 writes their successors from vr's): the statement
`craq_remote_robust` (`Spec/.../craqnet/TopLevelRobustness.lean`) and its proof, `TopLevelDefs`,
`TopLevelWitness`, `Addrs`, `Mains`, `BootCmdsLinked`, the twelve commands' `cmd/<n>/{Base,Init,
PkgTable,InitLinked}.lean` and their translations.
