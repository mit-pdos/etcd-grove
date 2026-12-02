# kvsimple: a simple self-checking workload for raft (2026-12-02)

Upamanyu (2026-12-02): "a simpler scw example for raft ... a top-level function that's more
self-contained (e.g., no porcupine) ... clients doing random reconfigurations, and then a client that
does a few Puts+Gets and directly asserts the Get value is ok ... easy to serve as an understandable
scw example."

Branch `scw-raft-simple/2026-12-02`. Go: `examples/raft/kvraft/kvsimple/` (`kvsimple.go`, tests in
`kvsimple_test.go`). Statement draft (it elaborates; no proof yet):
`KvRaft/Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/kvsimple/TopLevelRobustness.lean`.

## What the statement says

For every deployment `d` (replica addresses, initial voters, data directory, number of
reconfiguration clients), passed as a Go value to every machine's program: run replica `i + 1` on
a machine of its own that may crash and restart at any step, one checker machine and
`d.reconfigurers` reconfiguration machines that never crash. Then, in every execution of fewer than
`2^61` steps, no thread is stuck and none panics. The checker panics if a read does not return the
latest Put of its key, so the theorem says that every read returns the latest write. That holds
under every crash and restart, every random reconfiguration, and every fault the net extension
allows. The only premises are the two start conditions kvraft's statement has, written plainly:
each replica's data directory is an empty root of its file system, and `GODEBUG`'s `fips140` is
unset or `off`. There is no premise on `d`: every program checks `WellFormed(d)` first and returns
if the check fails.

## The choices

- **One package of three short programs, in kvraft's Go module** (`examples/raft/kvraft/kvsimple`,
  translated in project `kvraft` into the part `KvRaft`, beside `kvcheck`). The replicas run
  `kvraft.RunNode` unchanged and the clients use `kvraft.Request` (with `EncodeOp`, `EncodeRead` and
  `PutConfChange`), so there is no new raft glue. kvraft is the only raft example whose replicas
  are real processes over TCP with a proved replica program. Its replica program
  (`RunNode.wp_proof`, crash-safe) and client request (`Request.spec`) are exactly the two pieces a
  simple workload needs. A sibling module with its own `go.mod` would need a project, a part and
  its own copies of kvraft's modules. A subpackage needs one line in `etc/goose.py`.
- **No porcupine, no history, no model.** The checker (`Check`) runs a fixed sequence of four
  Puts with distinct values (`x=1`, `y=2`, `x=3`, `y=4`). After each Put it reads both keys twice:
  once by a Get through the log (`ReqPropose` with `OpGet`) and once by a Read through raft's
  ReadIndex (`ReqRead`). It panics unless each read equals `latest[k]`, the value of its own last
  Put to `k` (`""` before the first Put). Only the checker writes, and it runs one operation at a
  time, so in any linearizable store every read returns the checker's own latest Put. The
  comparison is therefore a complete linearizability check of these operations (the doc comment
  says so). Each operation is retried at random replicas until one answers. A Put keeps the same
  encoding on every retry (operation id from a counter: kvraft deduplicates by encoding), and a
  Read gets a fresh sequence number on each try.
- **Reconfigurations**: each `Reconfigure` machine loops forever. It waits a random pause below
  40 ms, then proposes a random `ConfChangeV2` at a random replica, without waiting for the
  commit. The change has one to three single changes (add a voter, add a learner, or remove a
  node, each naming a random replica of `d`) with a random transition (automatic, joint implicit
  or joint explicit). One time in eight it is the empty `ConfChangeV2` that leaves a joint
  configuration. This is a subset of kvcheck's distribution: it drops `UpdateNode`, the V1
  `ConfChange` and the ids taken from the last reported configuration. It has no status reads and
  no shared state. kvraft's proof already handles every change kvcheck proposes. Leadership
  disruptions (`ReqDisrupt`) are left out, to keep the workload to what was asked.
- **The deployment** is a Go `Deployment{Replicas []string; Voters uint64; Dir string; Reconfigurers
  uint64}` and the Lean structure `kvsimple_dist.Deployment`, with `deploymentLit` as in vr's
  statement. `WellFormed` is `kvraft.ValidAddrs(Replicas, Voters) && len(Dir) < kvraft.MaxDirLen`.
  That is exactly what `RunNode` itself checks beyond raft's options, so it is as permissive as
  the replica program allows. `Reconfigurers` is unconstrained (0 is fine). Raft's options are
  fixed constants in Go (pre-vote, check-quorum and step-down on, 1 MiB size limits, 256
  in-flight messages). This keeps the deployment small. kvraft's own statement covers all valid
  options.
- **`examples/lib/scw`** has landed on `lean`, but it is not used here. The address check is
  `kvraft.ValidAddrs` (kvraft's `AddrOk`, the same `Net.addrOk`), because `RunNode` re-checks with
  it anyway and its proof is already in the part. Using `scw.AddrOk` would put two copies of one
  check on the replica's path, and the `scw` package would have to be translated into the part
  `KvRaft` (it is in `Net/`).
- **Crashes** (Upamanyu's decision, 2026-12-02): the replicas crash and restart, as kvraft's do.
  They are `Robust`'s crashing list, restarted with the same program, with kvraft's
  empty-directory start condition. The checker and the reconfiguration clients never crash. The
  proof reuses kvraft's crash-safe `RunNode` as it is.
- **Bounds**: `kvsimpleStepBound = 2^61` (kvraft's proof's cap, `readyFits_intro`) and
  `kvsimpleThreads = kvsimpleStepBound + 1`, which excludes nothing. Both are named.

## Tests (`go test ./kvsimple` in `examples/raft/kvraft`, about 10 s)

- `TestDeployment` runs real deployments on loopback with (replicas, voters, reconfigurers) of
  (1,1,1), (3,3,1), (3,1,2) and (5,3,3). Every replica and reconfiguration client is a process of
  the test binary running `Replica`/`Reconfigure`. Replicas are SIGKILLed at random and restarted
  50 ms later from their files. The checker runs `Check` in the test process. The test waits for a
  first configuration change, then requires that `Check` returns, so every comparison passed. It
  also requires that a replica holds the last writes afterwards. A run counts only if a new
  configuration and a crash were seen while `Check` ran. Otherwise it is repeated with a fresh
  deployment, up to 20 times. Typical run: 5-25 configurations and 10-30 crashes during the
  check.
- `TestWellFormed`: the deployments it accepts (including 0 and `2^40` reconfigurers, and an empty
  `Dir`), and each clause rejecting (no replica, no voter, too many voters, a duplicate address, a
  malformed address, an ephemeral port).
- `TestBrokenStore`: fake replicas speaking kvraft's client protocol over one unreplicated map.
  Against the correct map, `Check` returns. Against a map that drops every second Put of a key,
  `Check` panics ("a Get did not return the latest Put's value").

## How the proof can reuse kvraft's

- `Replica`: `WellFormed` plus `i < len` gives `runNodeOk (splitAddrs (joinAddrs d.replicas)) …`
  (`splitAddrs_joinAddrs`, since `AddrOk` excludes commas and there is at least one address), with
  the fixed options satisfying `ClusterConfig.Ok`. Then `RunNode.spec`, as in
  `kvraft_robust`'s proof. The crash part (the restart program, the file invariant) is kvraft's
  `TopLevelRobustness` proof, with kvcheck's machine replaced.
- `Reconfigure`: `Request.spec` with a ReqConf payload. Its answer is ignored, so it needs only
  the protocol's request side, as kvcheck's `reconfigure` does.
- `Check`: the piece that differs from kvcheck's proof. kvcheck goes through lintest's history and
  porcupine. Here the invariant is simpler: while the checker owns the "latest" map, the store's
  abstract value of each key it uses is `latest[k]`, because no other client proposes operations
  (the reconfiguration clients send only `ReqConf`, which changes no key). A Get through the log
  is linearized at its entry's apply. A Read through ReadIndex is linearized somewhere in its
  interval, and since the key's value is constant over that interval, the answer equals
  `latest[k]`. kvcheck's `read` takes a prophecy (`trusted_proph.ResolveBytes`) to choose its
  linearization point; this one should not need it. If the client-side spec of a read forces a
  prophecy anyway, a prophecy patch can add one (`etc/proph-patches/`) without changing the
  program. The operation id and read sequence counters cannot wrap under `2^61` steps.
- Missing for the proof: kvsimple's package initializer (`etc/gen-init.py`'s `KVRAFT_INITS` and
  `KVRAFT_PROGRAMS`), a `Link`, the specs and proofs of the six functions, the `Proof/…/kvsimple/
  TopLevelRobustness.lean`, and a `etc/tcb-collections/kvsimple.txt`.
