# kvsimple: a simple self-checking workload for raft (2026-12-02)

Upamanyu (2026-12-02): "a simpler scw example for raft ... a top-level function that's more
self-contained (e.g., no porcupine) ... clients doing random reconfigurations, and then a client that
does a few Puts+Gets and directly asserts the Get value is ok ... easy to serve as an understandable
scw example."

Branch `scw-raft-simple/2026-12-02`. Go: `examples/raft/kvraft/kvsimple/` (`kvsimple.go`, tests in
`kvsimple_test.go`). Statement draft (it elaborates; no proof yet):
`KvRaft/Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/kvsimple/TopLevelRobustness.lean`.

Revised five times the same day on Upamanyu's reviews ("just do a write, then a read, then an assertion,
with a concurrent thread doing random reconfiguration. I don't see reconfig in this Check
function"). The first version had a loop of four Puts, each followed by a Get and a Read of two
keys, and separate reconfiguration machines (`Reconfigure`, `Deployment.Reconfigurers`). The
second version moved the reconfiguration into a `go reconfigure(d)` with a random pause. On the
second review ("I want to see the reconfigure calls more visible ... the loop that runs forever,
with NO pauses because the SCW doesn't need to do any timing things, in the Check function"), the
loop is written in `Check` itself, with no pause. On the third ("What is kvraft.ReqConf and
opTimeout in kvraft.Request? I want something concise that abstracts away the irrelevancies in a
helper function"), the requests went into three one-line helpers, `reconfigure`, `put` and `get`.
On the fourth ("I want to show the randomness in the Check function. The purpose of Check is to
illustrate that writing an scw involves doing lots of non-deterministic things, such as doing
totally random reconfig"), the random choices moved into `Check` as plain `math/rand` calls, and
the helpers keep only the plumbing. On the fifth, the goroutine became schematic,
`for { reconfigure(d, randomConfiguration(d)) }`, with the random choices in
`randomConfiguration`, one line each. Upamanyu approved that version (2026-12-02) with two
touch-ups: `reconfigure` takes only the configuration (`reconfigure(randomConfiguration(d))`),
and the statement's header describes the change as the code makes it. On 2026-12-03 Upamanyu asked
for the reconfigurations to run concurrently ("forks threads that do reconfiguration, rather than
doing sequential reconfigurations in that one goroutine. Just add `go` in front of `reconfigure`"):
the loop is now `for { go reconfigure(randomConfiguration(d)) }` (branch `kvsimple-go/2026-12-03`).
This note describes that version.

## What the statement says

For every deployment `d` (replica addresses, initial voters, data directory), passed as a Go
value to every machine's program: run replica `i + 1` on a machine of its own that may crash and
restart at any step, and one checker machine that never crashes. Then, in every execution of
fewer than `2^61` steps, no thread is stuck and none panics. The checker starts a goroutine that
reconfigures the cluster at random forever. It then Puts `x = "1"`, Gets `x`, and panics unless
the Get returns `"1"`. So the theorem says the Get returns the Put's value, under every crash and
restart, every random reconfiguration and every fault the net extension allows. The only premises
are the two start conditions kvraft's statement has, written plainly: each replica's data
directory is an empty root of its file system, and `GODEBUG`'s `fips140` is unset or `off`. There
is no premise on `d`: every program checks `WellFormed(d)` first and returns if the check fails.

## The choices

- **One package of two programs, in kvraft's Go module** (`examples/raft/kvraft/kvsimple`,
  translated in project `kvraft` into the part `KvRaft`, beside `kvcheck`). The replicas run
  `kvraft.RunNode` unchanged and the checker uses `kvraft.Request` (with `EncodeOp` and
  `PutConfChange`), so there is no new raft glue. kvraft is the only raft example whose replicas
  are real processes over TCP with a proved replica program. Its replica program
  (`RunNode.wp_proof`, crash-safe) and client request (`Request.spec`) are exactly the two pieces a
  simple workload needs. A sibling module with its own `go.mod` would need a project, a part and
  its own copies of kvraft's modules. A subpackage needs one line in `etc/goose.py`.
- **`Check` is the whole story**: a goroutine that loops forever on
  `go reconfigure(randomConfiguration(d))`; then `put(d, "x", "1")`; then `if get(d, "x") != "1" { panic }`.
  `randomConfiguration` makes every random choice with `rand.Intn`, one line each: the replica
  to send to, zero to three steps (each a random kind, `addVoter`, `addLearner` or `remove`, of
  a random replica's id) and the transition. It returns them as one `configuration` value, which
  `reconfigure` sends to the replica it names. The loop forks a thread per `reconfigure`, so the
  changes run concurrently with each other (Upamanyu, 2026-12-03; until then it called `reconfigure`
  directly, one change after another). The thread bound needs no change: each step forks at most one
  thread, so `kvsimpleThreads = kvsimpleStepBound + 1` already covers a fork per iteration. The helpers hold
  only the plumbing: `kvraft.Request`, the request kinds (`ReqConf`, `ReqPropose`), the encoding
  (`ConfChangeSingle`/`ConfChangeV2`, `PutConfChange`, `EncodeOp` with ids 1 and 2) and the
  timeout. `put` and `get` retry at random replicas internally (`propose`); showing that loop in
  `Check` too would double its length. There is no porcupine, history, model or loop.
  `propose` retries at random replicas until one answers, with the same encoding each time
  (operation ids 1 and 2; kvraft applies an encoding once). Only the checker writes, and its Get
  starts after its Put is answered, so in any linearizable store the Get returns `"1"`. The doc
  comment says so.
- **No Read through ReadIndex.** The Get goes through the log, which is enough to check that a
  committed write survives reconfigurations and crashes. The read index would add a second read
  path and a second comparison, and the request was one Get.
- **The reconfiguration goroutine**, inline in `Check`, loops forever with no pause. Each
  iteration forks a thread that proposes its random `ConfChangeV2` at its random replica, without
  waiting for the commit; the goroutine does not wait for the thread. Zero steps with the automatic transition is the leaving of a joint configuration; zero
  steps with a joint transition, and every change the current configuration cannot take, are
  rejected by kvraft's replica (`validConf`, before raft's `ApplyConfChange`), which its proof
  covers for any change a client sends. The loop has no timing of its own. The only timeout is `kvraft.Request`'s
  `opTimeout` (300 ms), which it needs to return from a replica that is down or partitioned. Each
  thread's request waits for the replica's `ProposeConfChange` to return; the loop itself waits for
  none of them, so it forks as fast as the process runs, each thread ending once its request is
  answered, refused or timed out. Measured (2026-12-03, loopback, this machine): that flood usually
  starves the checker's own Put (~9k open sockets in the checker, 50-100k connections in TIME-WAIT
  on the host, against 28k ephemeral ports per replica address), so with more than one replica
  `Check` rarely returns. The safety theorem allows this (an operation never answered keeps the
  checker retrying). Upamanyu kept the unbounded forking ("it makes for a strong scw", 2026-12-03),
  and the tests were reworked not to wait for `Check` (below). The change has zero to three steps, each adding a voter or a learner or removing a
  replica (any replica id), at any replica, with any transition (automatic, joint left
  automatically, joint left explicitly), each choice uniform. Compared with kvcheck's distribution it drops
  `UpdateNode`, the V1 `ConfChange` and the ids taken from the last reported configuration. kvraft's proof already
  handles every change kvcheck proposes. The goroutine outlives `Check`'s return: in Go the
  process then ends, and in the model it keeps running, which `Robust` allows. Leadership
  disruptions (`ReqDisrupt`) are left out.
- **The deployment** is a Go `Deployment{Replicas []string; Voters uint64; Dir string}` and the
  Lean structure `kvsimple_dist.Deployment`, with `deploymentLit` as in vr's statement.
  `WellFormed` is `kvraft.ValidAddrs(Replicas, Voters) && len(Dir) < kvraft.MaxDirLen`. That is
  exactly what `RunNode` itself checks beyond raft's options, so it is as permissive as the
  replica program allows. Raft's options are fixed constants in Go (pre-vote, check-quorum and
  step-down on, 1 MiB size limits, 256 in-flight messages). This keeps the deployment small.
  kvraft's own statement covers all valid options.
- **`examples/lib/scw`** has landed on `lean`, but it is not used here. The address check is
  `kvraft.ValidAddrs` (kvraft's `AddrOk`, the same `Net.addrOk`), because `RunNode` re-checks with
  it anyway and its proof is already in the part. Using `scw.AddrOk` would put two copies of one
  check on the replica's path, and the `scw` package would have to be translated into the part
  `KvRaft` (it is in `Net/`).
- **Crashes** (Upamanyu's decision, 2026-12-02): the replicas crash and restart, as kvraft's do.
  They are `Robust`'s crashing list, restarted with the same program, with kvraft's
  empty-directory start condition. The checker never crashes. The proof reuses kvraft's
  crash-safe `RunNode` as it is.
- **Bounds**: `kvsimpleStepBound = 2^61` (kvraft's proof's cap, `readyFits_intro`) and
  `kvsimpleThreads = kvsimpleStepBound + 1`, which excludes nothing. Both are named.

## Tests (`go test ./kvsimple` in `examples/raft/kvraft`, about 35-40 s)

Since the fork per change (2026-12-03) no test waits for `Check` to return: a deployment runs for a
window (`window`, 10 s), then its checker is killed. Every process the tests start is killed with the
test binary (`Pdeathsig`, `proc_linux_test.go`), and a killed replica is waited for, so no case leaves
a flooding checker or a replica behind for the next (an orphaned checker of an earlier run had filled
the host's TIME-WAIT table); each case also takes a fresh /24 of 127/8 and port.

- `TestDeployment` runs real deployments on loopback with (replicas, voters) of (1,1), (3,3),
  (3,1) and (5,3). Every machine is a process of the test binary running `Replica` or `Check`.
  - Once there is a leader, the checker starts. The leader is killed as soon as the checker
    starts, so its operations wait for a new leader while the reconfigurations go on. Random
    replicas are then SIGKILLed and restarted 50 ms later from their files.
  - A run passes if no machine's program exits by itself (a panic or a refused deployment: what the
    theorem excludes) before the window ends. If the checker returned (its comparison passed), a
    replica must then hold `x = 1`. Whether the Put and Get completed is logged, as information.
  - A run counts only if, while the checker ran, a replica reported a committed configuration other
    than the bootstrap one (only the checker's threads change it) and, with more than one replica, a
    replica crashed and restarted. Otherwise the run is repeated with a fresh deployment, up to 5
    times. Measured (`-count=2`): every subtest counted at its first run, (1,1) in 0.1-10 s, the
    others in 10.2 s; the Put and Get completed in one (1,1) run of two, and in none of the others.
- `TestWellFormed`: the deployments it accepts (including an empty `Dir`), and each clause
  rejecting (no replica, no voter, too many voters, a duplicate address, a malformed address, an
  ephemeral port).
- `TestBrokenStore`: fake replicas speaking kvraft's client protocol over one unreplicated map
  (configuration changes answered and ignored), with the checker's process run against them.
  Against the correct map, the checker returns within the window (the fake answers at once, so the
  Put and Get get through the flood; measured 0.01 s). Against a map that loses every Put, it panics
  ("a Get did not return the value of the Put before it").

## The proof plan (spec-first; 2026-12-02)

**Progress** (branch `kvsimple-proof/2026-12-02`, stacked on the statement's):
- Step 0: the package's initialization (`kvsimple/Base.lean`; `Init`/`PkgTable` from `etc/gen-init.py`).
- Milestone 1: the hub specs compile (`KvRaft/Spec/.../kvraft/kvsimple/`, one per function, over
  `kvsimple/Defs.lean`), each with a `wp_proof` skeleton (`sorry`).
- Proved: every function, and `kvsimple_robust` (2026-12-02), closed: `#print axioms` gives Lean's
  three; collection `etc/tcb-collections/kvsimple.txt` (empty baseline). About 1,750 hand-written lines
  (the estimate's upper end), in a day.
  - `propose`: `kvraft.Request` at `d.Replicas[rand.Intn(n)]`, the request plumbing inlined from
    kvcheck's `checker.request` (`kvP_req`, `kv_dial`, `client_reply_L`), the answer collected
    (`kd_collect`, two later credits taken before the loop, one per answer).
  - `put`/`get`: `EncodeOp` with ids 1 and 2, minted by `kd_mint` at the op counter; the atomic update
    from the checker's own `rkvVal` (`opAu_own` in `Defs.lean`: `aupd_intro` with the owned value as
    the private state), answering `⌜r = f x k⌝ ∗ rkvVal γ (f x)`.
  - `Check`: the goroutine needs only `isClient` (persistent) and the `Deployment`'s cell, persisted.
  - `Replica.spec` is stated at `RunNode`'s `F` and `S` (as `RunNode.spec`), so its Link instantiates
    it at the store's; `addrOk_noComma` (a valid address has no comma) gives `splitAddrs_joinAddrs`.
  - The Link: `etc/gen-link.py --kvsimple` (`etc/link_kvraft.py`), kvsimple's proofs and the kvraft
    proofs they reach, relinked under `kvsimpleLink`: kvraft's own `Link` takes kvcheck's instances
    (every section variable is included), which kvsimple's statement does not have. `--kvraft` leaves
    the subdirectory out.
  - The top level (`kvsimple/TopLevelRobustness.lean`) reuses kvraft's `kvPc`, `kvGlobals`, `kvClient`,
    `kvPc_first` (now at kvraft's instances, `omit package_sem`), `kvraft_store_alloc`,
    `kvraft_addrs_alloc`; `kvsimpleRep_gen` is `kvRep_gen`'s argument with kvsimple's program (a copy,
    about 70 lines, rather than generalising `kvRep_gen`).

`kvsimple_robust` (`KvRaft/Proof/…/kvraft/kvsimple/TopLevelRobustness.lean`), in the part `KvRaft`,
from kvraft's closed theorem's machinery. Same `GF` (`kvraftGF`), the same store (raft's cluster,
`rkvInv`, the durable state) and the same bridge (`Net.robust_of_netFsBoot_addrs`).

**Reused as is** (kvraft_robust's proof, `TopLevelRobustness.lean`, `TopStart`, `ReplicaLinked`,
`TopBoot`):
- the start: `netProto_alloc`, `kvraft_store_alloc`, `kvraft_addrs_alloc` (raft's cluster at the
  bootstrap voters, the store's invariant, every replica's durable state, the client's pieces
  `kvClient`: `rkvVal γ kvEmpty`, the op counter `ghostVar γ.r.opn ½ 0`, the read counters, the
  replicas' protocols);
- a replica's generation: `kvGen_boot`, `kvGen_crash`, `kvPc_first` and `kvPc_crashBoot`'s argument
  (the Go context substituted, `kdStor_alloc`);
- `RunNode.spec` (linked `wp_RunNode`), `JoinAddrs.spec`, `ValidAddrs.spec`, `Request.spec`,
  `EncodeOp.spec`, `PutConfChange.spec`; the store's minting of an operation (`kd_mint`, with
  the caller's atomic update in the datum's slot) and its answer law (`ansOk` for `ReqPropose`).

**New**:
1. **The replica wrapper** `kvsimpleReplica_wp` (kvraft's `kvReplica_wp`, about 40 lines, with
   kvsimple's initialization and `Replica`'s body: `WellFormed`, `JoinAddrs`, then `RunNode`, whose
   `runNodeOk` follows from `WellFormed` and the fixed options by `splitAddrs_joinAddrs`), and
   `kvsimpleRep_gen` (`kvRep_gen` over that WP; its crash half is unchanged). Better: generalise
   `kvRep_gen` over the program's WP once, so both use it.
2. **The reconfiguration goroutine**: `addVoter`/`addLearner`/`remove` (a `ConfChangeSingle`
   allocated), `randomConfiguration` (`rand.Intn`, the steps' slice; returns a `configuration`
   whose steps own their pointers), `reconfigure` (the `ConfChangeV2` literal, `PutConfChange`,
   `Request` with `ReqConf`, whose request fact `F.confOk pl` holds of every payload, as for
   kvcheck's `reconfigure`). Its thread owns nothing the checker's main thread uses.
3. **The two-operation check**: `propose(d, op)` (the loop of `Request(ReqPropose)` at
   `rand.Intn`-chosen replicas until one answers; its spec takes the minted operation datum: an
   answer satisfies `ansOk`), `put`/`get` (`EncodeOp` with ids 1 and 2, minted at the op counter
   `0 → 1 → 2`), and `Check`.
4. **The invariant that makes the Get return `"1"`**: none beyond the store's. The checker owns
   the store's abstract value (`rkvVal γ x`, from `kvClient`), and no other thread proposes
   operations (the goroutine sends only `ReqConf`, which changes no key). So the Put's atomic
   update is `rkvVal kvEmpty ↦ rkvVal [x ↦ 1]`, committed when its entry first commits. The Get's
   is `rkvVal [x ↦ 1] ↦ rkvVal [x ↦ 1]`, answering `"1"`. The atomic updates are trivial: the
   checker holds `rkvVal` itself and puts it in each operation's slot, getting it back with the
   answer.
5. **The top level**: the deployment's case split on `WellFormed` (invalid: every program returns
   at once, the bridge at no address, as kvraft's `kvPcSkip`/`kvClient_skip`), the crashing list
   indexed by `σ`, the stable list one machine (`kvClient`'s share), `Link` (`etc/gen-link.py`,
   a kvsimple entry), the package initializer (`etc/gen-init.py`: `KVRAFT_INITS`,
   `KVRAFT_PROGRAMS`), a collection `etc/tcb-collections/kvsimple.txt` (no axiom expected).

**Size estimate**: about 1,200-1,800 lines and 3-4 days.
- The new function specs and proofs: about 600-900 lines. `randomConfiguration` and `propose`
  are the largest; kvcheck's `randomChange` (340) and `do` (112) are the models.
- The replica wrapper: about 100 lines.
- The top level: about 350 lines. kvraft's is 626 with its example; this one has none.
- Generated files: the init and the link.

**Risks**:
- `propose`'s spec must hand the minted datum's slot back with the answer, as kvcheck's `do`
  does under its lock. Here the ids are constants, so the minting happens in `put`/`get` with
  the counter half the checker owns, and `kd_mint`'s precondition must be met at a constant id.
- The thread bound: none (`bound + 1`), as kvraft's.

## How the proof can reuse kvraft's

- `Replica`: `WellFormed` plus `i < len` gives `runNodeOk (splitAddrs (joinAddrs d.replicas)) …`
  (`splitAddrs_joinAddrs`, since `AddrOk` excludes commas and there is at least one address), with
  the fixed options satisfying `ClusterConfig.Ok`. Then `RunNode.spec`, as in
  `kvraft_robust`'s proof. The crash part (the restart program, the file invariant) is kvraft's
  `TopLevelRobustness` proof, with kvcheck's machine replaced.
- The random choices: `math/rand`'s `Intn`, translated with its proof in the main tree (vr's
  workload uses it, with no axiom in its trust base).
- The reconfiguration goroutine: `Request.spec` with a ReqConf payload. Its answer is ignored, so it needs only
  the protocol's request side, as kvcheck's `reconfigure` does. No resource is shared with the
  checker's main thread.
- `Check`: simpler than kvcheck's proof (lintest's history and porcupine). The invariant is that
  the store's abstract value of `x` is `""` until the Put's entry is applied and `"1"` after,
  because no other client proposes operations (the reconfiguration goroutine sends only `ReqConf`,
  which changes no key). The Get's entry is applied after the Put's, so its answer is `"1"`. No
  prophecy is needed: a Get through the log is linearized at its entry's apply.
- Missing for the proof: kvsimple's package initializer (`etc/gen-init.py`'s `KVRAFT_INITS` and
  `KVRAFT_PROGRAMS`), a `Link`, the specs and proofs of the package's functions, the
  `Proof/…/kvsimple/TopLevelRobustness.lean`, and a `etc/tcb-collections/kvsimple.txt`.
