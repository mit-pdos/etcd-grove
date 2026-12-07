# The lease-timing scw's proof (etcd-grove#90, S5 stage C): plan

The Lean proof that `examples/etcd/dist/leasetiming` never panics in etcd_safe's deployments, up to the
client-level lease guarantee (stage B's), over the atomic clock (stage A's). Branch
`lease-scw-proof/2026-12-06`. The workload's package doc is its spec; `notes/lease-timing.md` its ledger;
`notes/lease-timing-s5.md` §10 the server side.

## What exists and is reused

| piece | where | used for |
|---|---|---|
| porcupine, verified (`checkOperations`, `checkParallel`, `Theory.Linearizable`) | `Proof/github_com/anishathalye/porcupine/` | the orchestrator's verdict; its spec covers `Partition = nil` only |
| lintest's per-client driver (`perclient.History`: a linearizable history from a logically atomic `apply`) | `Proof/.../lib/lintest/perclient/` | the orchestrator's history (`RunSized`) |
| `remote.Do` / `ServeClient` over a service (`Do.spec_svc`, `RSvc`, `svcOp`) | `Net/Proof/.../lib/remote/` | the orchestrator's calls and the machines' serving |
| `remote`'s pending-writes bridge (`Pend.lean`: `pendCtx`, `pend_choice`) | same | the pattern for unknown outcomes (its `RBase` needs a deterministic store; ours is not: below) |
| txnwork's model proofs (`Model`, `step`, `lookup`, `removeAt`, ...) | `Proof/.../lib/txnwork/` | the pattern for `Model`, `step`, `lookup`, `setReg`, `without`, `regEqual` |
| kvremote's codec proofs (`EncInput`, `DecOutput`, `inputBytes_inj`) | `Proof/.../dist/kvremote/` | `Codec()` |
| the client's KV specs at `etcdKV γ σ` (`kvAu`, `kvAu1`, `txn.Commit.spec`, `txnLeased`) | `Proof/go_etcd_io/etcd/...` | the vocabulary of the client-level lease spec |
| the atomic clock read (`time.Now.atomicSpec`, `readAU`, `realTimeLb`, `machineReadingAt`) | stage A, S2 (`Spec/time/NowAtomic.lean`, `GooseLang/Ext/Clock/RealTime.lean`) | the cache's deadline: the drift between its `t0` read and the later `Now` comes from the later read's `readAU` (S3), never from `Clock.interim_readingDrift_law` (likely inconsistent, to be retired: S3, #90 7468003714); until S3, that step is `sorry` |
| the deployment's typed mirror and class proofs | `Proof/.../dist/DeploymentDefs.lean`, `deployment/`, `DeploymentClass.lean`, `Start.lean`, `client/Shares.lean`, `client/MainReady.lean` | the wiring |

## What is new

1. **The deployment wiring** (clock-free). `typed.Workload.leaseTiming (caches writers ops : Nat) (maxTTL : Int)`
   (kind 11, `nodeCount = caches + writers`, `grantsLeases`, bounds `caches, writers < 2^30`,
   `(caches + writers)·ops < 2^60`), Go's mirrors in `deployment/Defs.lean` and the proofs of the changed Go
   functions (`kindNames`, `Kind.String`, `NodeCount`, `grantsLeases`, `boundsOk`, `WellFormed`), and the
   typed/Go correspondence (`WellFormedLemmas`). `Compatible` already keeps leaseTiming beside `leaseRead`
   only (it grants leases and writes keys). Downstream: a fifth auth-off class **T** (`leaseTiming`, maybe
   `leaseRead`; lease mode `.revocable`) in `DeploymentClass`, its start arm in `Start.lean`, its shares in
   `client/Shares.lean` and its arm of `MainReady` (`RunLeaseTiming.spec`).
2. **The register model** (`Proof/.../dist/leasetiming/ModelDefs.lean`, defs): Go's `Model()` as a pure
   `SeqModel` `ltM` over `LtSt = GoString → Reg` (`Reg`: `cur`, `pend`), decoding `Input`/`Output`
   (`ltDec`); keyed (`ltM_keyed`). The per-key restriction lemma, model-generic
   (`Proof/github_com/anishathalye/porcupine/Restrict.lean`, `Keyed`, `linearizable_restrict`): a
   linearizable history's restriction to a key is linearizable (the easy half of Herlihy-Wing locality; the
   half the verdict needs); `ltM_restrict` instantiates it.
3. **porcupine with a `Partition`** (`PartDefs.lean`: `partSpec`, `isModelP`; variant specs and proofs
   `fillDefault+P`, `checkOperations+P`, `CheckOperationsVerbose+P` in `etc/link-lean-first-porcupine.txt`):
   a `Partition` closure returns parts, each `HistOk`, each linearizable if the whole history is;
   `CheckOperationsVerbose.specP`: `Illegal` only if the whole history is not linearizable. Proved, no
   `sorry`. The Go `partition`'s `partSpec` comes from `ltM_restrict`.
4. **The client-level lease spec** (ledger-first, `notes/specs-only/ledger.md`): interim axioms below.
5. **The workload's specs and proofs**: one per Go function of `leasetiming.go`, in the usual layout
   (`Spec/.../dist/leasetiming/<fn>.lean`, `Proof/.../dist/leasetiming/<fn>.lean`), and `Link.lean`.

## The linearizability argument (no prophecy beyond `Do`'s)

The model state `s : GoString → Reg` (porcupine's) is lintest's `libState` (half of a ghost variable); the
real register values are the KV's (`etcdKV γ σ`, whole: in a T deployment no other workload writes keys or
grants leases). One global invariant `ltInv` holds the other half, `etcdKV γ σ`, and:

- **R1** (pending writes): every key's real value is `s k`'s `cur` or one of its `pend`; every write of unknown
  outcome not yet applied has its value in `pend` (a multiset inclusion, per write a token).
- **R2** (ownership): for every cache entry the cache's ghost marks owned, with lease `L`, value `v` and promise
  `X` (`leaseValidUntil γ L X`, from `Grant`/`KeepAliveOnce`): either `own/k ∈ σ` with lease `L`, `L ∈ σ.leases`
  and `σ(k) = v`, or the lease expired at a real time `≥ X` (`realTimeLb`). No unknown-outcome write guarded
  by `L` is outstanding while the entry is owned (the cache drops ownership on an unknown outcome).

Linearization points: a write, a server read, an acquisition: the Txn's commit (`kvAu1`'s firing), where the
remote slot's update commits lintest's; unknown outcomes: `pend_choice`'s (pending); **a cached read: the
`time.Now` read** (`readAU`, at `ownRealTime τ'` exact): `mono < deadline` and the drift pair give `τ' < X`,
which with R2's second disjunct (`realTimeLb τe`, `τe ≥ X`) contradicts `realTimeLb_valid`; so `σ(k) = v`, a
model read of `v` (R1). Writers' guarded writes fail while `own/k ∈ σ` (CreateRevision ≠ 0); an owner's write
applies only under its own lease; expiry and `Revoke` are KV steps through updates R2 accepts (the owner
dropped ownership before its `Revoke`; an expiry carries `realTimeLb X` for every promise). **Assertion 2**:
`KeepAliveOnce`'s TTL ≤ 0 is a read at a state with `L ∉ σ.leases`; the owner's guard failing with
`own/k` absent or of another lease is a read of such a state; R2 then gives the expired disjunct, and the
`time.Now` after it reads `τ' ≥ τe ≥ X`, so `now ≥ deadline` (drift): the panic is unreachable.

## The client-level lease spec (interim axioms, stage B discharges)

Stated over `etcdKV γ σ` (`σ : KVState`, with its lease table), real time `realTimeLb`, and one new
persistent predicate `leaseValidUntil γ L X` ("lease `L`'s keys stay until real time `X`, unless the lease
is revoked by a client"). Text in `notes/specs-only/ledger.md` (2026-12-06, "the client-level lease spec").

## Order of work

1. Deployment wiring, typed and Go mirrors (clock-free); then the class T and its start arm, whose share
   production waits for the client-level vocabulary.
2. The register model, the restriction lemma, porcupine's partition spec.
3. The client-level spec's statement (after stage A lands: it names `realTimeLb`).
4. The node side (cache, writer), the orchestrator, `RunLeaseTiming`, `MainReady`'s arm.

## Status (2026-12-06)

Done: 1 (wiring; class T's shares are `True` for now, `wlShare_leaseTiming`), 2 (model, restriction lemma),
3 (porcupine's partition spec), the ledger entry of 4. `MainReady`'s and `NodeMain`'s kind-11 arms call
`RunLeaseTiming.spec` and `leasetiming.Node.spec`, interim triples (no share) whose proofs are `sorry`
(`Proof/.../dist/client/RunLeaseTiming.lean`, `Proof/.../dist/leasetiming/Node.lean`), so the dist dispatch
(`DispatchLinked`) and `etcd_safe` reach two `sorry`s. The client-level spec's bundle (`LtLease`) was withdrawn (coordinator-E, #90 7467644316): per-function specs extended in
place instead, open point in the ledger. Left: its KV half (guarded `Txn`s, the expiry law), class T's shares,
the workload's function proofs (`partition`'s `partSpec` from `ltM_restrict` first), its `Link`, then the two `sorry`s.

## The node side: service, invariant, op specs (design, 2026-12-07; part 3)

**Scope change (#90, the launching coordinator, 2026-12-07).** With auth off at `.revocable` no client KV update is
satisfiable today (`kvShareInv` holds the client half under `kvShN ⊆ kvN`, which a client update's mask excludes;
ruling (C) of 2026-11-03); a fix is being decided upstream. Everything below that needs a client KV update is marked
**blocked: client KV updates unsatisfiable at auth off/`.revocable` (#90)**: the leased `txn.Commit` law (a), the
`own/k` law (e), `get`/`put`/`WriterOp`, R1 and R2's KV disjunct. None of them is written in Lean.

### What exists now (Lean)

- `Proof/.../dist/leasetiming/ClientLaws.lean` (defs): `grantPromise.law` (b), `keepAliveOnce.law` (c), `revoke.law`
  (d), `realTimeLbO`. Texts: the ledger's (change set 2026-12-07, (2), (3), decision 1).
- Small functions, proved (no `sorry`): `guaranteed` (`ok ↔ 0 < ttl ≤ MaxLeaseTTL`, `d = t0` otherwise; the deadline
  itself is "some time": Perennial's `Time.Add.spec`), `rangeVal`/`ownLost` (over `txnRespMsg`; `RespDefs.lean`:
  `rangeAt`, `rangeValOf`, `ownLostOf`, `opRespsMsg_at`), `(*cache).entryOf` (map lookup, insert on a miss).
- `CacheDefs.lean` (defs): the cache's lease-side resource: `deadlineOk`, `cacheAnchor`, `ownedRes`, `entryRes`,
  `cacheRes` (`tok sys`'s skeleton). Specs without proofs: `cache.renew.spec`, `cache.release.spec`.

### The service `ltSvc : RSvc GF Input Output`

kvremote's `kvR` builds its service from `RBase` (a deterministic store `B` whose `step` gives the output). The cache
is not deterministic: a Get's output depends on the cache's state (cached, acquired, read), so the service is written
over the model directly, and the far side chooses the output:

- `upd i Φ` for a write (`i.Kind = KPut`): lintest's AU over the model,
  `AU <{ ∃∃ s, libState s }> @ ⊤ \ Eop, ∅ <{ ∃ o s', libState s' ∗ ⌜ltStep s i o = some s'⌝, COMM Φ o }>`; or, when
  `Do`'s prophecy says the call will get no answer, R1's pending token (`pendTok k v`: the orchestrator committed the
  unknown output first, adding `v` to `pend`, as in `pend_choice`) and `∀ o, Φ o`. For a read (`KGet`), the same AU
  boxed (`□`, as `slotUpd`'s reads). For every other kind, `∀ o, Φ o`: the model's step is the identity for Renew,
  Release, Idle and for a refused or not-owned Put (`ltStep s i o = some s` for every `o`), so the orchestrator commits
  at the call, as it does for an unknown read.
- `unkAns i v := v = boxOut {Unknown := true}`; `ivAt`/`ovAt` are the boxed values (`boxIn`, `boxOut`); the codec is
  kvremote's (`EncInput`, `DecOutput`).
- What the orchestrator builds from `applySpecId` (`perclient/Defs.lean`): its `apply` is logically atomic. It commits
  `libState s` to `s'` with `ltStep s (i, o) = some s'` and returns an `o'` with the same step. `remote.Do`'s
  `spec_svc` hands `upd i Φ` to the far side; the orchestrator gets `Φ o` with `o` the output it returns, or it commits
  the unknown output itself (`unkAns`), which `ltStep` accepts (an unknown Get is a no-op; an unknown Put does
  `pend := pend ++ [v]`). So `libState` is lintest's half of the model's ghost variable, and `ltInv` holds the other half.

### The invariant `ltInv` and `tok sys`

- `ltInv Γ`: one global invariant, its namespace disjoint from `kvN`, `srvRaftN` and lintest's. It holds the model's
  other half `s : LtSt`, and **(blocked)**:
  - the KV's `etcdKV Γ.kv σ` whole (in a T deployment no other workload writes `lt/` keys or grants leases);
  - R1: `σ(k) ∈ s k .cur :: s k .pend`, with the pending tokens a multiset fragment of `pend`;
  - R2's KV disjunct: for an owned entry `(k, L, v, X)`, either `own/k ∈ σ` with lease `L ∈ σ.leases` and `σ(k) = v`,
    or `realTimeLb X'` for some `X' ≥ X`;
  - the authority of each key's entry; the owner holds the matching fragment, so R2 is stated over the same
    `(k, L, v, X)` as the cache's `tok`.
- The cache machine's `tok sys` is `cacheTok Γ sys := ∃ c, ⌜sys = interface.mkOk (*cache) #c⌝ ∗ cacheRes Γ c ∗ …`.
  `cacheRes` (in Lean, lease side) holds:
  - the fields `cli` and `ents`, read-only, and the map, owned;
  - each entry's `entryRes`. When the entry is owned, `ownedRes Γ L d`: `revokeTok Γ L`, a promise `validUntil Γ L X`,
    an anchor `a` (`cacheAnchor a`), and `deadlineOk a d X`, i.e. `a.τ + (d.ext + a.s − a.mono)/(1 − ρ) ≤ X`;
  - the client, `leaseClientAtL cli lp eps V Γ (fun _ => True)`.

  **(blocked)**: the owner's fragment of `ltInv`'s entries and the KV client facts (`isKvW`, `isKvL`).
- The writer machine's `tok sys`: its client's KV facts (**blocked**).

### The op specs, as `svcOp` instances

`CacheOp.spec : … ⊢ svcOp ltSvc a (cacheTok Γ) CacheOp` and `WriterOp.spec : … ⊢ svcOp ltSvc a (writerTok Γ)
WriterOp`, from the methods' specs. Each takes `tok` and `upd i Φ`, and returns `tok` with `Φ o` or the unknown answer:

- `cache.renew.spec`, `cache.release.spec` (in Lean, lease side): `cacheRes Γ c` in and out, any output (the model
  ignores both, so `upd i Φ = ∀ o, Φ o` is discharged at once). Release's pre also takes
  `□ ∀ L, kvAu1 Γ.kv (kvOpStep (.leaseRevoke L)) (Q L)` for `revoke.law` (**blocked**: it is to come from `ltInv`'s KV
  half).
- `cache.get`, `cache.put`, `WriterOp`: **blocked**. Their shape:
  `{{ cacheRes Γ c ∗ kv facts ∗ upd i Φ }} c.get(i) {{ o, cacheRes Γ c ∗ (Φ o ∨ ⌜o = unknown⌝) }}`.

### Linearization points

- A cached read (`get`'s first branch) linearizes at its `time.Now()` read, inside the read's `readAU` (mask `⊤`), at
  `ownRealTime τ'`. If `mono' − s < d.ext`, the cache commits the slot's AU with `EvCached, val`: R2 gives
  `σ(k) = val`, so `s k .cur = val` or `val ∈ pend`, which is a model read (**blocked**). Otherwise it commits nothing
  and acquires.
- An acquisition, an owner's write, and a writer's write or read linearize at the Txn's or Get's commit (`kvAu1`
  firing) (**blocked**).
- Renew, Release, Idle, and a refused or not-owned Put linearize at the call (the model's step is the identity).

### Assertion 2, refuted

- **Renew** (lease side only). `t0 := Now()` is read at `τ0` (`realTimeLb τ0`); then `keepAliveOnce.law` at `τ0`.
  - TTL `≤ 0`: the entry is owned, so `ownedRes` holds `revokeTok Γ L`. The wand gives
    `□ ∀ X, validUntil Γ L X -∗ realTimeLb X`, so `realTimeLb X` for the entry's promise. The next `Now()` reads
    `(mono', τ')` with `ownRealTime τ'`, so `X ≤ τ'` (`realTimeLb_valid`). If `mono' − s < d.ext` (`Before` true),
    the pairwise drift between the anchor `a` and this reading (`(1 − ρ)(τ' − a.τ) ≤ mono' − a.mono`) and
    `deadlineOk a d X` give `τ' < X`, a contradiction. So `Before` is false and the panic is unreachable.
  - TTL `> 0`: the new promise `validUntil Γ L (promiseUntil τ0 t)`, the anchor of `t0` and `guaranteed`'s deadline
    give a new `ownedRes` when the deadline moves (`d.After`); otherwise the old one stays.
- **Put** (the owner's guard failed, `ownLost`): the Else's `Get(own/k)` is a read at a state `σ` with `own/k` absent
  or under another lease. So R2's KV disjunct fails and its expired disjunct holds; the rest is as for Renew
  (**blocked**: needs R2).

### Gaps and open points (none is assumed in Lean)

1. **S3's pairwise drift at a read** (`notes/lease-timing-s3-packet.md` (g)). Today's `readAU` gives only the step to
   the previous reading. The cache's anchor (`t0`) and its check are not consecutive readings: other goroutines of the
   machine read the clock between them. Needed: `readAU`'s update also gets `clockPairOk (v0, τ0) (mono', τ')` against
   every earlier reading of the boot it holds (`machineReadingAt n0 (v0, τ0)`). `Clock.interim_readingDrift_law` is not
   used.
2. **`Time.Add`'s monotonic spec** (stage B's item 2). `guaranteed`'s deadline must have `d.hasMono` and
   `d.ext = t0.ext + ttl·10⁹ − ttl·10⁹/10⁶·marginPpm` (no overflow: `ttl ≤ MaxLeaseTTL`), for `deadlineOk`. Then
   `deadlineOk` follows from `margin ≥ 2ρ/(1+ρ)` (`marginPpm = 222223`, ρ = 1/10, `(1 − m)/(1 − ρ) ≤ 1/(1 + ρ)`), up to
   the integer division.
3. **`(*Client).KeepAliveOnce` has no rule in the translation.** The etcd project's goose filter
   (`Code/go_etcd_io/etcd/client/v3.toml`) names neither `Client.KeepAliveOnce` (so there is no
   `ptr_KeepAliveOnce_unfold`) nor `lessor.KeepAliveOnce` (so it has no body). `renew`'s proof needs the first; the
   law's proof (server side) needs the second.
4. **Lease-id uniqueness** (superseded in part, 2026-12-07 phase 2: see "Per-grant rights" below). Minting is now
   per grant, so sound with ids granted again; what remains is the re-grant hazard of the id-named calls.
5. `ctx()`: specified and proved (2026-12-07, phase 2; `ctx.lean`, from `client.wp_WithTimeout_bg`). `levelTok 0` is
   threaded through every client call.
6. The KV half (R1, R2's KV disjunct, `get`/`put`/`WriterOp`, laws (a) and (e)): **blocked** (#90).

No Go bug found in `leasetiming.go` by this reading.

## Phase 2 (2026-12-07): per-grant rights, `ctx`, the codec, `Node`'s structure

### Per-grant rights

`DistView.lp`/`rt : w64 → Nat → GName`; `validUntil Γ L g X`, `revokeTok Γ L g`, where `g` is the ordinal of the grant
among the cluster's grants of the id `L` (the number of earlier ones). Not `leaseLiveFrom`'s index (one member's lessor
history index) nor a KV-model position (`LeaseTable` keeps only live leases). The promise is per grant too: a grant
revoked early leaves a promise that a later grant's not-found keepalive must not claim has passed. Laws:
`grantPromise.law`'s success names its `g` (existential); `keepAliveOnce.law` takes the caller's `g`: not-found gives
`grantEnded Γ L g` (`revokeTok Γ L g -∗ □ ∀ X, validUntil Γ L g X -∗ realTimeLb X`), success gives the renewed grant
`g'` with `⌜g' = g⌝ ∨ grantEnded Γ L g`; `revoke.law` consumes `revokeTok Γ id g`. `ownedRes` holds `∃ g`. Ledger:
decision 1's paragraph.

**The re-grant hazard (open).** The calls after `Grant` name an id: once grant `g` has expired and the id is granted
again to another client (`g'`), the old holder's `Revoke` ends `g'` before its promises (so `revoke.law` is sound only
if the id's live grant is the caller's when the revocation applies) and its `KeepAliveOnce` renews `g'` (`renew` then
believes it still owns its key: its proof is stuck in the `g' ≠ g` case). In etcd this needs a server-chosen id to
collide (`idutil`'s generator: the member id's low 16 bits, a millisecond timestamp, a counter); nothing proved
excludes it. Not a bug of `leasetiming.go` as such (it is etcd's API: leases are named by recyclable ids), but the
workload's safety rests on it. To decide (coordinator): a server-side premise that ids are never granted twice, or a
named assumption.

### The codec and the service skeleton (`Wire.lean`, `Codec.lean`)

`inputBytes`/`outputBytes` (every field, `enc`'s encodings) with injectivity, cut to a slice (`inEnc`, `outEnc`);
`unkOutput = Output{Unknown: true}`; `ltIsWrite` (not a Get); `ltSvc upd : DoSvc GF Input Output`, the fixed-value wire
of `boxIn`/`boxOut`, `unkAns i v := v = boxOut unkOutput`, `isUnk o := o.Unknown`, the slot update `upd` a parameter.
`Codec.spec : ∀ upd, … doCodecOk (ltSvc upd) cd` (`wireOk` and `IsRead`/`Unknown`/`IsUnknown`).

### `Node`'s structure (`NodeDefs.lean`, `NodeSvc.lean`, `CacheOp.lean`, `WriterOp.lean`)

`Node.specSvc upd`: the interim `Node.spec`'s pre plus the thread bound, `c` a rotation index, and the share
`ltNodePre upd addr eps` (a view `Γ` with `ltViewOk`, `membersAt eps Γ`, `svcAddr (ltSvc (upd Γ)) addr`). The interim
`Node.spec` stays for `NodeMain`'s kind-11 arm. Proved from `CacheOp.spec upd`/`WriterOp.spec upd` (callee specs, no
proof: after an update, some `tok` with `svcOp (ltSvc (upd Γ)) a tok CacheOp`, and the fresh system with the level
token is `tok` of it), so the `sorry` is in those two specs' (future) proofs. `upd : LtUpd GF = DistView → Input →
(Output → IProp) → IProp`.

### `RunSized`/`RunPrefix`/`Run`: not done (superseded by "Phase 3" below)

What it needs, beyond `Codec` and `Attempt`: a `Gen` spec (`genSpecId`, none yet), `CounterClock`, `perclient.History`
with `applySpecId` for `apply(c, in) = Do(nodes[c], in, codec, d)`, and the verdict:
`CheckOperationsVerbose.specP` at `isModelP (ltS ks)` (`ModelSpec.lean`) gives `Illegal → ¬ Linearizable`, which
`History`'s `Linearizable` refutes. The `applySpecId` step is where `upd` gets its orchestrator-side content: from
lintest's AU (and `Do.spec_svc`'s choice: the update for a known answer, or the unknown output committed by the
orchestrator), the analogue of kvremote's `pend_choice`, whose pending writes are R1's (blocked). Plan: state it as a
law over `Do` (`Do(a, boxIn i, cd, d)` with lintest's AU for `i` gives `K` of the output returned) and prove `RunSized`
parametric in it, as `Node` is in the op specs.

## Phase 3 (2026-12-07): `Gen`, and the orchestrator from one law

### `Gen` (proved)

`Gen.spec` (`Spec/.../leasetiming/Gen.lean`): `Gen(pfx, nkeys, caches, maxTTL, maxWait)` returns a closure meeting
`perclient.genSpecId` at `genOk pfx nkeys caches maxTTL maxWait` (`RunDefs.lean`, defs): every input it makes for
machine `c ≥ 0` is `boxIn x` with `genIn …  c x`: the kind among the machine's (`kindOk`: a cache's 0..4, a writer's
Get, Put or Idle, the `kind == 2 → KIdle` remap), the key `pfx ++ "k" ++ fmtInt i 10` with `0 ≤ i < max 1 nkeys`,
`1 ≤ TTL ≤ clampTTL maxTTL`, `0 ≤ Wait ≤ max 0 maxWait`. Proof (`Proof/.../Gen.lean`) from `uniform`, `clampTTL`,
`strconv.Itoa` and Perennial's linked `RandomUint64`; the closure's captured variables are made read-only through
`wp_fupd` (the last store is followed by the return, so the points-tos are persisted under the final update).

### The law (`RunLaw.lean`, defs)

`ltDo.law U ks inOk libState Eapp P maxTTL`: for every client `c`, node address `a`, codec `cd`, deadline `d` with
`ltDeadline maxTTL d` (`Attempt`'s) and input `x`: given `remote`'s `isPkgInit`, `mapCtx`, `svcAddr (ltSvc U).toRSvc a`
and `doCodecOk (ltSvc U) cd`, the call `Do(a, x, cd, d)` is logically atomic (Perennial's atomic-fupd triple, as in
`applySpecId`) from `inOk c x ∗ applyTok ∗ P a` against `ltM` over `libState` at mask `Eapp`, returning an output the
model treats as the committed one, with `(ltS ks).ioOk` and `applyTok` back. This is `applySpecId`'s fact for the
closure `apply(c, in) = Do(nodes[c], in, codec, d)` minus the closure's own steps (loading `nodes[c]`, the codec and
the deadline: proved in `RunSized`). The `U` it fixes is the nodes' service update: `Node.specSvc upd` serves
`ltSvc (upd Γ)` at the cluster's view `Γ`, so `RunLeaseTiming`'s composition takes `U = upd Γ`. Proving the law is
the pending-writes invariant (the remote analogue of kvremote's `pend_choice`/`readNoop`): R1's, open.

Not yet aligned: `Node.specSvc`'s `ltNodePre` gives each node `∃ Γ` of its own, where `RunSized` wants one `U` for
all; the start must give the orchestrator one `Γ` and every node the same.

### `RunSized`, `RunPrefix`, `Run` (proved from the law)

`RunSized.spec` takes the law (at `ltKeys pfx nkeys`, `genOk …`), `lintestN` apart from `Eapp`, `receiptBound ≤ 2^63`,
fewer than `2^31` keys and nodes and `nodes * ops < 2^60`; its precondition holds the nodes' `svcAddr`s, `mapCtx`,
`libState` at `ltM`'s initial state and `ops` call resources `P a` per node; it returns the history read-only
(`sl ↦*□ hs`: `CheckOperationsVerbose.specP` keeps a fraction) and `Linearizable`. The proof: `Codec`, `Attempt`,
`Gen`, `CounterClock` (`nroot.@"ltClock"`), `perclient.History` (`thr = false`), whose `applySpecId` is the law after
the closure's loads (`wp_apply` of the law's triple: lintest's update is the continuation's), then `Model`'s
`isModelP (ltS ks)` and `CheckOperationsVerbose.specP`: `Illegal` would mean not linearizable, which `History`
refutes. `RunPrefix.spec`/`Run.spec` are `RunSized`'s at `NKeys = 3`, `ltWait maxTTL` (`clampTTL(maxTTL) * 1e9`, no
overflow) and `Prefix = "lt/"`. No step needed pairwise drift.

### Left

- The law (the pending-writes invariant) and `CacheOp`/`WriterOp`'s proofs (the node's invariant).
- `RunLeaseTiming`: its interim spec has no share; a strengthened spec needs `Tally`'s (none yet: it type-asserts
  `op.Input.(Input)`/`op.Output.(Output)`, which `ioOk` gives) and the start's share (`wlShare_leaseTiming`).

## Phase 4 (2026-12-07): `Tally`, `RunLeaseTiming` over `Run`, class T's one view, `ltDo.law` checked

**Item 1.** `Tally.spec` (`Spec/.../leasetiming/Tally.lean`): from `sl ↦*{dq} ops`, `opsIoOk (ltS ks) ops` and
`len(ops) < 2^60` it returns (the `at` slice keeps entries in `[0, len(h)]`, so `h[j-1]` is in bounds; every input and
output is boxed, so the type assertions hold; the counters wrap, `last` is any map). `Counts.String.spec`: returns.
Both proved, no `sorry`. `RunSized`/`RunPrefix`/`Run`'s posts gain `opsIoOk (ltS keys) hs` and `len(hs) < 2^60`
(from `History`'s length and `ns.length * ops < 2^60`), proved. `RunLeaseTiming.specSvc`
(`Spec/.../dist/client/RunLeaseTimingSvc.lean`): `Run.spec`'s premises (`ltDo.law` at `ltKeys "lt/" 3`, the masks
and bounds) and precondition plus `isPkgInit client`; it returns. Proved (`RunLeaseTiming.wp_proofSvc`, from
`Run`, `Tally`, `Counts.String`'s specs). The interim `RunLeaseTiming.spec` stays for `MainReady`'s kind-11 arm,
with its `sorry` proof.

**Item 2: the shared view.** The other classes (watch's `watch_start`, cache's, auth's `authShare`/`authNodePre`)
give one view by allocating the slot map (`mapCtx_alloc`) and setting the nodes' addresses to the service *at the
start's `Γ`* (`addrs_set_proto`) once, then handing the orchestrator `∃ Γ, … ∗ [∗list] svcAddr (svc Γ) a` and each
node `∃ Γ, membersAt ∗ svcAddr (svc Γ) addr`. The node's `∃ Γ` is not tied to the orchestrator's by an equality:
`svcAddr` is the address's persistent protocol registration, so both name the one protocol `addrs_set_proto`
set (the proofs never need `Γ = Γ'`). Class T does the same (`Proof/.../leasetiming/StartDefs.lean`):
`ltOrchShare upd K eps ns nops` (`∃ Γ, ⌜ltViewOk Γ⌝ ∗ membersAt ∗ mapCtx ∗ [∗list] (svcAddr (ltSvc (upd Γ)) a ∗
budUnits a (nops·readTries)) ∗ K Γ`), `ltNodePreG upd addr eps` (`ltNodePre` at the global ghost state),
`lt_start` (the allocation, as `watch_start`) and `ltNodePreG_of`, proved. `K Γ`, the KV-dependent part (the
library state at `ltM`'s initial state, the pending writes), is a parameter until the KV ruling.

**Not wired in (needs a shared-definition change, held for the coordinator).** `wlShare`'s and `wlNodeShare`'s
kind-11 arms (`client/Shares.lean`) are `True`. Wiring needs: (a) `wlShare`'s kind 11 `ltOrchShare upd K eps ns
w.ops` and `wlNodeShare`'s kind 11 `ltNodePreG upd addr eps`, where `upd` and `K` must come from somewhere: both
definitions are shared by every class and have no parameter for them (a fixed `ltUpd`/`ltK` defined once, or new
parameters of `wlShare`/`wlNodeShare` and of `startShares`); (b) `wlNodeShare_other`'s premises gain `kind ≠ 11`
(its callers: `Start.lean` class T's `hX`, `NodeMain.lean`); (c) `wlShare_leaseTiming`'s right side changes
(`MainReady`); (d) Start.lean's T arm calls `lt_start` (it needs the class's nodes' `addrUnset` and `ns.Nodup`, as
watch's arm). `MainReady`/`NodeMain` then call the `specSvc`s, which needs `ltDo.law` and `CacheOp`/`WriterOp`'s
proofs (the node's invariant).

**Item 3: `ltDo.law` against the KV ruling.** The law names no KV namespace, mode or view: it is over `U`,
`libState`, `Eapp`, `P` (`RunLaw.lean`); the only mask fact is `RunSized`'s `lintestN ⊆ ⊤ ∖ Eapp`, and it hands back
`applyTok`, `ioOk` and the step equality, no KV resource.
- (i) `kvShN` out of `kvN`, clients get `kvShareInv`: the node's update opens `kvMainN` and `kvShN` (and the
  pending-writes invariant) when its commit fires the call's AU. Take `Eapp` ⊇ those names: `lintestN`
  (`nroot.@"lintest"`) is disjoint from `kvN`'s, as kvremote's `lintestN_kvEop` already shows for its `kvEop`.
  `P a` can carry any per-node token the update needs. Provable; no change.
- (ii) client KV updates stay unsatisfiable at auth off/`.revocable`, the workload moves to another mode or path:
  the law is unchanged (nothing in it pins the mode). What pins `.revocable` and auth off is `ltViewOk`
  (`NodeDefs.lean`: `Γ.auth = false ∧ Γ.kv.lm = .revocable ∧ …`), used by `ltNodePre`/`ltOrchShare` and the client
  laws, and the class's `lmOf d`: those change, the law does not. Provable; no change to the law.
Verdict: no rephrasing needed.

## Phase 5 (2026-12-07): fixed `ltUpd`/`ltK`, class T's shares wired, the interim specs gone

**The fixed definitions** (`Proof/.../leasetiming/Ghost.lean`; the coordinator's (a), option 1). `LtNames` (`lib`:
the model's ghost variable). The model state `LtSt` is a function (not countable), so the ghost variable holds
`ltEnc s`, the registers of `ltKeys "lt/" 3` (the only keys `Gen` makes). `ltLib γ s` is lintest's half (the
orchestrator's `libState`), `ltInv γ Γ` (namespace `ltN`) the other half with `ltInvKV γ Γ s`. `ltAU γ x Φ`: the
model's atomic update on `ltLib γ` at `⊤ ∖ ltEapp` (`ltEapp` = raft commit ∪ `kvN` ∪ `ltN`, disjoint from lintest's,
`lintestN_ltEapp`), the far side choosing the output and next state. `ltUpd γ Γ x Φ`: a Put `ltAU ∨ (ltLostWrite γ x ∗
∀ o, Φ o)`; a Get `ltAU ∨ □ ∀ o, Φ o` (`Do.spec_svc` wants a read's update boxed for its other attempts; the design's
`□ ltAU` cannot be built from lintest's one-shot update); other kinds `∀ o, Φ o`. `ltK γ Γ := ltLib γ ltInit ∗ ltKV γ Γ`.
`lt_alloc`: fresh `γ`, `ltK` and `ltInv`.

**The gaps, named.**
- **`ltLostWrite γ x`** (`Ghost.lean`): the lost-write alternative's resource, R1's pending token, is `True`. A
  machine taking that disjunct writes the KV with no model step, which R1 needs the token for: so the gap bites in
  `CacheOp.wp_proof`/`WriterOp.wp_proof` (`sorry`). `ltDo_law_holds` uses the disjunct the other way (it commits the
  unknown output itself and hands `True ∗ ∀ o, Fu o`).
- **`ltInvKV`, `ltKV`**: the KV halves (KV state, R1, R2), `True` until the KV ruling.
- **`ltDo_law_holds : ltDoFixed.law`** (`Proof/.../leasetiming/Linked.lean`, `sorry`): `ltDo.law` at `ltUpd γ Γ`,
  `ltLib γ`, `ltEapp`, `budUnits a readTries`, for all `γ`, `Γ`, `caches`, `maxTTL`; `MainReady` takes
  `ltDoFixed.law` (`StartDefs.lean`) as a hypothesis, `DispatchLinked` passes it.
- **`CacheOp.wp_proof`, `WriterOp.wp_proof`** (`Proof/.../leasetiming/{CacheOp,WriterOp}.lean`, `sorry`): the specs
  are now `∀ γ Γ`, with `ltInv γ Γ` in the pre, at `ltUpd γ Γ`.

**Wiring.** `ltNodePre γ` (NodeDefs) holds `ltInv γ Γ`; `Node.specSvc`, `CacheOp.spec`, `WriterOp.spec` are `∀ γ`.
`StartDefs.lean`: `ltOrchShare eps ns nops` and `ltNodePreG addr eps` with `∃ Γ γ` (agreed through `svcAddr`, as watch's
writers), `lt_start` (allocation, slot map, addresses), `ltNodePreG_of`, `ltNodePre_of` (`NodeMain` adds its pure facts),
`ltDoFixed.law`, `budUnits_calls'`. `Shares.lean`'s kind-11 arms are those; `wlNodeShare_other` takes `kind ≠ 11`;
`Start.lean`'s T arm calls `lt_start` (`class_authOff`'s T disjunct now carries `0 ≤ ops`, `len(ns)·ops < 2⁶⁰`).
`NodeMain`'s kind-11 arm calls `Node.specSvc` (from `ltNodePre_of`); `MainReady`'s calls `RunLeaseTiming.specSvc` at the
fixed service, with `ltDoFixed.law`. `leasetiming/Linked.lean` links both (`wp_NodeSvc`, `wp_RunLeaseTimingSvc`, over
every callee's proof); `DispatchLinked` uses them. The interim `Node.spec`/`RunLeaseTiming.spec` and their `sorry`
proofs are deleted. Ledger: 2026-12-07, "class T's shares". No top-level statement changed.

## Phase 6 (2026-12-07): the lease-id clause of `WellFormed` was already there

The coordinator's Phase 6 asked `WellFormed` to reject a deployment whose members' bootstrap ids share their 15
low bits. That check was already in place for leaseTiming. `deployment.IdsOk` (condition 3) refuses equal
`id & 0x7fff` when a workload `grantsLeases`, which includes `LeaseTiming`. Its ids are `memberIDs`
(`membership.NewMember` over `http://Peer` and the token). The Lean mirror is `leaseIdsApart` under
`kindGrantsLeases` (kind 11) in `deployment/Defs.lean`, and `Deployment.WellFormed` in `DeploymentDefs.lean`.

The only addition is a Go test, `TestWellFormedLeaseIds` (`examples/etcd/dist/dist_test.go`). Its peers were found
offline (token `lt15`, ids `36cd8350ed2321db`, `4dfbf07e8741a1db`). The test checks that these ids equal the ones
etcd's own cluster computes from the initial-cluster string. LeaseTiming is refused ("member ids"); putget is
accepted. There is no driver or Lean change.

## Phase 7 (2026-12-07): no re-grant; `renew` stopped on the wall-clock fallback

**The re-grant case closes.** No id is granted twice in a run. The log's revocable grant ids have no repeat
(`kvGrantIds`' `U.Nodup` with `kvPfxOk`, `InvRequest.lean:841`; `U` from `idutil`'s `IdIssue` record; the 15-bit
prefixes apart by `leaseIdsApart`). So every grant is the id's ordinal 0.

`keepAliveOnce.law` (`ClientLaws.lean`) now takes the caller's `revokeTok Γ L g` and gives it back in every arm. Its
success arm is `validUntil Γ L g (promiseUntil τ0 t)` (was `∃ g', … ∗ (⌜g' = g⌝ ∨ grantEnded Γ L g)`). The right is
needed in the pre because `g' = g` is false for a `g` no grant minted. `revoke.law`'s text is unchanged; its
re-grant caveat is discharged. The ledger records this under decision 1's "No re-grant" (the 2026-12-07 change set),
with the server-side obligation: stage B's authority mints `rt L g` and allocates `lp L g` exactly at the log's
grants.

**`cache.renew` stopped, then resolved by phase 8's decisions.** Phase 7 found three gaps:
- the wall-clock fallback of `Before`;
- `Time.Add`'s `True` spec;
- the pairwise drift.

It called the first a driver bug. **That was wrong** (coordinator, phase 8). S3's approved clock assumption
(`GooseLang/Ext/Clock/EnvAssumption.lean`, `ReadingOk`'s reading clause) requires every `time.Now` reading to have
`0 < mono` and `time.wallMonoWindow sec`. So every reading carries a monotonic reading, and `Before`/`After` compare
monotonic readings. The case is excluded by the approved assumption, and the fact reaches proofs through the clock
read's update once S2's revision and S3's transfer land. There is no driver bug and no `issues/` entry.

`Time.Add` is stage B's `time.Time.Add.monoSpec` (interim axiom `time.Time.Add.interim_mono_wp_proof`).

## Phase 8 (2026-12-07): `cache.renew` proved up to three labelled helpers

`guaranteed`'s spec (`Spec/.../leasetiming/guaranteed.lean`) now gives the deadline's monotonic reading at `ok`:
`d.hasMono → t0.hasMono ∧ ∃ dur, d.ext' = t0.ext' + dur ∧ sint.Z dur = ttl·777777000`. It is proved (no `sorry`)
over `time.Time.Add.monoSpec`, through a pointer-receiver wrapper `wp_ptr_AddMono`.

`cache.renew.wp_proof` (`Proof/.../leasetiming/cache__renew.lean`) is proved, every arm, from `entryOf`, `ctx`,
`guaranteed`, `time.Now.atomicSpec`, `Before`, `After` and `keepAliveOnce.law`. Its spec gained the premise
`errors.AsTarget rpctypes.EtcdError.ty` (for `ctx`). The not-found arm takes `realTimeLb X` from `grantEnded` and the
token, and makes `Before` false with `renew_notBefore`: a read past `X`, with the anchor's pairwise drift, is not
before the deadline. Three helpers are `sorry`:

- `renew_pairDrift`: waits on S2's Perennial change (pairwise drift).
- `renew_nowMono`: monotonic reading, S3's window clause via the read's update (pending S2 revision). It also states
  `0 ≤ startNano`, from the package initializer's positive reading (`runtimeNano() − 1`), which S3's clause gives too.
- `renew_addKeep`: **a gap no spec gives.** `monoSpec` says only "if the result has a monotonic reading, then …".
  `Time.Add` keeps it unless `t0.ext + ttl·777777000` overflows int64 (Go strips it then), and nothing bounds the
  monotonic clock. Closing it needs `Add`'s spec to give the kept reading when the sum does not overflow, plus a
  bound on readings (e.g. below 2^62 ns, in S3's clause).

The proof is not linked: `CacheOp` is still `sorry`. `guaranteed.wp_proof` now takes `monoSpec`, and no linker uses
it yet.
