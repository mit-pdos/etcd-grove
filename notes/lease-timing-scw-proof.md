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

## Phase 5 (2026-12-09, P3): the nodes' invariant in the share

`leasetiming/NodeInv.lean` (ledger 2026-12-09, "lease-timing's nodes get the base's other half"): `ltNodeShare γ Γ`, an
invariant at `ltNodeN` holding the clients' KV half `etcdKV Γ.kv σ`, the base's other half `ltBase γ st` (`LtInv.lean`)
and `ltTie σ st` (every register key: the base's value, no lease). The node fires the slot update inside the KV's atomic
update (`kvAu1`'s mask `⊤ ∖ kvEop`) with this invariant open, so the slot update is `ltUpd γ ltEop`,
`ltEop = srvRaftN ∪ kvN ∪ ltNodeN`. Class T's start allocates it (`ltNodeShare_alloc`) and every node's share carries it
(`ltNodePreG upd N`, `N := ltNodeShare γ`); `CacheOp.spec`/`WriterOp.spec` take `N Γ`. Next: `ltUpd`'s key premise (a
node can fire it only for register keys), R2 inside `ltNodeBody` (a ghost map at `LtNodeNames.o`), the KV-model lemmas
that keep the tie (revocation, expiry, the workload's transactions), the lease right `kvLeaseRight` from the share, then
the operations.

Session 3 (2026-12-09): `ltUpd` carries `i.Key' ∈ ltRegKeys`; the tie excludes lease `0` from the table (a revocation of
`0` would delete the register keys); `TieLemmas.lean` gives the KV steps that keep the tie (revocation, grant, a put of a
register key at lease 0, commits and transactions of other keys); `NodeRight.lean` gives the lease right
`kvLeaseRight Γ.kv` from the node's share. R2 is to be keyed by a fresh index, not by the register key (a stale owner and
a new owner of one key coexist), each entry `(L, k, v, X)` with its promise `validUntilK L X` and either the ownership
branch (`L` live, `own/k` with lease `L`, the base's value `v`, and a per-lease token that the owner's own `Revoke`
captures) or the time branch (`realTimeLbK X`, reached at `L`'s expiry through the deposit's evidence).

**R2's per-lease token (session 4, 2026-12-09): needs a client-law change; not written.** The owner's own `Revoke`
(`revoke.law`) gives its update (`□ kvAu1`, boxed, persistent) no evidence, so at the revocation's commit the nodes'
invariant must know that no entry of lease `L` is in the ownership branch. The update can learn it only from an
exclusive token `T L` it finds (through a small invariant the cache fills before calling `Revoke`), and only if every
ownership-branch entry of `L` holds `T L`, i.e. if `T L` is unique per lease id. Where `T L` comes from:

- not from the grant: `kvLeaseRight`'s grant update (`grantPromise.law`'s premise) has the fixed result `True`, so
  nothing minted at the grant's commit reaches the caller;
- not from `revokeTok Γ L g` directly: `revoke.law` consumes it, so an entry cannot hold it while the cache passes it;
- design chosen (sound, no change to `revoke.law`): `T L` (a fragment of a ghost map at `LtNodeNames`, keyed by the
  lease id) is minted at the first acquisition that attaches lease `L` (the `own/k` put's commit, whose one-shot update
  the cache builds while it holds `revokeTok Γ L g`), by an **exchange pool** in the invariant: for each claimed `L`, its
  recorded ordinal `g_L` and exactly one of `T L` and `revokeTok Γ L g_L`. A claim gives `revokeTok` and takes `T L` into
  the new entry (an entry holds `T L` in both of its branches, so at most one entry per id); a release deletes the entry
  (getting `T L`), exchanges it back for `revokeTok Γ L g_L`, deposits nothing else, and calls `Revoke`: at the
  revocation's commit the pool holds `T L`, so no entry of `L` exists. A second claim of a claimed `L` with the same `g`
  meets the pool's `revokeTok` (exclusive: `False`) or takes `T L` back (allowed).
- **The gap**: a claim of `L` with an ordinal `g ≠ g_L` (two grants of the id `L`) cannot proceed. It is the re-grant
  hazard ("Per-grant rights", open). Closing it needs the fact that an id is granted once at `.revocable`
  (`kvGrantIds_nodup`, `GrantFresh.lean`) in a client law. **Proposed change** (to `grantPromise.law`, `ClientLaws.lean`):
  at `Γ.kv.lm = .revocable` the success names the ordinal `0` (`validUntil Γ m.id 0 …`, `revokeTok Γ m.id 0`) instead of
  `∃ g`; the law's discharge at the dist link has it from `kvGrantIds`. With it, every `g` above is `0` and the pool
  needs no ordinal. Stopped here for the coordinator (#90).

**Session 6 (2026-12-09): the ordinal change made; the exchange pool is still unsound; R2 stopped again.** The approved
change is in (`grantPromise.law` at `g = 0`, ledger 2026-12-09, "`grantPromise.law` names ordinal `0`", E #84
7549290249). Writing R2 on it showed that the exchange pool does not close the hazard: it only removed the ordinal.
The pool's claim "at the revocation's commit the pool holds `T L`" fails, because a second claim of `L` after the
release is allowed by the laws:

1. Cache A acquires `L`: `Grant` gives `revokeTok Γ L 0`. At the claim, the pool takes the token and A's entry takes
   `T L` (`own/k` with lease `L`, the ownership branch).
2. A releases `L`: the entry is deleted, `T L` goes back to the pool, and A gets `revokeTok Γ L 0` and passes it to
   `Revoke` (`revoke.law` consumes it) with the update `U := □ kvAu1 Γ.kv (kvOpStep (.leaseRevoke L)) Q`. `U` is
   persistent and is told nothing.
3. Before `U` fires, `L` leaves the table (its expiry: the deposit fires with `expiryEvK`). Then a `Grant` succeeds
   with id `L`, and `grantPromise.law` gives a fresh `revokeTok Γ L 0`. Nothing in the three laws says that a consumed
   token is never minted again. A server model that keeps the tokens `Revoke` consumes and hands them back on a re-grant
   satisfies all three laws.
4. Cache B claims `L`: it swaps its `revokeTok` for `T L`, puts `own/k'` with lease `L`, and its entry is in the
   ownership branch.
5. `U` fires and the revocation deletes `own/k'`. The invariant cannot be re-established, and `U` owns nothing that
   could refute step 4. In that model B's later cached reads of `k'` are stale, so **no invariant can prove `CacheOp`
   from the laws as they stand**. Moving `T L` into a "released" slot for good does not help either: B's claim in step 4
   then has no `T L` and no contradiction.

Real etcd excludes step 3: at `.revocable`, `L` is never granted twice (`kvGrantIds_nodup`). The laws must expose that
fact as a resource that **no law consumes**. Options, for the coordinator:

- **(b), preferred.** At `.revocable`, `grantPromise.law`'s success also mints an exclusive per-id token that no law
  consumes (`grantOnce Γ m.id`, a new ghost name of the view), discharged at the dist link from the same
  `kvGrantIds_nodup` as `g = 0`. The nodes' invariant keeps it forever for every claimed `L`, so a second claim of `L`
  meets it (`False`). The pool then needs no `T L` exchange: the claimed map `L ↦ owned | released` is enough, and at
  `U`'s commit a `released` slot means that no entry has lease `L`. The cache keeps `revokeTok Γ L 0` in its own
  resource (`ownedRes`, as now) and gives it to `Revoke`.
- **(d).** `revoke.law`'s update is told, at its commit, that the id's live grant is the caller's (`kvAu1G … G`). This
  needs server-side tracking of incarnations, which is heavier.

Not written: R2, the cache's operations, `CacheOp`'s proof, the link (all wait on this).

**Session 7 (2026-12-09): (b) made, and R2 written.** Coordinator-E approved (b) (#84 7550084672; ledger 2026-12-09,
"lease-timing's `grantPromise.law` mints `grantedOnce`"). At `.revocable`, `grantPromise.law`'s success also gives
`grantedOnce Γ m.id := ∃ γl, m.id ↪[Γ.kv.lp]□ γl ∗ token γl`. This is an exclusive token at the name of the lease's
promise list, and its exclusivity (`grantedOnce_excl`) is proved. It adds no view field, so no axiom's fingerprint
moves. The ledger entry records why a restart cannot mint it again: the map is the cluster KV invariant's.

R2 is now in `ltNodeBody` (`NodeInv.lean`), as `ltOwn γn Γ σ st`:
- the claimed leases' map `γn.o : w64 → Option (k, v)`, with its authority in the invariant;
- per claimed `L`, its `grantedOnce` (so a second claim of `L` is `False`);
- per owned entry `L ↦ some (k, v)`, either `ownAt σ st L k v` (`L` live, `k/own` created with lease `L`, the base's
  `k` is `v`) or `expiryEvK Γ.kv L`. The entries are keyed by lease, not by key, so a stale owner and a new owner of
  one key coexist.

The steps that already fire on the invariant keep R2:
- grants (`ownAt_grant`);
- the deposited revocation, whose expiry evidence moves `L`'s entries to the time branch (`ltOwn_expire`,
  `ownAt_revoke_other`);
- reads and the other kinds;
- the writer's guarded Put (`ownAt_put1`): `CreateRevision(k/own) = 0` fails while an ownership branch of `k` holds,
  because `ownAt` asks `k/own` to be created. `ltNode_putAu` takes the guard as a premise (`wTxn_guard`).

Still to write, in this order:
1. **The owner's `Revoke` update.** The cache first sets its entry to `none` and keeps `L ↪[γn.o]□ none`; the boxed
   `kvAu1` it gives `revoke.law` then keeps R2 by `ownAt_revoke_other`, with `L`'s own entry `none`.
2. **The acquisition.** The `get` Txn's leased `own/k` put commits only if `k/own` is absent and `L` is live
   (`PathsLeaseOk`). There, `ghost_map_insert` adds `L ↦ some (k, v)`, with `grantedOnce` from the cache
   (`grantedOnce_excl` excludes `L` being in the map already).
3. **The owner's Put.** `LeaseValue(k/own) = L` excludes another lease's ownership branch of `k`. The cache passes its
   element into the update, which sets the entry's `v`.
4. **The cached read.** The clock reads before the deadline (`deadlineOk`), so real time is below the cache's `X`, so
   `expiryEvK` is refuted (it gives `realTimeLbK X`), so `ownAt` holds and `st k = v`.
5. **`renew`.** It changes only the cache's `X`.

**Session 8 (2026-12-09): the cache's updates on R2, at the invariant.** All in the new defs module `OwnOps.lean`, built;
no proof of a Go function yet. Ledger 2026-12-09, "lease-timing's tie records that ownership keys were created; the
cache's resource holds R2's element".
- **`ownCr` in the tie.** The acquisition's guard `CreateRevision(k/own) = 0` also holds for an `own/k` present with
  create revision `0`, and the leased put keeps that revision, so its ownership branch (which asks `k/own` created)
  could not be built. `ltTie` now says every ownership key present was created; every step keeps it (puts of register
  keys touch no ownership key; revocations only delete; the acquisition's put creates `own/k` at `rev + 1 ≠ 0` by
  `kvRoom`).
- **Release and the owner's `Revoke`.** `ltOwn_release` sets the owner's entry to `none` (a fupd on the invariant) and
  keeps `L ↪[γn.o]□ none`. From it, `ltNode_revokeAu` gives `□ kvAu1 Γ.kv (kvOpStep (.leaseRevoke L)) (fun _ => True)`
  (`revoke.law`'s update): the tie by `ltTie_revoke`, the other entries by `ownAt_revoke_other`.
- **Acquisition.** `ltNode_acqAu` is the `get` Txn's one-shot update: `If(CreateRevision(k/own) = 0).Then(Put(k/own, v0,
  WithLease(L)), Get(k)).Else(Get(k))`. Its result is the Get's slot update at `kvVal σ k`, with output `acqOut` (Ev 2
  or 3), and, when the guard held and `L` was live, the element `L ↪[γn.o] some (k, kvVal σ k)`. `ltOwn_claim` inserts
  the entry with the cache's `grantedOnce`; `kvOpStep_acq` and `acq_commit` are the pure part. Its premises, which the
  cache's proof must discharge: `L ≠ 0` (the grant's), and the guard's meaning (`txnOk` → `own/k` absent or uncreated).
- **Owner's Put.** `ltNode_ownPutAu` is the Txn `If(LeaseValue(k/own) = L).Then(Put(k, v)).Else(Get(k/own))`. The owner
  passes its element in and gets it back at `cond ok v vo`. Premise: `txnOk` → `own/k` present with lease `L`.
- **Cached read.** `ltNode_cachedRead`: at real time `τ < X`, given `validUntilK Γ.kv L X` and the clock's authority at
  the KV names' clock (`realTimeAuthK Γ.kv τ`), the expiry branch is refuted, so `st k = v` and the Get's slot update
  fires at `cachedOut v`. **Open:** (i) `Γ.kv.clk` is not known to be the clock extension's `timeName`
  (`InvRequest.lean`, `realTimeLbK`'s docstring: "§10"); a view fact, or the start allocating `γk.clk` as the
  extension's, is needed. (ii) The cache's `time.Now()` must fire the update inside the reading: `Spec/time/NowAtomic.lean`
  (the caller's `Clock.readAU`, with the real time's authority) is that spec.
- **The cache's resource.** `ownedRes γn Γ k L v d` holds `revokeTok Γ L 0`, the element `L ↪[γn.o] some (k, v)`, and
  `validUntil Γ L 0 X` with its anchor. `entryRes` takes the key, and `cacheRes γ Γ c` holds `∃ γn, inv ltNodeN
  (ltNodeBody γ γn Γ)`. `cache.release.spec` no longer takes a caller's update.

Next: specs and proofs of `(*cache).get`/`put` (none exist; `get`'s Txn model as `WriterOp`'s `wTxn`, with
`OpPut(own, "", WithLease(L))` and `OpGet(k)`), `renew`, `release`, then `CacheOp.wp_proof`, NodeMain's kind-11 arm,
`Node.spec`'s `sorry`, and the Link. The cached read waits on (i).

**Session 9 (2026-12-09): the cache's specs; two blockers.** Ledger 2026-12-09, "the cache's specs take the clock tie
and S3".
- **Specs.** `cache.get.spec`, `cache.put.spec` (new): `cacheRes γ Γ c` and the slot update `ltUpd γ ltEop i Φ` (Get
  `Kind 0`, Put `Kind 1`), post `levelTok 0 ∗ cacheRes ∗ (Φ o ∨ ⌜o = unkOutput⌝)`, the shape `svcOp` asks of `CacheOp`.
  Premises: `ltViewOk Γ`, `clockTie Γ.kv`, `ClockStepSat ReadingCond`. `renew`'s spec takes the last two as well; `renew`
  and `release` take `ltViewOk` (`ctx()` needs its `errors.AsTarget`). `cacheRes` holds `ltClient` (the KV client).
- **The clock tie needs the `AllG` field too.** `realTimeLbK γk` is at `⟨inferInstance, γk.clk⟩`; the extension's
  `ownRealTime` at `gooseClockGlobalGS`, whose `allG` is not definitionally `inferInstance` (built: `rfl` fails after
  rewriting the name). `clockTie` is the structure equation; `ownRealTime_K` is then a rewrite (`ClockTie.lean`). The
  ruling's `clusterFacts` fact (`γk.clk = timeName`, #84 7551496298) must therefore also fix `allG`, or `realTimeLbK` be
  restated at the extension's `allG`.
- **`(*Client).Revoke` and `(*Client).Grant` are not translated.** The cache calls them as promoted methods of the
  embedded `Lease` (`c.cli.Revoke`, `c.cli.Grant`); the etcd project's goose filter (`Code/go_etcd_io/etcd/client/v3.toml`,
  line 336) lists `Client.KeepAliveOnce` only, so `Client.TypeAssumptions` has no `ptr_Revoke_unfold`/`ptr_Grant_unfold`.
  `release`'s proof (WIP branch `lease-p3lt-wip/2026-12-09`) is written up to that call. Fix: add `"Client.Grant",
  "Client.Revoke"` there and regenerate (`etc/goose.py --project etcd`), as `4d4f3dca7c` did for `KeepAliveOnce`; then
  `release` closes with `Client.TypeAssumptions.ptr_Revoke_unfold.method_unfold` and `revoke.law`.
- **Still to do for `get`/`put`/`renew`:** `guaranteed.spec` says nothing of the deadline's monotonic reading (needs
  `Time.Add.monoSpec`: a spec change, for `deadlineOk`); `ltNode_ownPutAu` must also return, on a refusal whose Else read
  shows `own/k` lost, the expiry evidence (`realTimeLbK Γ.kv X` for the cache's `validUntil`), for `put`'s panic branch;
  `Time.Before` is Perennial's `Time.wp_Before`.

**Session 10 (2026-12-09): `Grant`/`Revoke` translated; `release` proved; `put`'s pieces.** No spec changed.
- **The translation.** The goose filter gains `"Client.Grant", "Client.Revoke"` (coordinator-E #84 7552010811);
  `etc/goose.py --project etcd` adds exactly the four `MethodUnfold` rules of `Client.TypeAssumptions` (`Grant_unfold`,
  `Revoke_unfold` and their `ptr_` forms: 12 added lines of `client/v3/chunk1.lean`, no other generated text changed);
  `etc/goose.py --check` clean. Their bodies dispatch through the `Lease` field to `*lessor`'s `Grant`/`Revoke`, whose
  laws are `grantPromise.law`/`revoke.law` (`ClientLaws.lean`): no callee spec is missing.
- **`cache.release.wp_proof`** (session 9's WIP, `86ab055b2c`) builds unchanged on the translation.
- **`ltNode_ownPutAu`** (OwnOps): its COMM also gives `⌜txnOk = false⌝ -∗ ⌜∃ kv, kvAt σ (k/own) = some kv ∧ kv.lease =
  L⌝ ∨ expiryEvK Γ.kv L` (R2's entry of `L` at the state it fired at). Its guard premise `hg` (and `ownAt_oput_other`'s)
  widened to `kvAt σ (k/own) = none ∨ ∃ kv, … ∧ kv.lease = L`: `cmpHolds` compares a missing key as `zeroKv` (lease
  `0`), so `LeaseValue(k/own) = L` holds of an absent `k/own` when `L = 0`, and `ownedRes` records no `L ≠ 0`. (The
  absent case is harmless: no other lease's ownership branch is of `k` then.)
- **`CacheDefs.deadlineOk_reach`**: `deadlineOk a d X`, `driftOk (a.mono, a.τ) (mono, τ')` and `mono < d.ext + a.s` give
  `τ' < X`.
- **`put`'s proof, the plan** (not written): the Txn `oTxn k v L := {cmps := [compareM (cmpKeyM .lease (k/own)) .eq (.num
  L)], thenOps := [.put k v 0], elseOps := [.get (opGetModel (k/own) [])]}` (`txnWireOf` maps the get to `rangeWireOf`;
  `LeaseValue.spec`, `Compare.spec` with the `LeaseID`-typed operand, `txn.Then/Else.spec_plain`, the plain write arm of
  `txn.Commit.spec` as `WriterOp`'s); the guard lemma as `wTxn_guard` (the `.lease` target; the empty selection at
  `zeroKv`); the Else get's response from `opRespRel false (.get (rangeWireOf o)) (.range (rangeSel s (rangeWireOf o))
  n) m` with `wire_rangeSel`, `wire_rangeKvsOk`, `wire_fastKeysOnly` (`ServerKVGetDefs`) and `opGetModel`'s fields
  (`op_simps`, as `concurrency.keyOp_fields`): its key-values are `σ.kvs.filter (key = k/own)`, so `ownLostOf` true
  refutes `kvAt σ (k/own)` at `L`, leaving `expiryEvK`; with the entry's `validUntil Γ L 0 X` it gives `realTimeLbK
  Γ.kv X`. Then `time.Now.atomicSpec` at `machineClockLb a.mono` (the anchor) with `readAU_reading` and an update
  that reads `X ≤ τ'` (`realTimeLbK_lb`, `clockTie`) and `a.τ ≤ τ'` (`realTimeLb_valid`); `Time.wp_Before` true gives
  `mono − s < d.ext` (`startNano`'s `↦□` agree: `icombine … gives`), `readingDrift` + `driftOk_of_pair` the drift
  bound, and `deadlineOk_reach` `τ' < X`: the panic branch is refuted. Txn model facts still to prove: `txnModelIn` of
  the wire get (`wire_fields`, `wire_not_cutEarly`), `txnSizeOk` (`txnSizeOk_of_bounds`).

**Session 11 (2026-12-09): `put` proved; `guaranteed.spec`'s monotonic reading; the cached read's update.** One spec
changed (ledger first).
- **`CacheTxn.lean`** (defs; `a999980bf1`): `WriterOp`'s Txn lemmas moved here unchanged; `oTxn k v L` (the
  `.lease` compare on `k/own`, Then `put k v 0`, Else the get of `k/own`) with `oTxn_wire`, `_ok`, `_size`, `_guard`
  (`txnOk` true gives `kvAt σ own = none ∨ … lease = L`), `oTxn_else` (the Else reply is a range at 0, and `ownLostOf`
  true refutes an `own` key at `L`), `keyGet_sel`/`keyGet_kvs` (a key get selects `σ.kvs.filter (key = k)`),
  `baseStep_put_zero`.
- **`cache.put.wp_proof`** (`cache__put.lean`; `00c486ceac`): not owned, the zero output (`ltNode_fireKeep`); owned,
  `ltNode_ownPutAu` around the Txn (ctx, OpGet, OpPut, LeaseValue, Compare with the `LeaseID` operand, Txn/If/Then/Else
  plain, the plain write arm of Commit); error, the unknown output and the entry dropped; applied, `ownedRes` rebuilt at
  the new value; refused, `oTxn_else`, and when `ownLost` is true the expiry evidence against `validUntil` gives
  `realTimeLbK Γ.kv X`, `time.Now.atomicSpec` at the anchor's reading gives `X ≤ τ'` and `a.τ ≤ τ'`, S3's
  `readingDrift` the drift bound, and `deadlineOk_reach` `τ' < X`: `Before` is false, the panic is unreachable. Axioms:
  Lean's three and the pre-existing `promSrvMetrics`.
- **`guaranteed.spec`** (`6e5eacc0e7`; ledger 2026-12-09): at `ok`, a `t0` with a monotonic reading (wall clock in Go's
  window, no wrap) gives `d.hasMono` and `sint.Z d.ext' = sint.Z t0.ext' + sint.Z ttl * 777777000`; the proof takes
  `time.Time.Add.monoSpec` (`Time.wp_ptr_Add_mono`, `guaranteed_dur`: the duration's `int64` arithmetic exact for
  `ttl ≤ MaxLeaseTTL`). Not linked yet, so no `Link` change.
- **`CacheRead.cachedRead_readAU`** (defs; `b11b9a2c6b`): for an owned entry (`L ↪[γn.o] some (k, v)`, `validUntilK Γ.kv
  L X`, `cacheAnchor a`, `deadlineOk a d X`), the `Clock.readAU a.mono` update that keeps the element and, at a reading
  `mono < d.ext + a.s`, fires `ltNode_cachedRead` (S3's drift, `deadlineOk_reach`, `ownRealTime_K`): `get`'s cached
  read is `time.Now.atomicSpec` with this update (plus `readAU_reading`), then `Before` true gives the premise.

**Next:** `get` (`cache__get.lean`): the cached read through `cachedRead_readAU` (`Before`'s true arm gives `mono − s <
d.ext`); otherwise `t0 := time.Now()` (keep `t0.ext = mono0 − s`, `realTimeLb τ0`, and `bootReading`); `Grant` through
`Client.TypeAssumptions.ptr_Grant_unfold` and `grantPromise.law` at `oτ = some τ0` (`kvLeaseRight` from `NodeRight`):
`validUntil Γ m.id 0 (promiseUntil τ0 ttl)`, `revokeTok`, `m.id ≠ 0`; the acquisition Txn at `ltNode_acqAu` (leased
Commit arm: `client.isKvL`, `txnPlainL`; `Succeeded` gives `L ∈ σ.leases.ids` from `¬txnRefusedAt`, `rangeVal` the
`kvVal`); then `guaranteed`'s new post and `deadlineOk a d (promiseUntil τ0 ttl)` from the anchor (`d.ext + s = mono0 +
ttl·777777000`, `0.777777 ≤ 0.9/1.1`). Then `renew`, then `CacheOp.wp_proof`.

**Session 12 (2026-12-09): `get` proved; the leased `Commit`'s success does not name live leases (a law).** One law
added (ledger first); no spec edited, no axiom, no new `sorry`.
- **Finding.** Session 11's plan had `Succeeded` give `L ∈ σ.leases.ids` from `¬txnRefusedAt`; it does not:
  `txnRefusedAt` is `PathsIgnOk` only, and `txn.Commit.spec`'s success post says nothing of `PathsLeaseOk`, though
  `kvOpStep` commits only with it and etcd answers a dead lease with `ErrLeaseNotFound`. So a success could leave the
  acquisition uncommitted, and `get` could not claim R2's element. Ledger 2026-12-09, "the leased `Commit`'s success
  names live leases": proposed change to `txn.Commit.spec`'s success post (`PathsLeaseOk` of the taken branch), the
  coordinator's to schedule; meanwhile `CommitLaw.lean`'s `commitLeased.law` (the leased arm at `wl = none`, `dup =
  false`, a success post with the verdict, the responses, `Q σ` and `PathsLeaseOk`) is `get`'s hypothesis, as
  `ClientLaws.lean`'s laws are.
- **`CacheTxn.lean`** (`4638a9ba28`): `aTxn k L` (`CreateRevision(k/own) = 0`, Then the put of `k/own` at `L` and the
  get of `k`, Else the get of `k`) with `aTxn_wire`, `_ok` (plain, in the model, writing, `txnPlainL`), `_size`,
  `_guard`, `aTxn_then` (the response at `1` is `k`'s value: the put of `k/own` leaves `k`, `findKey_putKv_other`),
  `aTxn_else` (at `0`); `keyGet_resp`; `ltOpsAt_two` (takes the slice literal's list, `[op1, zero].set 1 op2`),
  `ltOptsAt_one`. `CacheDefs.deadlineOk_grant` (`d.ext + s − mono = ttl·777777000` is covered by `promiseUntil τ ttl`).
- **`cache.get.wp_proof`** (`cache__get.lean`, `067f8d2cb2`): owned and `Before` true, the cached read (the clock
  read's update `cachedRead_readAU`; the entry kept); otherwise (not owned, or past the deadline) the acquisition, a
  hygiene-off tactic macro `lt_get_acq` run at both places (a `wp_bind` of the condition does not work: the inner
  WP does not get the local variables' points-tos): `t0` (the anchor, `machineClockLb_min`, `readAU_reading`),
  `Grant` (`grantPromise.law`, `oτ = some τ0`; `kvLeaseRight_of_ltNode`), the Txn at `commitLeased.law` with
  `ltNode_acqAu`; refused, the read output; applied, the element (`m.id ≠ 0` and `PathsLeaseOk`), the deadline from
  `guaranteed`'s monotonic post (S3's window: `sec < wallLimitSec`, `mono < 2^62`) and `deadlineOk_grant`.

**Next:** `renew` (`keepAliveOnce.law`; the panic branch `r.TTL ≤ 0 ∧ Before` refuted from `grantEnded` with the
entry's `revokeTok` against `validUntil … X` and `deadlineOk_reach`, as `put`'s; `d.After(e.deadline)` keeps the
larger deadline, whose `deadlineOk` is the new promise's from `t0`'s anchor, `deadlineOk_grant`), then
`CacheOp.wp_proof` with `clockTie`/S3 in `CacheOp.spec`/`Node.specSvc` (ledger first). Linking waits (the clock tie
after the swap; `commitLeased.law` to discharge from a strengthened `txn.Commit.spec`).

**Session 13 (2026-12-09): `renew` and `CacheOp` proved.** Ledger 2026-12-09, "the cache's `renew`/`release` answer an
empty value; `CacheOp.spec` and `Node.specSvc` take the clock tie and S3"; no axiom, no new `sorry`.
- **`cache.renew.wp_proof`** (`cache__renew.lean`): not owned, the zero output; owned, `t0` (kept as an anchor,
  `readAU_reading`), `KeepAliveOnce` (`ptr_KeepAliveOnce_unfold`, `keepAliveOnce.law` at `τ0` and grant `0`). No reply:
  dropped, unknown. TTL `≤ 0`: dropped; `grantEnded` with the entry's `revokeTok` gives `realTimeLb n`, `X ≤ n`; the
  `time.Now()` read's update gives `n ≤ τ'` and `a.τ ≤ τ'` (`realTimeLb_valid`), `readingDrift` and `deadlineOk_reach`
  make `Before` false. TTL `> 0`: the success arm's `validUntil Γ L g' X'` is the entry's (`validUntil` unfolds to the
  per-id `validUntilK`); `guaranteed` not `ok` drops; else `After` (EtcdGrove's pointer spec, any boolean): true, the
  new deadline with the new promise and the anchor `t0` (`deadlineOk_grant`, as `get`'s); false, the entry kept. The
  `r != nil` test needs `decide (resp = null) = false` simplified by hand before `wp_auto` goes on.
- **Specs.** `renew`/`release` posts gain `o.Val' = ""` (`CacheOp` fires the slot update at their output, which needs
  `baseStep_other`'s size bound). `CacheOp.spec` takes `clockTie Γ.kv` and S3; `Node.specSvc` takes S3 and the share's
  tie `∀ Γ, N Γ ⊢ ⌜clockTie Γ.kv⌝` (its `Γ` is the share's, existential in `ltNodePre`).
- **`CacheOp.wp_proof`** (`leasetiming/CacheOp.lean`): `tok sys := ∃ c, ⌜sys = c⌝ ∗ levelTok 0 ∗ |==> cacheRes γ Γ c`
  (the update lets the fresh cache's field points-tos be persisted, `iStructNamedPrefix` then `ipersist`, which needs
  an update goal); the lease client from `isNewClient`'s `Lease` field (`leaseClientAtL_of_members`). Get/Put through
  their specs; Renew/Release under `wp_fupd`, then `ltNode_fireKeep` at the output (`baseStep_other_empty`); Idle and
  the rest at the zero output. Callees: `cache.get/put/renew/release.spec`, `idle.spec`.

**Next:** linking (not this session's): `Node.spec`'s `sorry` from `Node.wp_proofSvc` with `CacheOp.wp_proof` and
`WriterOp.wp_proof`, NodeMain's kind-11 arm; it must discharge the tie (`ltNodeShare` carrying `clusterFacts`' clock
equation, which must fix `allG` too), S3 (`Clock.EnvAssumption`), and `commitLeased.law` (from a strengthened
`txn.Commit.spec`, the coordinator's).

**Session 14 (2026-12-09): linking started and stopped at the clock tie and S3.** On the swap's WIP branch
`lease-s4lease-swap2-wip/2026-12-09`: `lease-p3lt` merged (`adb5534305`, no conflicts); every `leasetiming` module, `NodeMain`,
`MainReady`, `RunLeaseTimingSvc` and `Start` build unchanged over the swap's specs (VM, 14527 jobs). No spec change, no
axiom, no new `sorry`; `Node.spec`'s `sorry` stays, NodeMain's kind-11 arm still calls it.
- **The clock tie is not provable at `clusterAllocN`, nor anywhere in a WP proof.** `clockTie Γ.kv` is the equation
  `gooseClockGlobalGS = ⟨inferInstance, γk.clk⟩`. `clusterAllocN` could choose `γk.clk := gooseClockGlobalGS.timeName`,
  but the `allG` half needs `(extGlobalGS clockExt).allG = gooseAllG`, and nothing gives it: Perennial's `goose_init`
  (`GooseLang/Adequacy.lean`) allocates the extensions' global ghost state `hFG` existentially from
  `Exts.global_init exts _ hPre.goosePreGExts`, and the clock's `global_init` returns `⟨hPre, γ⟩` at the extension's own
  `PreG` (`AllG GF`), a field of `GooseGpreS` separate from `goosePreGAllG`. `Hwp` learns only `gooseInvGS = Hinv`.
  Two `AllG GF` can differ (`ElemG`'s slot `τ`), so the equation is not provable and cannot be assumed. Options, for
  the coordinator:
  1. **A general Perennial change**: the extensions' ghost state is allocated from the one `AllG` (as Perennial's "one
     `AllG`" decision did for the receipts and threads), e.g. `goose_init` gives `Hwp` that each extension's `PreG`
     instance is `goosePreGAllG` where its `PreG` is `AllG`, or the clock's `ClockGlobalGS` takes `gooseAllG` instead of
     carrying its own. Then the structure equation holds at `clusterAllocN` with `γk.clk := timeName`, as ruled.
  2. **Local, a mirror** (no Perennial change; a spec change, ledger first): `clusterAllocN` allocates `γk.clk` fresh
     at `gooseAllG` with the invariant `∃ n, monoNatAuth γk.clk n ∗ realTimeLb n` (in `clusterFacts`). `realTimeLbK γk
     X` then gives the extension's `realTimeLb n`, `X ≤ n`, by opening it, and the server makes `realTimeLbK` from a
     reading's `realTimeLb` by bumping it. The cache's `clockTie` premise becomes that invariant (from `ltNodeShare` or
     `cacheRes`), `ownRealTime_K` goes, `ltNode_cachedRead` and `realTimeLbK_lb` are restated over `ownRealTime`
     (a mask disjoint from `ltEop`).
  3. Restating `realTimeLbK` at the extension's `allG` (q143's fallback) puts the clock's instances in every section
     that names `kvInv`: the whole server.
- **S3 has no source on this branch.** `ClockStepSat ReadingCond` holds only for a clock semantics restricted by
  `ReadingCond`; every etcd top-level statement is under `etcdEnvAssumption` over the real clock semantics
  (`etcdClockEnvAssumption`, `lib/etcdstart/ClockEnv.lean`, is S5's draft), and no transfer to a clock-stalled semantics
  exists (the files' is `lib/etcdstart/EnvTransfer.lean`'s `etcdFsExtsStall`). The server's members do not get S3 either: they never
  take it, their posts are conditional on it (`xS3`, `⌜ClockStepSat … → …⌝`, classical splits). The cache cannot do
  that: its `put`/`renew` panic refutations need the drift. So S3 reaches `NodeMain` only with S5's statement change
  and a clock stall transfer; `NodeMain`'s section also lacks the clock's instances (`[ExtSemantics clockExt]
  [ClockSemOk] [HasExt clockExt]`).
- **`commitLeased.law`**: not reached (linking stopped before it); it stays `cache.get.wp_proof`'s law hypothesis.

**Next:** once the coordinator rules on the tie (option 1 or 2) and S3's route: NodeMain's kind-11 arm at
`Node.specSvc` (`gen-link.py` for the dist client's link), the tie from `ltNodeShare`, S3 from the statement, and
`Node.spec`'s `sorry` deleted once `commitLeased.law` is a consequence of `txn.Commit.spec` (03's `txn-leaseok`, #91).

**Session 15 (2026-12-10): the clock tie as a mirror, the allocation done, the cache side a draft.** Coordinator-E's
ruling (#84 7577991271, option (a)): a mirror invariant `∃ n, monoNatAuth γk.clk n ∗ realTimeLb n`, superseding the
structure equation. Ledger 2026-12-10 ("the clock tie is a mirror invariant"); decisions "The clock tie is a mirror
invariant", "The lessor's epochs are numbered by claim"; perennial-changes (the extensions' ghost state from one `AllG`).
- **Done, built (VM, `tmp/s15-b1.log`).** `srvClusterBoot_allocGW` and `srvClusterBootOn_allocG` take `clk : GName := 0`
  (the KV names' clock name; post's last conjunct `γk.au = … ∧ γk.clk = clk`; `srvClusterBoot_allocG`/`_alloc` project
  it away, statements unchanged); `etcdstart.clusterAllocNC` (`AllocN.lean`) takes `clk` and returns `⌜γk.clk = clk⌝`
  first; `clusterAllocN` is it at `0`, statement unchanged (ClusterStart, ClusterStartD, putget build unchanged).
- **Draft, NOT committed: `tmp/s15-leasetiming.patch`** (apply with `git apply` in the worktree). `ClockTie.lean`
  rewritten: `clockTieN` (`clockTieN_ltNodeN`), a `glob` section over `Gg : GooseGlobalGS` with `clockMirror c := ∃ n,
  realTimeAuth ⟨inferInstance, c⟩ n ∗ realTimeLb n`, `clockTieInv γk := inv clockTieN (clockMirror γk.clk)`,
  `clockTieInv_lb` (`realTimeLbK γk X` below `ownRealTime τ`, mask ⊇ `clockTieN`), `clockMirror_alloc`; and
  `ltNode_cachedRead` moved from `OwnOps.lean`, over `ownRealTime` and `clockTieInv` (expiry branch: the mirror opened at
  `⊤ \ ltNodeN`). Specs: `cache.get/put` pre `∗ clockTieInv Γ.kv` (premise `clockTie` gone), `cache.renew` drops it
  (unused), `CacheOp.spec` `… ∗ N Γ ∗ clockTieInv Γ.kv ⊢`, `Node.specSvc` `(∀ Γ, N Γ ⊢ clockTieInv Γ.kv)`; proofs
  adjusted (`CacheRead`, `cache__get/put/renew`, `CacheOp`, `NodeSvc`); `ClusterAllocTie.lean`: `clusterAllocN_tie`
  (mirror, then `clusterAllocNC … c`, returns `clockTieInv γk`).
- **What failed** (`tmp/s15-b2.log`): `clockTieInv_lb` only (the rest of the leasetiming cone was not reached).
  `iinv Hi with Hm Hclose` gives `▷ clockMirror …`, not strippable by `imod`; with `>Hm`, the `clockMirror_timeless`
  instance (`unfold clockMirror realTimeLb realTimeAuth realTimeLbG; infer_instance`) fails to synthesize (`ClockTie.lean`
  :73), and then `persistent_entails_left (realTimeAuthK_lb …)`/`(realTimeLb_valid …)` fail to synthesize (`:85`, `:87`).
  Likely the `letI := hG.allG` in `realTimeAuth`/`realTimeLbG` blocking `Timeless`/`Persistent` search after unfolding:
  state the instance with `letI := (gooseClockGlobalGS (G := Gg)).allG` around the lb part (as Perennial's
  `realTimeLb_persistent` does), or prove timelessness of each conjunct separately (`monoNatAuthOwn`/`monoNatLbOwn` at
  their `AllG`), and replace `persistent_entails_left` by plain `ihave %h := realTimeAuthK_lb γk n X $$ [$Ha $Hl]` after
  splitting `Ha` (`realTimeAuth` is not persistent, so keep it by `iframe` before).
- Pre-existing WIP errors on the branch, untouched: `SnapApplyWalk:801`, `NewServerR:1009` (r48), `lessor__Promote:887`.

**Checks.**
1. `clusterFacts`/`clockTie` appear in no `TopLevelRobustness` statement: none of the 49 `Spec/**/TopLevelRobustness.lean`
   nor any `TopLevelDefs`/`TopLevelRobustness` file of any part names `clusterFacts`, `clockTie`, `realTimeLbK`,
   `realTimeAuthK` or `ClockTie`; `clusterAllocN` is named only in proofs (`Proof/.../putget/TopLevelRobustness.lean:178`,
   docs in `putgetk`'s); their imports reach no `AllocN`/leasetiming module.
2. Claim numbering: one definition, the applied `LeasePrimary` count plus one. `claimStep` (`KVAuthModelDefs.lean:520`,
   `c + W64 1` at `:523`; `claimAfter` `:559`); `ApplyLeasePrimary` (`Spec/.../EtcdServer__ApplyLeasePrimary.lean:44-45`,
   post `:68-71` at `c + W64 1`; proof writes `u64Be (prev + W64 1)` `:248`, calls `leasePromote` at `prev + W64 1`
   `:371`); `leasePromote.spec` post `lessorEpoch l γl (uint.nat index)` (`Spec/.../EtcdServer__leasePromote.lean:41-45`;
   its docstring line 35 still says "moves to `ε + 1`", stale); `srvLessorEpoch` `ε ≤ uint.nat c`
   (`InvApplier.lean:889-891`); `promiseOkK` keys `Γ.lt.eo` and `renewTok γl id (uint.nat c)` at the claim
   (`LeaseTimeGhost.lean:318-323`). No raft index anywhere.
3. `mt ≤ ttl` on recovered records: `recTTLsFrom` stores `grantTTL mt x.2.1` (`LessorRecover.lean:33-34`), the record's
   field `lsF "ttl" l ↦ grantTTL mt x.2.1` (`:124`); `grantTTL mt ttl := if sint.Z ttl < sint.Z mt then mt else ttl`
   (`LeaseRecord.lean:89`), so `sint.Z mt ≤ sint.Z (grantTTL mt ttl)` by cases (no named lemma; `grantTTL_ge` `:93` is
   the other bound).
4. No interim `Link` hypothesis: no `Link.lean`/`Results.lean` theorem takes one; the "interim" hits are documented
   interim axioms elsewhere (net/http's context axioms, `AddMonoInterim`, `ReqContextInterim`); `leasetiming/Link.lean`
   does not link `Node` (its `sorry`, `:7`).

**Next.** (1) Apply `tmp/s15-leasetiming.patch`, fix `clockTieInv_lb` as above, build the leasetiming cone
(`tmp/s15-lt2.sh`), commit. (2) Then NodeMain's kind-11 arm at `Node.specSvc`: `ltNodeShare` to carry `clockTieInv Γ.kv`,
the dist start through `clusterAllocN_tie`; S3's source and `commitLeased.law` still need the coordinator (Session 14).

**Session 16 (2026-12-10): the cache side of the mirror, built.** Commit `8dd19441ff` (branch
`lease-s4lease-swap2-wip/2026-12-09`). Session 15's patch applied, and its `clockTieInv_lb` fixed:
- **The fix.** Two causes, neither the `letI` alone. (1) `realTimeLbK` and `realTimeAuthK_lb` are stated at a `HeapGS`
  (their sections') and Perennial's `realTimeLb_valid`/`realTimeLb_persistent` take a `GooseLocalGS` too (instance
  section variables are included), so a lemma over `Gg : GooseGlobalGS` alone cannot use them: `clockTieInv_lb` moved to
  the `defs` section (`hG : HeapGS`, at `ownRealTime (G := hG.goose_globalGS)`). (2) The mirror's `Timeless`: local
  instances at `Gg` alone, `clockLbG_persistent`/`clockLbG_timeless` (under `letI := (gooseClockGlobalGS (G := Gg)).allG`)
  and `clockAuthG_timeless` (`letI := Gg.gooseAllG`), then `clockMirror_timeless` is `unfold clockMirror; infer_instance`.
  `realTimeAuthK_lb` is applied through `show realTimeAuth ⟨hG.goose_globalGS.gooseAllG, γk.clk⟩ n ∗ … from …`
  (`iexact` does not unfold `realTimeAuthK`).
- **Built** (VM, `tmp/s16-b2.log`, `tmp/s15-lt2.sh`): `ClockTie`, `ClusterAllocTie`, the five specs, `CacheRead`,
  `CacheOp`, `NodeSvc`, `cache__get/put/renew`; nothing else imports them. Only the known WIP errors remain.
- **Spec deltas** (ledger 2026-12-10, completed): `cache.get.spec`/`cache.put.spec`: premise `clockTie Γ.kv →` gone,
  pre `∗ clockTieInv Γ.kv`; `cache.renew.spec`: premise gone; `CacheOp.spec`: premise gone, `… ∗ N Γ ∗ clockTieInv Γ.kv
  ⊢`; `Node.specSvc`: `(∀ Γ, N Γ ⊢ ⌜clockTie Γ.kv⌝)` → `(∀ Γ, N Γ ⊢ clockTieInv Γ.kv)`. `leasePromote`'s docstring:
  the epoch moves to the claim number `uint.nat index`.
- **Not done (step 2 of Session 15's Next), and why.** `ltNodeShare γ Γ` carrying `clockTieInv Γ.kv` (which would
  discharge `Node.specSvc`'s new premise) is not local: `clockTieInv` needs `[HasExt clockExt] [ExtSemantics clockExt]
  [ClockSemOk]`, which the sections instantiating `ltNodeShare` lack (`client/Shares.lean:224-228`, `:284`, `:372`;
  `Start.lean:156-161`, `:942-1000`), and `NodeInv.lean` is below `ClockTie.lean` (the mirror's definitions would move
  to a module of their own that `NodeInv` imports). The start gets `c.γk` from `server/ClusterStartD.lean:531`'s
  `clusterAllocN`, shared with every dist example (putget's has no clock extension), so the start through
  `clusterAllocN_tie` needs a clock variant of that allocation, not a change to it. Proposed order: (a) a module
  `ClockMirror.lean` (`clockTieN`, `clockMirror`, `clockTieInv`, the instances, `clockMirror_alloc`) imported by
  `ClockTie` and `NodeInv`; (b) `ltNodeShare γ Γ := (∃ γn, inv …) ∗ clockTieInv Γ.kv`, `ltNodeShare_alloc` taking
  `clockTieInv γk`, the unfoldings in `CacheOp`, `WriterOp`, `NodeRight`, `cache__get:431` adjusted; (c) the clock
  instances in `Shares`' and `Start`'s sections (what their callers in the `*Linked`/`Link` files supply); (d)
  `ClusterStartD`'s allocation at a clock name, returning the mirror. NodeMain's kind-11 arm and `Node.spec`'s `sorry`
  still wait for S3's ruling.

**Session 17 (2026-12-10): the node's share carries the mirror; the start allocates it.** Commit `2e3b7a7492` (branch
`lease-s4lease-swap2-wip/2026-12-09`), Session 16's plan (a)-(d). Ledger 2026-12-10, "the client machine's share
carries the clock instances".
- **(a)** `leasetiming/ClockMirror.lean` (new, imports only `InvRequest`): `clockTieN`, `clockMirror`, `clockTieInv`,
  their `Persistent`/`Timeless` instances, `clockMirror_alloc`, moved out of `ClockTie.lean` (which keeps
  `clockTieN_ltNodeN`, `clockTieInv_lb`, `ltNode_cachedRead`). `NodeInv` imports it.
- **(b)** `ltNodeShare γ Γ := (∃ γn, inv ltNodeN (ltNodeBody γ γn Γ)) ∗ clockTieInv Γ.kv`, in a section of its own
  with `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`; `ltNodeShare_tie : ltNodeShare γ Γ ⊢ clockTieInv
  Γ.kv` is what discharges `Node.specSvc`'s `∀ Γ, N Γ ⊢ clockTieInv Γ.kv` at `N := ltNodeShare γ`;
  `ltNodeShare_alloc` takes `clockTieInv γk` first. `kvLeaseRight_of_ltNode` now takes the nodes' invariant
  (`inv ltNodeN (ltNodeBody γ γn Γ)`), so `NodeRight` needs no clock instance (`cache__get` passes `Hinv`);
  `CacheOp`/`WriterOp` destructure the share's two parts (`WriterOp.wp_proof` takes the clock instances; nothing
  links it yet).
- **(c)** The clock instances only where the share is named: `wlNodeShare`, its six arm laws, `nodeShareF`,
  `nodeShareF_eq` (`variable … in`; `wlShare`, `orchShareF` and the orchestrator side unchanged); `Start.lean`'s shares
  section and its start section from `nodes_of_sole` on (`distribute`, `bootSt_facts`, …, which k8s's start uses, stay
  clock-free); `StartAuth`'s start section; `NodeMain.spec`/`NodeDeployment.spec` and their proofs (`variable … in`).
  At the deployment: `etcdNetExts` holds `clockExt` (`etcdNetExts_hasClock`, local in `AdequacyClient`,
  `TopLevelRobustness`, `EtcdBootCOff`; `ExtSemantics`/`ClockSemOk` are Perennial's global `clock_semantics`/
  `clock_semantics_ok`), and `wp_NodeDeploymentFull` (`DispatchLinked`) already took the three instances. No
  `TopLevelRobustness` statement changes.
- **(d)** `server/ClusterStartD.lean`: `clusterStartDCK … (clk : GName)` (the old proof through `clusterAllocNC … clk`,
  post `⌜c.γk.clk = clk⌝` first); `clusterStartDC` is it at `0`, statement unchanged; `clusterAllocN` untouched.
  `leasetiming.clusterStartDC_tie` (`ClusterAllocTie.lean`, now importing `ClockMirror` and `ClusterStartD`; replaces
  session 15's unused `clusterAllocN_tie`): `clockMirror_alloc`, then `clusterStartDCK` at its name, post `clockTieInv
  c.γk ∗` `clusterStartDC`'s. `etcd_start` calls it; `etcd_start_stable` (shared with the crash start) takes
  `⌜lmOf d = .revocable⌝ -∗ clockTieInv c.γk`, used in class T's arm (`hlmT`); `EtcdBootCOff` (lease mode `.none`)
  gives it by contradiction.
- **Built** (VM, `tmp/s17-b3.log`, script `tmp/s17-b.sh`): the leasetiming cone, `ClusterStartD`, `Shares`, `Start`,
  `StartAuth`, `NodeMain`, `NodeDeployment` (Proof and Spec), `MembersStart`, k8s/dist `Start`. Only the known WIP
  errors (`SnapApplyWalk:801`, `NewServerR:1009`/`:1031`/`:1034`, `lessor__Promote:887`). **Not checked**, being behind
  those errors: `client/DispatchLinked`, `AdequacyClient`, dist `TopLevelRobustness`, `crash/EtcdBootCOff` (its new
  bullet: `iintro %h; exfalso; rw [hlm] at h; cases h`), `crash/ClusterStartCC`, putget's `TopLevelRobustness`. Their
  instance resolution (the three clock instances at `etcdNetExts`) is the thing to watch once the WIP errors close.
- **Not done** (as instructed): NodeMain's kind-11 arm at `Node.specSvc` (with `ltNodeShare_tie`), `Node.spec`'s
  `sorry`: S3's source awaits Upamanyu's ruling (Session 14); `commitLeased.law` likewise.

**Session 18 (2026-12-11): `commitLeased.law` proved from `txn.Commit.spec`** (branch `lease-timing-thm/2026-12-11`, off
`lease-promise-ghost/2026-12-10`). `txn.Commit.spec`'s success post now states `txn.PathsLeaseOk σ.kvs σ.leases.ids
((txnWireOf b.model).branch m.succeeded)` for a writing transaction (the ledger 2026-12-09 change, coordinator-E #84
7554780481), so the law is a pure consequence of the spec: `commitLeased_law_holds (wp_Commit : txn.Commit.spec) :
commitLeased.law` (`leasetiming/CommitLaw.lean`, defs tier, no linked result): the spec at `wl = none`, `dup = false`
(`KVOp.inWO_none`), its leased arm (the fourth disjunct under `□?false`), the success post weakened to `Q σ`, the
verdict, the responses and `PathsLeaseOk`. `cache.get.wp_proof` now takes `wp_Commit : txn.Commit.spec` (no law
hypothesis left), so the link passes the linked `Commit`. VM: `CommitLaw` and `cache__get` green. No axiom, `sorry`,
`Spec/` or `TopLevelRobustness` text changed. Left for `Node.spec`'s `sorry`: S3's source and the kind-11 arm.
