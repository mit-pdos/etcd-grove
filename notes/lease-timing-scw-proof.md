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

### `RunSized`/`RunPrefix`/`Run`: not done

What it needs, beyond `Codec` and `Attempt`: a `Gen` spec (`genSpecId`, none yet), `CounterClock`, `perclient.History`
with `applySpecId` for `apply(c, in) = Do(nodes[c], in, codec, d)`, and the verdict:
`CheckOperationsVerbose.specP` at `isModelP (ltS ks)` (`ModelSpec.lean`) gives `Illegal → ¬ Linearizable`, which
`History`'s `Linearizable` refutes. The `applySpecId` step is where `upd` gets its orchestrator-side content: from
lintest's AU (and `Do.spec_svc`'s choice: the update for a known answer, or the unknown output committed by the
orchestrator), the analogue of kvremote's `pend_choice`, whose pending writes are R1's (blocked). Plan: state it as a
law over `Do` (`Do(a, boxIn i, cd, d)` with lintest's AU for `i` gives `K` of the output returned) and prove `RunSized`
parametric in it, as `Node` is in the op specs.
