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
