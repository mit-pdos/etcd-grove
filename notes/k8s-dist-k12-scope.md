# K12: the distributed k8s deployment's top-level theorem (Scope and handoffs)

## The Scope package (K12-S, 2026-11-29), as reviewed


Agent K12-S for etcd-grove-03, 2026-11-29. Read-only scope: no Lean, Go, commit or build. Sources:
`/shared/etcd-grove-k8k8` (branch `k8s-dist-k8/2026-11-28` @ `756391c046`): `notes/k8s-dist-k8-scope.md` ("K8
complete" premise table, Handoffs K8-32..59), `notes/k8s-dist-lean-plan.md` (§1, §4 row K12), `notes/k8s-dist.md`,
`notes/k8s-dist-k9.md` ("What K10 and K12 need"), `examples/k8s/dist/*.go`, `Spec/.../k8s/dist/RunStore.lean`,
`RunStoreLinked.lean`, `RunStoreDefs.lean`. Also the K1 statement packet (`k8s-dist-stmt/2026-11-28:notes/k8s-dist-statement-packet.md`
and `notes/k8s-dist-statement/TopLevelDefs.lean`), the etcd-dist template (`Spec|Proof/.../etcd/dist/TopLevelRobustness.lean`,
`TopLevelDefs.lean`, `Start.lean`, `notes/etcd-dist-plan.md` §27), the single-process `k8s/all/TopLevelRobustness.lean`,
`Robustness/Statement.lean`, the `scw` skill, spec `PRINCIPLES.md` (§ shape), and #50 (coordinator-E, 2026-11-28 02:39Z:
**K1's sign-off waits for Upamanyu; write the Lean now, landing waits for his OK**).

**Bottom line.** The K1 packet already has the statement, and it passes the skill's checklist. K12 adds **no new statement
premise**: every premise K8 deferred is discharged inside the proof. K12 is bigger than the plan's 3-4 sessions. It owns three
machine programs nobody has specified yet (`StoreNode`, `CompactorNode`, `RunCompactor`), plus `AwaitCluster` and `ConnectRetry`,
and a start that etcd-dist never needed: two remote protocols with per-address budgets, three prefix shares, and a store
protocol bound after the seeds. My estimate is **8-11 sessions**. About 4 of them can start before K8 lands.

---

### 1. The statement

### 1.1 Program, machines, deployment

| Machines (`Robust`'s stable list; none crashes) | Program | What panics |
|---|---|---|
| member `i < k` (`k = d.Cluster.Members.length`, any `k ≥ 1`) | etcd-dist's `server.MainDeployment(d.Cluster, i)`, unchanged: `etcd_dist.serverProg d.cluster i` | nothing of its own (etcd_safe's server) |
| orchestrator 0 (store) | `dist.initialize'; dist.Orchestrator(d, 0)` → `MainDeployment(d, 0, Observer{Ready: no-op})` → `WellFormed`, `MainReady` → `AwaitCluster`, `RunStore` | `RunStore`: a compacted error outside `PastRead ∨ PinnedRead`; porcupine `Illegal` on `SharedModel` (full mode) via `CheckShared`; ~~Kubernetes' checker rejecting a history it applies to~~ (superseded: checker dropped, the user, 2026-11-29; K12a-8) |
| orchestrator 1 (compactor) | `dist.Orchestrator(d, 1)` → `RunCompactor` | `comp.CheckLog`: an API server's compactor revision decreased or ran ahead of the cluster |
| client machine `n < Apiservers` | `dist.NodeDeployment(d, n)` → `NodeMain` → `StoreNode` (its store, then `remote.Serve` of `k8s.Serve` per client `c ≡ n mod A`) | "the API server's store could not be made" (`NewStoreOnly` false; see Q3) |
| client machine `Apiservers + m`, `m < CompactorMachines` (= 1 + `comp.Servers` + 1) | `NodeDeployment` → `CompactorNode` (writer / own compactor / shared compactor, one `remote.Serve`) | nothing of its own |

- **Deployment.** The Go `dist.Deployment{Cluster, StoreW, CompW, StoreAddrs, CompAddrs}` is a value every orchestrator and client
  machine receives and checks with `dist.WellFormed`, returning on failure. The members check etcd-dist's `WellFormed(d.Cluster)`.
  `d` is not a premise.
- **Extensions.** `etcdNetExts` (`idIssueExt`, `fsExt` at `etcdFsSem`, `netExt`, plus `reflectExt` last since reflect-ext). This
  is etcd_safe's environment, as prose.
- **Timeouts.** porcupine's timeout and `CheckTimeout` return without a panic, so a timed-out check proves nothing. The header must
  say so (K1 packet).

### 1.2 Crash or no crash: recommend **no-crash first** (`Robust []`)

- `etcd_safe` itself (members crashing) cannot be proved over today's `idIssueExt` (D4b, in etcd-dist's header). `k8s_safe` with
  crashing members is a one-line statement change once `etcd_safe` lands, and its proof would reuse etcd_safe's member boot.
- Client machines never crash, as in etcd_safe. They carry state the checks rely on: the history, the caches, and the compactor's
  per-round runs. `examples/k8s/dist`'s Go test kills members only.
- So: theorem `k8s_safe_nocrash` now, with spec `k8s_robust_nocrash.spec`. Crashing members (`k8s_safe`) follow `etcd_safe`.

### 1.3 Bounds

- `threads := etcdThreads` (`2^28`) and `bound := etcdSteps` (`2^48`), etcd-dist's named constants. The cap `2^48` comes from the
  server's specs: idutil's 48-bit suffix, mvcc's change count, auth's fuel.
- The k8s side needs nothing lower:
  - `RunStore` needs `threadBound ≤ 2^30` and `receiptBound ≤ 2^63`;
  - `NewStoreOnly` needs `threadBound ≤ 2^30 − 1`;
  - `storeRevBound = 2^61` is K10's revision law, from time receipts under `2^48`.
- The workload's own sizes (`Clients·Ops + Watchers·WOps < 2^48`) are checked in Go by `WellFormed`, not bounded by the statement.
- Both bounds are named constants; there is no bare literal.

### 1.4 Draft statement (K1's text; changes from K12 marked)

```lean
-- Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/TopLevelRobustness.lean, namespace k8s_dist
def k8s_robust_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : examples.etcd.dist.server.Assumptions]   -- the members (as etcd_robust_nocrash)
    [k8s_sem : examples.k8s.dist.Assumptions]               -- the program's package; bundles its imports'
                                                            -- classes (etcd.dist.client, k8s.etcd3, ...) [K12: D5]
    [log.NewModel]
    (d : Deployment)                                        -- Go's dist.Deployment, checked in Go
    (boot : List LogEntry) (Hbf : etcd_dist.BootFacts d.cluster boot)
    (Henv : etcd_dist.EtcdEnv d.cluster)
    (σs σo σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.cluster.members.length ∧ ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ)
    (Hσn : σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    (HEnv : EtcdVerifyOff) (Hfips : crypto.fips140.GodebugFips140Off),
    Robust [] (machines d σs σo σn) g (threads := etcd_dist.etcdThreads) (bound := etcd_dist.etcdSteps)
```

K12 changes against K1: the binder list shrinks to what the proof needs (Upamanyu's standing rule, coordinator-E on D5). K1
lists `errors`, `fmt`, `rpctypes`, `cache.v3` and `etcd.dist.client` separately. K8-50 found that `k8s.dist.Assumptions` already
carries `import_client_Assumption`. K12 checks which of `RunStoreLinked`'s section classes (`k8s.etcd3`, `v3rpc`, `etcdserver`,
`cache.v3`, `client.v3`, `etcd.dist.client`) are fields of `k8s.dist.Assumptions` transitively, and binds only the rest.
`[CompactorRegistry]`, `[NetProtoGS]`, `[RemoteGS]`, `[PromRegGS]` and `[NaInvG]` are **not** binders: the start or each machine's
boot allocates them.

### 1.5 Every definition the statement names

| Name | New/existing | Kind | Where |
|---|---|---|---|
| `Robust`, `DistCrashNstepsBelow` | existing | framework | `Robustness/Statement.lean` |
| `etcdNetExts` (+ instances) | existing | extensions | etcd-dist `TopLevelDefs`/`FsExts` |
| `etcd_dist.BootFacts`, `EtcdEnv`, `ServerStart`, `ClientStart`, `etcdThreads`, `etcdSteps`, `serverProg`, `deploymentLit` | existing (audited with etcd_safe) | premises / programs | `Proof/.../etcd/dist/TopLevelDefs.lean` |
| `EtcdVerifyOff`, `GodebugFips140Off`, `log.NewModel` | existing | environment / model | as etcd_safe |
| `examples.etcd.dist.server.Assumptions`, `examples.k8s.dist.Assumptions` | existing (generated) | package assumptions | `GeneratedProof/...` |
| `k8s_dist.Workload`, `k8s_dist.Deployment` (Lean records of the Go structs) | **new** | data | `Proof/.../k8s/dist/TopLevelDefs.lean` |
| `k8s_dist.deploymentLit d : Expr` (the Go value, field for field, over `etcd_dist.deploymentLit`) | **new** | program text | same |
| `orchProg d j`, `nodeProg d n`, `machines d σs σo σn` | **new** | program text | same |
| `Deployment.nodeCount d` (`NodeCount(StoreW) + NodeCount(CompW)`, as a Nat; extra machines return at once) | **new** | count | same |
| `orchCount := 2` | **new** | named constant | same |

The new trusted text is the records, the literal, three program expressions and a count, about 150-250 lines. There is no new
premise predicate.

---

### 2. Premise ledger: what K8 deferred to K12, and how each is discharged

Rows from "K8 complete" (K8-49/50) and K8-32..38. **None becomes a statement premise.**

| # | Premise (of `RunStore.spec` unless noted) | K12 discharges it by | Kind |
|---|---|---|---|
| 1 | `[NetProtoGS]` | `netProto_alloc ⊤` at the start (etcd-dist step 0) | start allocation |
| 2 | `[k8s.dist.Assumptions]` | the statement's binder (§1.4) | binder |
| 3 | `errors.AsTarget rpctypes.EtcdError.ty` | lemma `rpctypesEtcdError_asTarget` (etcd-dist §27.2, k8s_all's) | lemma |
| 4 | `Nonempty (WEnv GF)` | `wenv_nonempty` | lemma |
| 5 | `Γ.auth = false` | `WellFormed`'s `!c.Cfg.Auth` ⇒ `authOf d.cluster = false` at the start's `clusterStartDA` | WellFormed spec + start |
| 6 | `membersAt epsL Γ`, `eps ↦*□ epsL` | `membersAt_of_members` (start step 3); `Deployment.Endpoints` spec (exists, etcd-dist) | start + spec |
| 7 | `plainEndpoints epsL` | `addrOk_plainEndpoint` (unrotated eps) | lemma |
| 8 | `threadBound GF ≤ 2^30`, `receiptBound GF ≤ 2^63` | the adequacy's `hT`/`hb` at `etcdThreads`/`etcdSteps` (etcd-dist's `EtcdBootNCAt` shape) | adequacy constants |
| 9 | `↑lintestN ⊆ ⊤ \ E` | the choice of `E`, `storeDoOk`'s mask (K10's `drvED` side), fixed in the store protocol | definition choice |
| 10 | `0 ≤` each count; `C + W < 2^31`; **`C·Ops + W·WOps < 2^48`** | **`WellFormed`'s new Lean spec** (post on `err = nil`), in `MainDeployment`'s proof | WellFormed spec |
| 11 | `C + W ≤ addrsL.length`, `addrs ↦*□ addrsL` | `WellFormed`: `len(StoreAddrs) = AddrCount(StoreW) = storeClients = C + W`; `Deployment.Workload` spec | WellFormed spec |
| 12 | `isPkgInit k8s.dist`, `context.isClosedchanInit` | `dist.initialize'` in `orchProg`/`nodeProg`, from `etc/gen-init.py` entries for the dist package (`Init`/`InitLinked`; today only `Base.lean`, K9-19) | gen-init |
| 13 | `levelTok 0` | `threadTok_level0` at the orchestrator's boot (etcd-dist's `orchBoot`) | boot |
| 14 | `[∗list] a ∈ addrsL, ∃ P Q, addrProto a P Q` | start: every `StoreAddrs` address set to the store service (K10's `svcAddr`) | start allocation |
| 15 | the two seed AUs on `etcdKV Γ.kv` (`seedOp kA/kB`, `kvRoom`) | start step 4: `kvPfx_alloc` (the `kvPfxHP` form, K8-2) of `/registry/` for the store orchestrator, from the cluster's client `etcdKV` (lease mode `none`) | start allocation |
| 16 | the contract's `libState` at `(pMF (seedSharedL r1 r2) decOp).init` | the store protocol's **late binding**: the start allocates an unset once-cell for `(g0, γ)`. The orchestrator sets it in the contract wand (`={⊤}=∗`, after the seeds), and API servers read it per call. Shared with K10 | start + K10 |
| 17 | `StoreCodec` triple ⇒ `storeDoOk` (incl. `OutRevsBelow`, `Compacted →`, `cachedObjOk`, ≤ 200 events) and `r2 < storeRevBound` | **K10** (the `remote.Do` instance from `Serve.spec`, the revision law). K12 only feeds K10's protocol at the start | K10 |
| 18 | `storeObsOk obs` | `Orchestrator`'s proof: `Ready` is `func(){}` (a trivial triple), `History` is nil | Orchestrator spec |
| 19 | `Henv` and K1 D6: `backendUnderQuota`, `grpcRepliesFit` with the k8s workload | carried as etcd_safe's opaque Props at `d.cluster`. Their eventual discharge must cover k8s writes/replies | existing premise (meaning: Q5) |
| 20 | the cluster in "clients compacting" mode (`cmp = true`, `cret` per K11) | the start passes K11's `(cmp, cret)` to `clusterStartDA` instead of `cmpOf` (`bootCfg_off` admits any at `Retention = 0`). `member_boot_dist` is generic in it | start parameter (K11 decides `cret`: Q6) |
| 21 | compactor machines' protocols, compactor prefix shares (`/k8sdist-compactor/`, `compact_rev_key`), `compactShare`-like facts | start step 4, from K11's definitions | start + K11 |
| 22 | `[CompactorRegistry]` (`γreg`, in every k8s `isPkgInit`) | **per machine**: each k8s machine's boot allocates its own `γreg` and instantiates the class locally. It is never a statement binder, since a single global `γreg` would make two machines' package states collide | boot |
| 23 | `[PromRegGS GF]` (k8s `get_isPkgInit_wf`) | as etcd-dist's machines do (per-machine allocation). Check it fits `etcdDistGF`'s universal camera | boot |

**New statement premises: none expected.** Two places could force one, and both are flagged:
- **Q3, `NewStoreOnly`'s failure arm.** If the user wants the "store could be made" panic kept, the alternative to a Go change is
  strengthening the featuregate `Set` and `etcd3.New` trust-boundary specs. That is an axiom change, not a premise.
- **Q6, a `Rounds` fallback.** It is a Go change (`WellFormed` fixes `Rounds = 1`), not a premise.

Rule #8 applies to both.

---

### 3. The work

### 3.1 Go changes

| # | Change | Why | Approval |
|---|---|---|---|
| G-K12a | `StoreNode`: on `!ok`, `return` (or hold) instead of `panic` | `NewStoreOnly.spec` allows `ok = false` (featuregate `Set` may fail per its trust boundary; `etcd3.New` may err). As written, the panic cannot be proved unreachable. k8s_all's `newStore` failing is a return too. See Q3 | coordinator (program change) |
| G-K12b | (superseded: checker dropped, the user, 2026-11-29) (optional, D4) a Go non-vacuity test showing Kubernetes' checker reached on one cluster | coordinator-E asked for it with K1. Check whether it was added (`TestRealCheckShifted` is pure, not a deployment run) | test only |
| — | `etc/featuregate-check.py`, `etc/exit-check.py`: add the dist programs' closures | the featuregate environment assumption (`Proof/k8s_io/apiserver/pkg/util/feature/Gate.lean`) must be claimed of `NodeDeployment`/`Orchestrator` too | script config |

### 3.2 Lean, in order (riskiest first), with sizes (1 session ≈ 150k context)

| Step | What | Size | Risk | Needs |
|---|---|---|---|---|
| **S1** | **Start design + remote generalization.** `Net/.../remote`: `mapCtx_alloc` with a per-address budget `N : GoString → Nat`. The store needs `Ops` for clients and `WOps` for watchers; the compactor writer needs `Rounds` and each API server `Rounds`. Then **two protocols under one `RemoteGS`**: one slot-info type `I` covering both (a sum, or a common record), or `mapN` parameterized so that two `RemoteGS` can coexist. Then `addrs_set_proto` for two address sets. Write `k8s_start` step 4's statement: three prefix shares, the store's once-cell, and K10/K11's protocol hooks as parameters | 1.5-2 | **high**: etcd-dist never had two client-machine workloads (§27.1: "one `RemoteGS ρ`"); touches remote's users (kvremote, writers, principals) if `I` changes | K10/K11 agree the protocol shapes (late-bound store state, compactor log wire) |
| S2 | `WellFormed` spec + proof (K8-33's plan): pre `isPkgInit ∗ deploymentRepr d.Cluster dc ∗ StoreAddrs ↦*□ sa ∗ CompAddrs ↦*□ ca` (+ fips140 as `deployment.WellFormed`'s); post `err = nil →` the store bounds (rows 10-11), `CompW.Kind = Compactor ∧ Rounds ≥ 1`, address facts (`AddrOk`, distinct, apart from members), cluster no-auth/`Retention = 0`/no workloads. Callees: `deployment.WellFormed`, `AddrOk` (exist), new `AddrCount`, `NodeCount`, `storeClients`, the `seen` map loops | 1 | low-medium (map loops; etcd-dist's `Addrs.lean` is the pattern) | none (can start now) |
| S3 | Deployment plumbing: `Deployment.Workload`/`.Node` specs; `k8s_dist.deploymentRepr`, `deploymentLit` + `wp_deploymentLit` (`Proof/SliceLit.lean`); `TopLevelDefs.lean`; the Spec `TopLevelRobustness.lean` from K1 (header per skill); `TopLevelWitness.lean` (`premisesSat`, reusing etcd-dist's `PremiseWitness` at a workload-free cluster, auth off, `Retention = 0`); gen-init entries for `k8s.dist` (the closure joins etcd-dist client's and k8s etcd3/compactor's inits) | 1-1.5 | medium (the `Init` closure is the union of two large ones; `features.init_0_ok`) | none (can start now) |
| S4 | Dispatch specs + proofs, spec-first, over callee specs as hypotheses: `MainDeployment`, `Orchestrator`, `MainReady`, `NodeDeployment`, `NodeMain` (etcd-dist's `client/{MainReady,…}` pattern, ~1000 lines there). Shares `orchShareK d j`, `nodeShareK d n`. Draft Spec files for the callees K12 owns: `StoreNode`, `CompactorNode`, `RunCompactor` (+ `AwaitCluster`, `ConnectRetry` in `etcd/dist/client`) | 1-1.5 | low-medium | `RunStore.spec` (K8, exists); drafts of K10/K11 shares |
| S5 | `AwaitCluster`, `ConnectRetry` proofs (over `newClient`, `KV_Get_dist`/view, `Close`, `time.Sleep`) | 0.5 | low | etcd-dist client specs (lean) |
| S6 | `StoreNode` proof: `newKubeClient` (`kubernetes.New` over K7's dist instance, `Rotate`), `NewStoreOnly` (after G-K12a), the `go remote.Serve` loop with `op = Serve` at `StoreCodec`, `holdForever`. Uses K10's `Serve` ⇒ `remote.Serve` op spec and the late-bound protocol | 1 | medium (per-machine `isStore`/`kInvD` access; `CompactorRegistry` per machine) | K10 |
| S7 | `CompactorNode` + `RunCompactor` proofs (`ConnectRetry`, the three arms, `remote.Serve`/`Report` at `compactorCodec`, `CallAll`, `CheckLog` loop over rounds) | 1-1.5 | medium (Rounds and the shared compactor's restart are K11's risk, inherited) | K11 (+ K7's `compact` law, K1 D3) |
| S8 | The start `k8s_start` (etcd-dist's `etcd_start` steps 0-3 reused at `lm = none`, `auth = false`, K11's `cmp/cret`; step 4 from S1), `BootBad` analog (a malformed `d` with a well-formed cluster: members boot as class E, k8s machines return), `orchBoot`/`nodeBoot`, `k8sBootNC_holds`, `k8s_safe_nocrash` (Proof `TopLevelRobustness.lean`), linking modules (`DispatchLinked`, `etc/gen-link.py` entry or a hand Link as `RunStoreLinked`), `etc/tcb-collections/k8s-dist.txt`, tier-check/bounds baselines | 1.5-2 | medium (assembly; `member_boot_dist` reused unchanged at `etcdDistGF`) | everything above, K10, K11 |
| **Total** | | **8.5-11** | | |

### 3.3 Dependencies

- **On K8 landing:** `RunStore` (linked, no hypothesis), `KVPfxDist`'s `kvPfxHP`, `StoreInv`/`kInvD`, `callD`/`Serve` specs. S2,
  S3, S5 and the S1 design need none of it; S4 needs only `RunStore.spec`'s text, which is stable.
- **On K10** (not started): the store protocol (`svcAddr`, the late binding), `StoreCodec` ⇒ `storeDoOk`, the revision law. S1
  needs its *shape*; S6 and S8 need its proofs.
- **On K11** (not started) and K7's `compact` law: the compactor's protocol, invariant, prefix shares and `(cmp, cret)`. S1
  needs the shape; S7 and S8 need the proofs.
- **On lean:** `etcd_safe_nocrash` is proved (F8; auth classes discharged), so its start, member boot, `BootBad` and witness are
  reusable. The net extension and remote are in `Net/` (this repo, not Perennial), so the remote generalization is a local
  change. The K6 interim axioms (`KV_GetE_dist`, error arms) still have their `axiom` review pending (coordinator-E's gate).
- **On Upamanyu:** K1's statement sign-off before landing.
- **Can start before K8 lands:** S2, S3, S5, the S1 design (and the remote `mapCtx_alloc` generalization), and S4's Spec drafts.
  That is about 4-5 sessions.

---

### 4. Risks and open questions (each with a recommendation)

**Q1. Crashes (what the theorem means).** Recommend no-crash first, then members crashing (`k8s_safe`) once `etcd_safe`'s idIssue
crash interpretation (D4b) lands. Client machines never crash, as in etcd_safe.

**Q2. Kubernetes' checker is mostly vacuous on one cluster (D4).** (Superseded: checker dropped, the user, 2026-11-29; K12a-8.) It applies only without foreign revisions, so the claim that
always runs is porcupine on `SharedModel`. Recommend keeping the header caveat and adding the Go non-vacuity run. This is the
user's/Upamanyu's call on meaning, already queued with K1.

**Q3. `StoreNode`'s panic on `NewStoreOnly` failure.** It is unprovable under today's specs: featuregate `Set` may fail by its
trust boundary, and `etcd3.New` may err. Options:
- (a) Go `return` on `!ok` (G-K12a). The machine then answers no call, so the orchestrator's `remote.Do`s fail, which is handled.
- (b) Strengthen `Set` (success for the table's values) and `etcd3.New`'s spec (no error with these arguments). This is a
  trust-boundary change under rule #8, plus an `axiom` review.

**Recommend (a).** It matches k8s_all, where `newStore` failing returns, and loses no property the store check states.

**Q4. Two remote protocols and per-address budgets.** This is a `Net/` remote change, not Perennial. Recommend one `RemoteGS`
with `bud : GoString → Option Nat` already general: generalize `mapCtx_alloc` to a per-address `N`, and give one slot-info type
for both services, so that there is one map invariant. The alternative is namespace-parameterized `mapN` with two `RemoteGS`.
Decide in S1's first hour with K10/K11's owners. If `I` must change, every remote user is touched (kvremote, writers,
principals), so prefer an `I` that keeps theirs as an instance.

**Q5. `EtcdEnv`'s opaque workload premises (D6).** `backendUnderQuota` and `grpcRepliesFit` now also cover the k8s workload's
writes and replies. No text changes, but the meaning widens. Recommend saying so in the header, and treating their eventual
discharge (etcd_safe's open items) as covering both.

**Q6. `(cmp, cret)` and `Rounds`.** Both are K11's call:
- `cret`: the K1 packet says `cret = 0`, but etcd-dist's `compact` needs `cret = 1` for `KV_Compact_dist`, which K11 must check.
- If the shared compactor's per-round restart defeats K11, the fallback is a Go `WellFormed` with `Rounds = 1` (program change).

K12 takes whatever K11 fixes; no statement text changes either way.

**Q7. Per-machine package ghost (`CompactorRegistry`, `PromRegGS`).** These are classes, fixed once per proof context. Each
k8s machine has its own `endpointsMap`/registry, so the boot of each machine must allocate and instantiate its own; check
that `isPkgInit`'s `get_isPkgInit_wf` lets the instance be chosen after allocation. Low risk (etcd-dist's per-machine package
state works the same way), but verify in S3.

**Q8. Size.** The plan's 3-4 sessions predate the finding that `StoreNode`, `CompactorNode` and `RunCompactor` are unspecified,
and that two protocols are new. Recommend budgeting 8-11 and splitting K12 in two:
- K12a (S1-S5, before K10/K11);
- K12b (S6-S8, after them).

**Q9. Binder list.** Recommend the minimal list (§1.4), checked against `k8s.dist.Assumptions`'s fields. Any class not
reachable from it is added and named in the header.

---

### 5. k8s_all vs K12

| | `k8s_robust_single_process` (landed) | `k8s_robust_nocrash` / `k8s_safe_nocrash` (K12) |
|---|---|---|
| Machines | one process, never crashes | `k ≥ 1` members (etcd-dist's server), 2 orchestrators, `Apiservers` store API server machines, `CompactorMachines` compactor machines; none crashes |
| Clusters | two (store's `k₁ ≤ 1000`, compactor's `k₂ ≤ 600`), in-process | **one**, shared by both workloads, any `k` `WellFormed` admits |
| Network / faults | in-process partitions from schedules the program draws | every fault of the net extension (delay, cut direction, refused dial; partitions) between real machines |
| Store check | porcupine on `Model` (no foreign revision, no compaction), then Kubernetes' checker | porcupine on `SharedModel` (foreign revisions, compacted reads, pending writes), Kubernetes' checker where it applies (rarely), plus the new compacted-error-provenance panic |
| Compaction | the compactor on its own cluster; the store's cluster never compacted | the compactor compacts the store's cluster while it serves |
| Compactor | 5 API servers + writer, one round | the same split across machines, `Rounds ≥ 1` (fresh compactors per round) |
| API servers | one store in-process | `Apiservers` machines, each with its own etcd client and store; clients spread `c mod A` |
| Configuration | program args, `ParamsOk` in Go | `d : Deployment`, `WellFormed` in Go (`C·Ops + W·WOps < 2^48`, versus `2^60`) |
| Premises | `BootFacts` ×2, `Hlow`, 4 opaque env Props, `HAs`, `HDs`, `HWal`, `Hfs`, `EtcdVerifyOff`, **`Hprem₁`/`Hprem₂` (Iris premise bundles)** | etcd_safe_nocrash's: `BootFacts`, `EtcdEnv`, `ServerStart`, `ClientStart`, `EtcdVerifyOff`, fips140 off. **No Iris or function-contract premise** |
| Client trust | in-process etcd client proved | the `_dist` client axioms (etcd_safe's + K6's error arms, axiom review pending) until #24 S2 |
| Bounds | `2^28` threads, `2^48` steps (literals) | `etcdThreads = 2^28`, `etcdSteps = 2^48` (named) |
| Not covered | crashes; timed-out checks | crashes; auth; etcd's own compactor; DaemonSet/authz; timed-out checks; the binaries' JSON parsing (as etcd_safe) |

## Decisions (approved by the user, 2026-11-29, via etcd-grove-03)

- Start K12a now: `WellFormed`'s Lean spec, the deployment literal, the statement's Defs/Spec trio and
  witness, the dispatch specs, `AwaitCluster`/`ConnectRetry`, the start design. K12b (machine proofs,
  start, assembly) waits for K10/K11.
- First theorem: no machine crashes (network faults allowed): `k8s_safe_nocrash` / `k8s_robust_nocrash.spec`;
  crashes later.
- Go change (Q3 (a)): `StoreNode` returns when `NewStoreOnly` fails, as k8s_all does when `newStore` fails.
  Property checks keep panicking.
- Q2, Q4-Q7, Q9: the Scope's recommendation (below, "Forms decided").

## Forms decided (K12a-1)

- **Q2** (Kubernetes' checker mostly vacuous on one cluster): the header says so ("on one shared cluster it
  seldom applies"); the Go non-vacuity run (G-K12b) is still to add.
- **Q4** (two remote protocols): one `RemoteGS` with a per-address budget and one slot-info type; decided
  in S1 (not started).
- **Q5** (`EtcdEnv`'s workload premises): no text change; the header says their workload is the k8s
  workloads' writes and replies.
- **Q6** (`(cmp, cret)`, `Rounds`): K11's; no statement text depends on them.
- **Q7** (per-machine `CompactorRegistry`, `PromRegGS`): per machine at boot, never statement binders (to
  verify in S3/S8).
- **Q9** (binders): `[server.Assumptions]`, `[k8s.dist.Assumptions]`, `[log.NewModel]` only.
  `k8s.dist.Assumptions` has the fields `import_client_Assumption` (etcd-dist's client),
  `import_etcd3_Assumption`, `import_clientv3_Assumption`, `import_kubernetes_Assumption`, ...;
  `server.Assumptions` has `import_etcdserver_Assumption`. Still to confirm at assembly (S8): that
  `v3rpc`'s and `cache.v3`'s classes, which `RunStoreLinked` takes as section variables, are reached from
  these (else a binder is added and named in the header, a hard stop).
- **No Proof `TopLevelRobustness.lean` yet**: a `sorry` theorem would add to the trust baseline; as for
  etcd-dist's crash statement, the Spec file states it ("DRAFT ... Not proved yet") and the witness
  (`TopLevelWitness.lean`) checks its premises are satisfiable.
- **`Deployment.nodeCount`**: `(NodeCount(StoreW) + NodeCount(CompW)).toNat` over `Workload.nodeCountZ`
  (Go's `NodeCount` as an integer); `compactorMachines := 1 + 3 + 1` (Go's `CompactorMachines`);
  `storeKind`/`compactorKind` named.
- **`WellFormed.spec`**: soundness only (`err = nil → d.WellFormed`), as etcd-dist's; `Deployment.WellFormed`
  states the members' and client addresses jointly `Nodup` (derivable: the cluster's `WellFormed` gives the
  members' addresses distinct, and `nodes = []`).

## Handoffs

### K12a-1 (2026-11-29)

START HERE (next agent; K12a-7's handoff, 2026-11-29):
- S5 done, sorry-free, no axiom (lc.sh -a, 0 errors each): `fba4d411eb` `AwaitCluster.wp_proof`
  (`Proof/.../etcd/dist/client/AwaitCluster.lean`; over newClient, WithTimeoutBackground, ErrAny, kv.Get, Client.Close,
  time.Sleep; existing spec unchanged); `517f4f09dc` NEW `ConnectRetry` spec+proof (`Spec/.../etcd/dist/client/
  ConnectRetry.lean`: newClient's success case, `isNewClient cl addrs V ∗ clientNoProxy ∗` anonymous cfg; over
  newClient, time.Sleep).
- Forms decided: the read is `kv.Get.spec` directly (at `isKv_of_kvClientAt`, many endpoints) with its trivial `Q`
  (left disjunct), not `wp_pgGet` (putget-invariant-specific, one endpoint). So AwaitCluster.spec's `kvReadAu`
  premise is unused (could be dropped from the spec and from `clusterShare` later: a weakening, not done, it is
  another package's statement). `errors.AsTarget rpctypes.EtcdError` inline (`Or.inr (by go_type_set)`), not via
  `rpctypes.Init` (a 1503-module cone).
- Build of record at `517f4f09dc` (fk-lean1, `fklean1-check.sh`, targets the two new Proof modules, Spec ConnectRetry in
  their cone): **Build completed successfully (5266 jobs), exit 0**, no sorry; log /shared/tmp/k12a/build-517f4f09dc.log.
- S8 Link list (to add to the k8s-dist Link, or a hand Link): `Deployment.Node.wp_proof` (K12a-6),
  `etcd_dist_client.AwaitCluster.wp_proof`, `etcd_dist_client.ConnectRetry.wp_proof` (both in etcd/dist/client:
  either gen-link's etcd-dist client list or k8s-dist's hand Link), with the dispatch proofs of S4.
- What remains before S8: S1 start design (two protocols under one RemoteGS, `mapCtx_alloc` per-address budget,
  `k8s_start` step 4 statement; needs K10/K11 shapes); S6 `StoreNode` proof (waits for K10); S7 `CompactorNode` +
  `RunCompactor` proofs (wait for K11; `ConnectRetry.spec` is ready for them). MainReady/NodeMain take
  StoreNode/CompactorNode/RunCompactor specs as hypotheses (`sN`/`cN`/`cO` parameters, S1 shapes).

Previous handoff (K12a-6's, 2026-11-29):
- Q9 CONFIRMED in Lean (fk-lean1, lean-check): `example [k8s.dist.Assumptions] : v3rpc.Assumptions :=
  inferInstance` and the same for `cache.v3.Assumptions` both elaborate (control without the binder fails).
  No binder to add; the statement stands. Probe deleted.
- Done, sorry-free, no axiom (lc.sh -a, 0 errors each): `c51275a3d7` K12a-5's patch (NodeMain's pure lemmas
  in `DispatchDefs`, `eps_plain`); `4b3cbff213` `Orchestrator` (over `MainDeployment.spec`; the observer
  literal needs `wp_func_lits` after `wp_auto`); `838539b06d` NEW `Deployment.Node` spec+proof
  (`Spec/.../k8s/dist/Deployment__Node.lean`: result = `Deployment.nodeOf`; over `NodeCount.spec`);
  `e1ad51597f` `NodeDeployment` (over WellFormed, Endpoints, Deployment.Node, NodeMain specs; `d.Workload(j)`
  inlined) + `wlPureK_store`/`wlPureK_comp` in DispatchDefs; `a66a07351f` `MainDeployment` (over WellFormed,
  Endpoints, ended, MainReady); `deb623c874` `MainReady` (over AddrCount, storeClients, ended,
  `etcd_dist_client.AwaitCluster.spec`, RunStore, RunCompactor).
- Forms decided: `d.Node(n)` gets its own spec (one triple per Go function) rather than inlining (4 exits);
  `d.Workload(j)` stays inlined. Link: `Deployment.Node.wp_proof` must be added to the k8s-dist Link list at S8.
- Build of record at `deb623c874` (fk-lean1, `fklean1-check.sh`; targets: the seven touched Proof modules +
  Spec CompactorNode/StoreNode/RunCompactor): **Build completed successfully (5551 jobs), exit 0**, no sorry
  in k8s/dist; log /shared/tmp/k12a/build-deb623c874.log.
- Patterns: after `wp_if_destruct` on a `!=`, the continue path comes FIRST (`<;> try end_exit`); `wp_if_destruct`
  substitutes `j = W64 0` itself; a pointer-receiver call is `wp_method_call; wp_call; wp_auto` to reach the
  value method (`#(methods T "M" #v)`), a second round inlines it; rewrite an Iris hyp's `if` by
  `irevert H; simp only [...]; iintro H`; `wp_auto` errors escape `try` (delete it when the goal is `Φ _`).
- Next: S5 `AwaitCluster` proof (newClient, defer Close, 60-try loop of WithTimeout/Get/cancel/Sleep; the read
  as `wp_pgGet` in putget/ClientCalls.lean with `kvReadAu`), then `ConnectRetry` spec+proof; then the
  remaining hypotheses (RunCompactor, StoreNode, CompactorNode proofs) and S8 linking.

Previous handoff (K12a-5's, 2026-11-29):
- Merged lean d200d69940 (K8 landed, raft-ready-durcommit): `e59d555e46`, no conflicts, no generated file
  touched (pin unchanged). Build of record at `e59d555e46` (fk-lean1, `fklean1-check.sh`, the K12a targets
  of K12a-4's record plus `TopLevelWitness`, `WellFormed`, `DeploymentLit`, `NodeCount`, `AddrCount`,
  `InitLinked`, `PkgTable`, Spec `TopLevelRobustness`): **Build completed successfully (5945 jobs), exit 0,
  0 errors**; log /shared/tmp/k12a/build-e59d555e46.log. fk-lean1 61 GB free after it.
- Uncommitted, UNCHECKED drafts (stopped at the context limit): /shared/tmp/k12a/k12a5-drafts.patch
  (`git apply` it): moves NodeMain's pure lemmas (`sum_nowrap`, `addrCount_store`, `len_of`, `ne_nil_of`,
  `w1_ne_w0`) into `DispatchDefs` (section `pureLemmas`; a proof module cannot import NodeMain's proof),
  adds `eps_plain` (d.WellFormed -> plainEndpoints d.eps, from etcd-dist's `members_plain`; imports
  `etcd.dist.AddrPlain`), and opens `MainReady`, `MainDeployment`, `Orchestrator`, `NodeDeployment` proofs
  (headers, callee hypotheses, first steps, then `sorry`). MainReady: `threadTok_level0` gives `levelTok 0`;
  `clusterShare`'s `membersAt`/`kvReadAu` are persistent (AwaitCluster and RunStore both use them);
  `ended.spec`/`RunStore.spec` elaborate from `[dist.Assumptions]` (its `import_etcd3_Assumption`
  instance); `orchMachinePureK` destructs to RunStore's premises; the share's `if` is rewritten on the
  goal (`rw [show (if ..) = .. by rw [if_pos hk]]`), as NodeMain does. MainDeployment/NodeDeployment:
  `etcd_dist.Deployment.Endpoints.spec` on `v.Cluster'` (its post `sl ↦*`: `ipersist` it for MainReady's
  `↦*□`); `d.Workload(j)`/`d.Node(n)` by `wp_method_call; wp_call` (zero `Workload{}` literal on the
  not-ok path: see DeploymentLit's notes on `LiteralValue`).
- Q9 probe written, not run: /shared/tmp/k12a/K12aQ9.lean (copy into the worktree as an untracked
  `Scratch/` file, lean-check it, delete).
- Next (unchanged): the four proofs, S5 (`AwaitCluster`: newClient, defer Close, 60-try loop of
  WithTimeout/Get/cancel/Sleep; `ConnectRetry` spec+proof), Q9 confirmation (STOP if it fails).

Previous handoff (K12a-4):
- Done (fk-lean1, `lc.sh -a`, 0 errors): `7d8c470996` S4's specs. `Proof/.../k8s/dist/DispatchDefs.lean`
  (`wlPureK`, `orchMachinePureK`, `clusterShare Γ epsL` = auth-off `membersAt` + persistent `kvReadAu` for
  `AwaitCluster`, `storeOrchShare` = **`RunStore.spec`'s precondition** (∃ c Q E), `wlShareK`, `orchShareK cO d j`,
  `nodeArmK`, `nodeShareK sN cN d n`, `Deployment.nodeOf` = Go's `Node`). Specs (one per function) `MainReady`,
  `NodeMain`, `MainDeployment`, `Orchestrator`, `NodeDeployment`; drafts `RunCompactor`, `StoreNode`,
  `CompactorNode` (k8s/dist) and `AwaitCluster` (etcd/dist/client). **Form decided**: the compactor
  orchestrator's share `cO` and the client machines' `sN`/`cN` are spec PARAMETERS (K10/K11 shapes, S1), said
  in each docstring; the store orchestrator's is concrete (RunStore's pre), since RunStore.spec exists.
- `22c629ae9a` `NodeMain.wp_proof` (over `NodeCount`, `AddrCount`, `StoreNode.spec sN`, `CompactorNode.spec cN`
  as hypotheses; no axiom, no sorry). Pattern: `set_option hygiene false in local macro "ret_exit"` (a bare
  macro cannot see `HΦ`); post `True` closes with `iapply HΦ; all_goals itrivial`; after `wp_if_destruct` the
  new hypothesis is the accessible `Hif`, older ones `Hif✝`: `rename_i` names those; `word` fails in a big
  context (spec hypotheses): pure lemmas (`len_of`, `ne_nil_of`, `sum_nowrap`, `w1_ne_w0`) in a `[GooseExts]`-only section.
- Build record: `fklean1-check.sh` at `22c629ae9a` of `DispatchDefs`, `NodeMain`, Spec `MainReady`, `MainDeployment`,
  `Orchestrator`, `NodeDeployment`, `RunCompactor`, `AwaitCluster` (StoreNode/CompactorNode via NodeMain):
  **Build completed successfully (5541 jobs), exit 0**; log /shared/tmp/k12a/build-22c629ae9a.log.
- Next (in order): proofs of `MainReady` (over `AwaitCluster.spec`, `AddrCount`, `storeClients`, `RunStore.spec`,
  `RunCompactor.spec cO`, `ended`; `isClosedchanInit` from `context.isClosedchanInit_of_init; iPkgInit`, as
  RunStore.lean:667; `threadTok_level0` for `levelTok 0`; `client` pkg init by `iPkgInit`), `MainDeployment`
  (as etcd-dist's: `WellFormed.spec`, `Deployment.Endpoints.spec`; inline `d.Workload(j)`), `Orchestrator`
  (`storeObsOk` of `Observer{Ready: func(){}}`), `NodeDeployment` (inline `d.Node(n)` against `Deployment.nodeOf`).
  Then S5 (`AwaitCluster` proof: `newClient.spec`, a `kv.Get.spec` call as `putget/ClientCalls.lean`'s
  `wp_pgGet` with the read AU `kvReadAu`, `Close`, `time.Sleep`, the 60-try loop; `ConnectRetry` spec+proof).
- Q9 (source-level answer, not yet confirmed by a Lean `inferInstance`): `v3rpc.Assumptions` is a field of
  `etcdstart.Assumptions` (`Code/.../lib/etcdstart.lean`), itself `k8s.dist.Assumptions.import_etcdstart_Assumption`;
  `cache.v3.Assumptions` is a field of etcd-dist `client.Assumptions` (`import_client_Assumption`). Both are
  reached from `[k8s.dist.Assumptions]`: no binder to add. Confirm with
  `example [k8s.dist.Assumptions] : v3rpc.Assumptions := inferInstance` (and cache.v3) at S8.
- Host sync as before (lc.sh copies only uncommitted files).

Previous handoff (K12a-3):
- Done (fk-lean1): `933b0e88a8` `WellFormed`'s proof, sorry-free (`lc.sh -a`, kernel on, 0 errors):
  `storeOk_of` (Go's wrapping `+`/`*` harmless under the checks), `seenOk` (the `seen` map: members'
  addresses ++ checked, nodup; members' nodup from `etcd_dist.Deployment.WellFormed.addrs`), the nested
  address loop over the 2-element literal (`as` is a keyword: Iris name `Has`). Patterns that cost time:
  `wp_if_destruct` puts the decide's TRUE case first (not the `if`'s), so `wp_if_destruct <;> (try err_exit)`;
  `repeat' wp_if_destruct` re-splits repeated decides (close with `all_goals (try contradiction)`); `word` on
  a big context times out: state index facts as small lemmas (`idx_lt_of`, `idx_ge_of`, `idx2`).
- `6254dc2c02` gen-init for `k8s.dist` (`Init`, `InitLinked`, `PkgTable`; run on fk-lean1, `--check` ok,
  no axiom). Built: see below.
- Build record: `fklean1-check.sh ... k12a/2026-11-29` of the K12a modules (Spec `TopLevelRobustness`,
  `TopLevelWitness`, `WellFormed`, `DeploymentLit`, `NodeCount`, `AddrCount`, `Init`, `InitLinked`,
  `PkgTable`) at `6254dc2c02`: **Build completed successfully (5676 jobs), lake exit 0, 0 errors**
  (warnings only: deprecated `List.Sublist.cons₂` in the generated InitLinked); log
  /shared/tmp/k12a/build-6254dc2c02.log. fk-lean1 had 18 GB free after it.
- Next: S4 (dispatch specs, §3.2), from etcd-dist's `Spec/.../etcd/dist/client/{MainDeployment,
  Orchestrator,MainReady,NodeDeployment,NodeMain}.lean` and their proofs; the shares `orchShareK`/
  `nodeShareK` depend on the S1 start design (K10/K11 shapes): take them as parameters/abstract
  predicates in the drafts. Then S5, Q9, S1 design.
- Host worktree sync (lc.sh syncs only uncommitted files): push the branch to fk-lean1's bare repo and
  `git checkout -f --detach k12a/2026-11-29` in ~/eg/wt/k12a/2026-11-29 (not while a build runs there).

Previous handoff (K12a-2):
- Built (etc/lean-check.py -a on fk-lean1, 0 errors, at `c61886d2cb`): the Spec `TopLevelRobustness`
  (statement text unchanged; the only first-build error was TopLevelDefs' local binder `as`, a keyword,
  renamed `addrs`), `TopLevelDefs`, `TopLevelWitness` (premisesSat), `DeploymentDefs`, `WellFormed`'s
  spec, and new: `storeClients`/`NodeCount`/`AddrCount` specs and proofs (`distNodeCount`,
  `distAddrCount` in DeploymentDefs), `DeploymentLit.lean` (`wp_deploymentLit`; the struct literal is
  evaluated left to right, each `LiteralValue` takes a pure step first: bind the `LiteralValueV` form).
- Form decided: these specs take `[package_sem : dist.Assumptions]` as a section variable, not `∀ [..]`
  inside the triple, so that callee hypotheses (`etcd_dist.WellFormed.spec`, `AddrOk.spec`, which need
  `deployment.Assumptions`) elaborate (dist.Assumptions provides its imports' classes as instances).
- `Proof/.../k8s/dist/WellFormed.lean`: skeleton only (`sorry` after `wp_start`; callee hypotheses
  stated). Next: the proof, as etcd-dist's `deployment/WellFormed.lean` (`err_exit` macro, `addrsOk`
  invariant, `addr_call`); the loops are `slice.forRange` (`unfold slice.forRange`, as
  `server/ConfigOf.lean`); the address loop is nested over the 2-element `[][]string{StoreAddrs,
  CompAddrs}`. The `seen` invariant: `mp !! k = if k ∈ memberAddrs ++ checked then some true else none`,
  `checked` nodup, apart from memberAddrs, each addrOk and ≤ maxLen; memberAddrs nodup from the cluster's
  WellFormed (`Deployment.WellFormed.addrs` with `workloads = [] → nodes = []`). Go's wrapping `+`/`*` are
  harmless: `n ∈ [1, 2^31)` and the per-field bounds fix the true sums (checked by hand).
- `etc/gen-init.py`: `k8s.dist` added to ROOTS and PROGRAMS (`PkgTable.lean`), files NOT generated: run
  it on fk-lean1 (`PERENNIAL_DIR=~/eg/perennial-284d1037f`, full run for the PkgTable), there is no full
  local Perennial checkout at the pin (a copy of `Perennial/Code` alone gives wrong `[HasExt reflectExt]`).
- Then S4 (dispatch specs), S5 (`AwaitCluster`/`ConnectRetry`, from `putget/ClientCalls.lean`'s
  `KV_Get_dist`), Q9; S1 design.
- Builds: `/shared/tmp/fklean1-check.sh /shared/etcd-grove-k12a k12a/2026-11-29 <targets>`; edit loop
  `/shared/tmp/k12a/lc.sh -q -a <files>` (the host's imports are current for these modules).

Previous handoff (K12a-1):
- Done: `afffcc569c` the Go change (`StoreNode` returns when `NewStoreOnly` fails; retranslated with
  `etc/goose.py --project k8s-dist`; `go test -short` of `examples/k8s/dist` ok). Then the statement:
  `Spec/.../examples/k8s/dist/TopLevelRobustness.lean` (`k8s_robust_nocrash.spec`, header per the
  scw skill), `Proof/.../k8s/dist/TopLevelDefs.lean` (records, `deploymentLit`, `orchProg`,
  `nodeProg`, `machines`, `nodeCount`, `orchCount`), `TopLevelWitness.lean` (`premisesSat` at etcd-dist's
  witness cluster; `etc/premise-witness-baseline.txt` lists `Henv`, `HEnv`, `Hfips` as etcd-dist's),
  `DeploymentDefs.lean` (`deploymentRepr`, `Deployment.WellFormed`) and `Spec/.../k8s/dist/WellFormed.lean`.
- **Nothing of it is built yet.** The first build (targets `...k8s.dist.TopLevelWitness`,
  `Spec...k8s.dist.WellFormed`) waited on fk-lean1's machine lock and its local client was stopped; the
  remote waiter (`remote-check.sh` for `k12a/2026-11-29` at `a50a06459f`) may still run it when the lock
  frees: read the host log, or rerun the command below. Expect first-build errors to fix (names in the
  witness: `etcd_dist.mem_mapIdx_snd`, `start_state`, `initGlobal_init`; `deploymentLit`'s field types).
- `etc/premise-witness.py --check` and `etc/tier-check.py --check` pass (source-level).
- Hard stop: the statement goes to the user (via etcd-grove-03) and Upamanyu before more is built on it.
- Next, in order: `WellFormed`'s proof (S2: callees etcd-dist's `deployment.WellFormed`, `AddrOk`, and
  `AddrCount`/`NodeCount`/`storeClients` specs to write; the `seen` map loops as etcd-dist's `Addrs.lean`);
  `wp_deploymentLit` (`Proof/SliceLit.lean`, as etcd-dist's `DeploymentLit.lean`); gen-init entries for
  `k8s.dist` (S3); dispatch specs (S4); `AwaitCluster`/`ConnectRetry` (S5: the read of `dist/ready` needs a
  read spec of the `_dist` client: see `putget/ClientCalls.lean`'s `KV_Get_dist`); the S1 start design.
- Builds: `/shared/tmp/fklean1-check.sh /shared/etcd-grove-k12a k12a/2026-11-29 <targets>`; edit loop
  `/shared/tmp/k12a/lc.sh <lean-check args>` once a build has made the host's imports current.

## Coordinator note (etcd-grove-03, 2026-11-29, after K12a-7)

- **S1's remote design is revised by the K10/K11 scope** (`/shared/tmp/k10/SCOPE.md`, and `DESIGN-K11-0.md`): use **two `RemoteGS`, one per workload**, each hidden inside its workload's shares, with **no per-address budgets** (every budget unbounded), not "one `RemoteGS` with a per-address budget for `mapCtx_alloc`". Neither service needs a call count, and one `RemoteGS` would force a common slot type. So S1 does not need to generalize `mapCtx_alloc`, and no dispatch spec needs a `[RemoteGS]` binder.
- From K11-0 for the draft specs:
  - `RunCompactor.spec` and `CompactorNode`'s shared arm need `threadBound GF ≤ 2^30` (for `CallAll` and the wait group).
  - The compactor machine's share `cN` must carry `kvInv γr Γ.kv` (for the read-side law).
- K12a-7's suggestion (drop `AwaitCluster.spec`'s unused `kvReadAu`, and with it from `clusterShare`): accepted, to be done at S8. It only weakens what the spec asks.
- K12a phase status: everything that does not need K10/K11 is done. Remaining: S1 (start design, after K10-0/K11-0), S6 `StoreNode` (K10), S7 `CompactorNode`/`RunCompactor` (K11), S8 assembly.

### K12-NV (2026-11-29): the checks' non-vacuity, and FsInit (report only)

**Go run** (`examples/k8s/dist/nonvacuity_test.go`, `TestNonVacuity`, `DIST_NV=1`; test code only, plus the
`roleNV` dispatch line in `dist_test.go`'s `runProcess`). Real orchestrators (`MainDeployment`, the store's
history counted by an Observer); store API servers are `nvStoreNode` (StoreNode plus a log of each answer's
`RawOK`/`Compacted`). 3 members, no crash, network faults on (netns). Logs `/shared/tmp/k12nv/{full30,short30}.log`.

| sizes (30 seeds each) | porcupine/SharedModel | compacted check | compacted answers | Kubernetes' checker | RawOK false | CheckLog |
|---|---|---|---|---|---|---|
| full (4x200 + 2x20 watches, 20 compactor rounds) | 24800 ops, Ok every seed | 24800 answers | 516 (4-30/seed) | **0 of 30 seeds** | 0 | 3000 logs |
| short (3x30 + 1x5, 2 rounds) | 2805 ops, Ok every seed | 2805 answers | 28 | 10 of 30 seeds, 920 ops | 0 | 300 logs |

- Full sizes: every seed skips Kubernetes' checker for foreign revisions (152-2290 per seed) **and** a compacted
  error (and so a failed call: the compacted Lists' EOther are the only failed calls). It never runs.
- Short sizes: it runs exactly when the store finished before the compactor's writer wrote (foreign 0); 15 seeds
  skip for compacted+foreign, 5 for foreign alone.
- `RawOK` skip: 0 answers lost of 27,605; never the skip reason (removing it changes no observed run).

**FsInit** is *not* redundant today: `etcdFsSem = Fs.fsSemWithS etcdSQ (fun _ _ => True)`, and `fsSemWithS`
(`GooseLang/Ext/Fs/Premises.lean` (renamed 2026-12-05: `GooseLang/Ext/Fs/Assumptions.lean`)) sets no `initLocal`, so it keeps `ExtSemantics`'s default `True`
(Perennial `Lang.lean`); only `Fs.fs_semantics` has `initLocal := FsInit`. `NetExts.lean`'s header says so.

## Coordinator note (etcd-grove-03, 2026-11-29, after K10-8)

- **`etc/bounds-check.py --check` fails on `examples/etcd/dist/client`** (spec-thread 2 against a baseline of 0), introduced by K12a-7's `ConnectRetry`/`AwaitCluster` specs (`517f4f09dc`). Before landing, fix per `notes/bounds-plan.md`: take the owner's handle or `threadTok` instead of the bound, or add a justified `etc/bounds-allow.txt` entry. Don't raise the baseline without a reason.
- **Kubernetes' checker:** K12-NV found it runs in 0/30 seeds at TestDist's sizes. The user (2026-11-29) asked to drop it and use our own checker; a gap analysis (`/shared/tmp/k12/CHECKER-GAP.md`) is in progress. The program change (`TopLevelDefs.lean`) needs coordinator-E's re-review for Upamanyu.
- **K10-8** edited `nonvacuity_test.go`'s first log column, because `RawOK` is gone.

## For the proof (from the independent review of K12's trusted text, 2026-11-29)

- A deployment that passes etcd-dist's `deployment.WellFormed` but fails the k8s conditions (`dist.WellFormed`'s `StoreOk`/`CompactorOk`) leaves the members running alone: the orchestrators and client machines return at once (`MainDeployment`'s `ended("the deployment is not well formed")`, `NodeDeployment`'s early return). The statement claims that case too, so the proof must cover it: the members' arm alone, with the k8s machines' programs returning.
- The Spec file's header nits are applied (no DRAFT/status/plan text in the trusted file; the observer difference stated).

### K12a-8 (2026-11-29): D1, D3 of CHECKER-GAP.md; the bounds-check failure

- D1: `RunStore` without Kubernetes' checker (Go, tests, retranslation; `RunStore.wp_proof` without `wp_FailureFree`,
  `wp_NoForeign`, `wp_RealCheck`; `RunStoreLinked` by hand, as before; headers). `k8s_robust_nocrash.spec`'s Lean text unchanged.
  Ledger entry 2026-11-29 (`notes/specs-only/ledger.md`).
- D3: `k8s_dist.realCheck_of_shared` (`Proof/.../k8s/dist/Results.lean`, a new root): on a history the store's semantic
  model accepts (`IsLinearization (pMF g0 decOp)`), failure-free and foreign-free, `Seeded.RealCheck`'s triple with post
  `r ≠ Illegal`. Note: `CheckShared`'s spec says nothing of a non-`Illegal` verdict (porcupine's `Ok` is not proved sound),
  so the theorem's premise is the semantic model's acceptance (what lintest's run gives), not `CheckShared`'s answer.
  Axioms (`#print axioms`): the five of `realCheck`'s linked proof, all already in `etc/tcb-baseline.txt` and the
  single-process collection; none new.
- D2 (the wire without `Raw`) not done: awaits Upamanyu.
- Bounds: `etc/bounds-allow.txt` entry for `ConnectRetry`/`AwaitCluster` (`newClient`'s `threadBound ≤ 2^30`, passed on,
  as the other client-machine helpers); `etc/bounds-check.py --check` ok.

### (Done by K12a-9) K12a-8 handoff, 2026-11-29: D2, approved by Upamanyu (coordinator-E, #50 20:38Z)

D1, D3 and the bounds fix are committed (0c62193382; build of record below). D2 is not started. Its steps:
1. Ledger first (`notes/specs-only/ledger.md`): a new entry "D2: the store wire without `Raw`", decision "approved by
   Upamanyu via coordinator-E, 2026-11-29", superseding T1's entry ("carry every `Raw` shape exactly").
2. Go (`examples/k8s/dist/storecodec.go`): stop sending `Raw` (CHECKER-GAP.md §4: `encRaw`/`decRaw`, `encStatus`/
   `decStatus`/`encObject`/`decObject`/`encErr`/`decErr`/`encOptI64`/`errOtherWire`, the `rawNil*` tags, the nil
   guards only Raw needed; `compacted(raw)` stays on the API server); header comments; `TestStoreCodec`'s raw cases;
   `TestRawShapes*` (`rawshapes_test.go`) removed unless it still tests something (say which); `nonvacuity_test.go`'s
   RawLost column. `go vet`, `go test` (module `examples/k8s/dist`).
3. Retranslate (`etc/goose.py --project k8s-dist --perennial ~/eg/perennial-284d1037f` on fk-lean1; then
   `etc/gen-init.py`, `etc/gen-specs-pkginit.py` if the imports change; `--check` each).
4. Lean: `storeDoOk` (`RunStoreDefs.lean:~98`, `(k8setcd3S g0).ioOk (boxIn x) (boxOut so.Out')`) to the plain half
   (without `MDefs.lean:414-415`'s `rawOk`/`wrawOk` disjuncts: `GenInA`, `FloorOk`, the watch bounds). Exported text
   (a premise of `RunStore.spec`): record its exact before/after here for coordinator-E. Then `distS` and
   `RunStore.lean`'s uses of its `ioOk`. `realCheck_of_shared` takes `opsIoOk (k8setcd3S g0)` itself, unaffected.
5. `k8s_robust_nocrash.spec`'s header: panic list (no Raw mention left); Lean text unchanged.
6. One build of record of everything affected (`etc/importers.py --leaves --git 326008a793`), `etc/tier-check.py
   --check`, `etc/bounds-check.py --check`.

### K12a-9 (2026-11-29): D2, the store wire without `Raw`

Approved by Upamanyu via coordinator-E (#50, 20:38Z); ledger "2026-11-29 · D2" supersedes T1's.

1. Go (commit 775925c78c): `storecodec.go` sends the driver's `Output` without its `Raw` (the orchestrator's
   `StoreOut.Out.Raw` is the empty `Raw`); deleted: `encRaw`/`decRaw`, `encObject`/`decObject`, `encErr`/`decErr`,
   `encStatus`/`decStatus`, `encOptI64`/`decOptI64`, `errOtherWire`, the `raw*` tags (the encoder's typed-nil guards
   go with them); imports `errors`, `runtime`, `types` gone. `compacted(raw)` stays on the API server
   (`EncStoreOut`) with its typed-nil guards (it reads the store's real answer). Tests: `TestStoreCodec` checks 200
   random outputs (all fields, a non-empty `Raw`) decode to themselves without `Raw`, not `Compacted`, and an extended
   encoding is refused, plus the `Compacted` cases (now with the three typed nils, `false`); `rawshapes_test.go`
   (`TestRawShapesReal`/`Constructed`) deleted: it tested only the `Raw` round trip (its `driverEOther` check was a
   claim about which errors the wire did not carry, moot now); `TestNonVacuity` loses its RawLost column (node logs
   now one field, `Compacted`). `go vet`, `go test ./` pass (`/shared/tmp/k12a/gotest.log`).
2. Retranslated on fk-lean1 (`etc/goose.py --project k8s-dist --perennial ~/eg/perennial-284d1037f`), then
   `etc/gen-init.py` (dist `Init`, `InitLinked`, `PkgTable`) and `etc/gen-specs-pkginit.py` (the dist PkgInit);
   `--check` of all three clean.
3. Lean. `storeDoOk` (`RunStoreDefs.lean`, a premise of `RunStore.spec`: exported text), one conjunct of the
   triple's post changes. **Before:**
   ```
           (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut so.Out') ∗
   ```
   **After:**
   ```
           ⌜storeIoOk g0 x so.Out'⌝ ∗
   ```
   with the new definition (same file):
   ```
   def storeIoOk (g0 : HSt) (x : Input) (y : Output) : Prop :=
     (x.Kind' = W64 5 → y.Err' ≠ W64 4 ∧ ∀ n, parseRVD x.MinRV' = some n → uint.Z n < 2 ^ 63) ∧
       GenInA x ∧ FloorOk g0.st.rv x
   ```
   i.e. `k8setcd3S.ioOk`'s pure conjunct (`MDefs.lean:411-413`) at `i = boxIn x`, `o = boxOut so.Out'`, without
   its two separating conjuncts `(⌜x.Kind' = W64 5 ∨ plainOut y = otherL⌝ ∨ k8s_correctness.rawOk x y) ∗
   (⌜x.Kind' ≠ W64 5⌝ ∨ k8s_correctness.wrawOk g0.st.rv x y)` (`MDefs.lean:414-415`). The post asked of the API
   servers is weaker, so `RunStore.spec` is stronger. `storeIoOk_of_k8s` (`k8setcd3S.ioOk (boxIn x) (boxOut y) ⊢
   ⌜storeIoOk g0 x y⌝`) is there for K10 step 3. `k8setcd3S` itself (shared with `k8s_robust_single_process`) is
   unchanged. `RunStore.lean`: `distS`'s `ioOk` is now `⌜∃ x y, i = boxIn x ∧ o = boxOut y ∧ storeIoOk g0 x y ∧
   RevsBelow x y ∧ …⌝` (no `k8setcd3S.ioOk` half); `distS_opsIoOk_pure` and the apply closure's three exits follow.
   `RunStore.spec`'s own text, `RunStoreLinked.lean`, `StoreFire`'s `linUD` (still `k8setcd3S.ioOk`, which gives
   `storeIoOk`) unchanged; `realCheck_of_shared` takes `opsIoOk (k8setcd3S g0)` itself: unaffected.
4. `k8s_robust_nocrash.spec`: Lean text and docstring unchanged (D1 already left the panic list without any `Raw`
   or wire mention: porcupine on `SharedModel` and the compacted check; the compactor's `CheckLog`).
5. Build of record (fk-lean1, `fklean1-check.sh`, at 31a88382eb): the 19 leaves of `etc/importers.py --leaves --git
   206dd6c4a9` (`k8s.all.TopLevelRobustness`, `k8s.dist.{RunStoreLinked,Results,InitLinked,PkgTable,TopLevelWitness,
   MainDeployment,...}`, `k8s.etcd3.Results`, the SpecPlan PkgInit), "Build completed successfully (13285 jobs)"
   (`RunStore`, `Results`, `k8s.all.TopLevelRobustness` rebuilt), no new `sorry`; log
   `/shared/tmp/k12a/build-31a88382eb.log`. `etc/tier-check.py --check` ok (207 known); `etc/bounds-check.py --check`
   ok (383, baseline 383).

### START HERE (K12a-9 handoff, 2026-11-29): D2 done, awaiting coordinator-E's re-review of `storeDoOk`

D1, D2, D3 are committed on k12a/2026-11-29 (D2: 775925c78c Go, 31a88382eb Lean; build of record above). For
review: `storeDoOk`'s before/after (K12a-9 item 3) and the Go diff `git diff 206dd6c4a9 775925c78c --
examples/k8s/dist/storecodec.go` (the trusted program shrinks by about 280 lines). Next: whatever coordinator-E and
etcd-grove-03 decide (K10 step 3, `StoreCodec` ⇒ `storeDoOk`, now has no `Raw` to carry; `storeIoOk_of_k8s` turns
`Serve`'s `k8setcd3S.ioOk` into `storeIoOk`). Not merged with lean (still Perennial 284d1037f).

### K12b-1 (2026-11-30): K11 merged; S7 plan; the client arm

START HERE (next agent):
- **Merge**: K11 (`k11/2026-11-30` at f2429f5640) merged, `dc11d9354a`, no conflicts (STATUS.md by the merge driver;
  `status-history.md` 20158 lines, as K11's). Build of record of the merged leaves (`k8s.dist.{Results,RunStoreLinked,
  StoreDoOk,TopLevelWitness,InitLinked}`, `compactor.{DistLinked,Results}`, `k8s.all.TopLevelRobustness`,
  `k8s.etcd3.Results`) on fk-lean1: 13062 jobs, exit 0, `/shared/tmp/k12/build-merge.log`.
- **Done (S7 P1)**: `b89d908838` `dist/CompactorArms.lean` (defs): `cmpClient_of_new` — `isNewClient cl eps V ∗
  clientNoProxy cl ∗ membersAt eps Γ` (+ the client/etcdserverpb/context inits; `Γ.auth = false`) ⊢ `k8sClient
  (distEtcd eps V Γ) cl ∗ clientKvOk cl Γ.kv ∗ clientKvOkNR cl Γ.kv ∗ clientWatchOk cl Γ.kv`, over `distEtcd_laws.law`,
  `Watch_dist.spec`, `context.ErrAny.spec`, `errors.AsTarget EtcdError`; `distEtcd_kvSame` (`∀ x ∈ K.kvs, kvSame x
  Γ.kv`), `clientKvOk_of_NR`; `(distEtcd eps V Γ).eps = eps` is `rfl`. `lc.sh -a`: 0 errors, no sorry, no axiom.
  So the "riskiest" arm is composition of existing lemmas: it was not a risk.
- **The S7 plan** (pieces in order; each a commit at `lc.sh -a`):
  - P2 **`compSvc` and the codec wire** (DESIGN-K11-0 §4.1, the K11-3 item K11 did not do): `Wc : RWire GF Nat (List
    LogM)` (`RWire.ofValues`; `ovAt v o` = `v` an interface holding a `[]comp.Log` slice whose elements are
    `logAt`-modelled by `o`), `compSvc := reportSvc Wc (fun _ => True) (fun _ o => ⌜∀ l ∈ o, LogOk l⌝)`;
    `compactorCodec.spec` (`wireOk compSvc cd`) and its proof over `enc`'s `Int/I64/Bool/Str` and `Dec`'s specs, the
    pattern `etcd/dist/client/WriterWire.lean` (296 lines; `capped` for the 2^63 length bound). The biggest piece
    (~1 session): the nested `Samples` loop in `DecOut`, `logAt` per element.
  - P3 **`cN`/`cO`** (defs module `dist/CompactorShares.lean`, DESIGN §4.2): `cO addrsL := □ ∃ ρc, mapCtx ∗ [∗list] a ∈
    addrsL, svcAddr compSvc a` ∗ `⌜threadBound GF ≤ 2^30⌝`; `cN c addrsL epsL := □ (∃ ρc, mapCtx ∗ svcAddr compSvc
    addrsL[c])` ∗ `□` cluster facts (∃ Γ, `Γ.auth = false`, `Γ.kv.cmp`, `Γ.kv.cret = 0`, `membersAt epsL Γ`,
    `plainEndpoints epsL`, `kvInv γr Γ.kv`, `threadBound ≤ 2^30`) ∗ `(c = 0 → □ writerShare Γ.kv γw)` ∗ `(1 ≤ c → □ ∃ γ,
    cmpShare Γ.kv γ)` ∗ `(c = compactorMachines - 1 → □ [∗list] ep ∈ epsL, epOf ep Γ.kv True)`: `epOf` is persistent (`CompactorDefs.lean:294`), so the machine's boot (S8) claims each endpoint once from its own `regAuth ∅` (`epOf_alloc`, needs `epsL` `Nodup`: `WellFormed`'s members' addresses) and `cN` carries only the claims; every round's `NewShared` reuses them (`K.eps = epsL`).
  - P4 **`CompactorNode.wp_proof`** (proof tier; callees as hypotheses: `ConnectRetry.spec`, `Rotate.spec`,
    `WriterAt.spec`, `Sample.spec`, `NewOwn.spec`, `NewShared.spec`, `remote.Serve.spec`, `compactorCodec.spec`,
    `distEtcd_laws.law`, `Watch_dist.spec`, `ErrAny.spec`, `hAs`): per arm `cmpClient_of_new` after `ConnectRetry`
    (`membersAt_sub` + `mem_rotateL` for the rotated endpoints), the op as `reportOp` then `reportOp_svcOp`
    (`tok := levelTok 0 ∗` the arm's client facts); shared arm: the `clis` append loop, the `go`/`WaitGroup` as
    `CallAll`'s `tokJoinL` at `threadBound ≤ 2^30`.
  - P5 **`RunCompactor.wp_proof`** (callees `AwaitAccept`, `CallAll`, `remote.Report.spec`, `compactorCodec.spec`,
    `CheckLog.spec`, `itoa`, `ended`): `go Report` token-free (`wp_fork`, DESIGN §3), `CallAll`'s post per answered
    index gives `Q i o` and `ovAt`, the type assertion `outs[i].([]comp.Log)` from `ovAt`, `CheckLog` per element.
  - Then a `dist/CompactorLinked.lean` (S8) and `MainReady`/`NodeMain`'s `cN`/`cO` instantiated.
- Not started: P2-P5 (context budget). No spec text, axiom or trusted text changed.

### K12b-2 (2026-11-30): P2 mostly (the wire, the spec; the proof's DecOut left)

START HERE (next agent):
- **Done**: `8368f77588`, `1eae037458`: `dist/CompactorWire.lean` (defs): `compWire : RWire GF Nat (List LogM)`
  (named so because `Wc` is `CmpInv`'s), input `ivAt x i := ⌜x = interface.mkOk go.int #(W64 i)⌝`, bytes
  `encU64 (W64 i)`; output `ovAt v o := ∃ sl vs, ⌜v = mkOk []Log #sl ∧ (logsBytes o).length < 2^63⌝ ∗ sl ↦*□ vs ∗
  [∗list] x;m ∈ vs;o, logAt x m`, bytes `capped (logsBytes o)`; `compQ`, `compSvcG` (global, bytes only) /
  `compSvc` (machine), `svcAddr_compSvc` (`rfl`); `LogM.countable`; the pure lemmas: `logBytes_append_inj`,
  `logsBody_inj`, `logsBytes_dec`, and for the decoder `logBytesK`/`kmsBody`/`KOk`/`logsBytes_decK` (`DecOut`
  reads each log's count `k` from the wire: `KOk (k, l)` = `k < 0` (signed: the inner loop reads nothing) or
  `k = W64 l.samples.length`; the wire's count is non-negative, so the decoding is still the encoding).
  `Spec/.../k8s/dist/compactorCodec.lean`: `compactorCodec.spec := {{isPkgInit dist}} compactorCodec #()
  {{cd, wireOk compSvc cd}}` (section variables `reg : CompactorRegistry`, `dist.Assumptions`). Both `lc.sh -a`:
  0 errors.
- **The proof, not committed** (it has one `sorry`): `/shared/tmp/k12/compactorCodec.wip.lean` (copy to
  `Proof/.../k8s/dist/compactorCodec.lean`). EncIn, DecIn, **EncOut (both loops)** and the unknown-answer
  parts check; only **DecOut** is `sorry`. Plan for it, as `etcd_dist_client.writerCodec`'s DecOut: outer
  invariant `∃ i vs kms s r ok s0 dq0, i ↦ ∗ ls ↦ s ∗ s ↦* vs ∗ ownSliceCap ∗ □[∗list] logAt vs (kms.map
  Prod.snd) ∗ d ↦ {B' := s0, Ok' := ok} ∗ s0 ↦*{dq0} r ∗ ⌜ok → capped (logsBytes o) = encU64 n ++ kmsBody kms
  ++ r ∧ ∀ p ∈ kms, KOk p⌝`; inner (per log, `l` a fresh local `Log`): `∃ j samples ss r ok …, l ↦ lv ∗
  ⌜lv.Samples' = ss⌝ ∗ ss ↦* samples ∗ ownSliceCap ∗ ⌜ok → (wire = … ++ encU64 k ++ samplesBody samples ++ r) ∧
  (0 ≤ sint k → sint j ≤ sint k) ∧ j = W64 samples.length⌝`; at the inner exit `KOk (k, m)`; persist `ss`
  (`ownSlice_persist`) for `logAt`; the end by `logsBytes_decK`. In EncOut, `wp_auto` handled the `l` struct
  local's field loads; the inner range's index is again `i_ptr` (rename the outer Iris `i` first,
  `irename i => io`). Then `Link`: `compactorCodec.wp_proof` takes `Enc.{Int,Str,I64,Bool}`, `NewDec`,
  `Dec.{Int,Str,I64,Bool,Done}`.
- **Next**: finish DecOut (~150 lines), commit; then P3 (`dist/CompactorShares.lean`, `cN`/`cO` over
  `compSvcG`), P4, P5 as K12b-1's plan.
- Build of record (fk-lean1, committed head `1eae037458`): `compactorCodec` (spec), `CompactorWire`, `k8s.all.TopLevelRobustness`, `k8s.dist.Results`: 12954 jobs, exit 0, `/shared/tmp/k12/build-k12b2.log`. No spec text (existing), axiom or trusted text changed; `notes/STATUS.md` not updated (budget).

### K12b-3 (2026-11-30): P2 done; D3's restatement false (stop)

START HERE (next agent):
- **Done**: `b945a37d92`: `compactorCodec.wp_proof` complete, no `sorry` (DecOut: outer invariant over the logs
  decoded so far with the counts read, `kmsBody`/`KOk`, and `□ [∗list] logAt vs (kms.map Prod.snd)`; inner over a
  log's samples, `jj = W64 ss.length`, `0 ≤ sint k → sint jj ≤ sint k`; the inner loop's two exits share one
  continuation, generated twice, `ok' = true` and `= false`; the slice persisted before `ls`'s append; the end by
  `logsBytes_decK`). `dist/CompactorLinked.lean` (linking, new): `wp_compactorCodec` over `enc`'s Link;
  `#print axioms`: `promSrvMetrics` only (the dist package's existing one). Nothing imports it yet (S8 will).
- **D3 (task 1), a stop, nothing changed**: coordinator-E asked to restate `realCheck_of_shared` (`dist/Results.lean`)
  without `opsIoOk (k8setcd3S g0)`'s `rawOk`/`wrawOk`, so that it applies to the history `RunStore`'s proof
  linearizes. That statement is false. `realCheck` builds Kubernetes' checker's responses from the outputs' `Raw`
  (`examples/k8s/etcd3/realcheck.go:181` watch events `out.Raw.Events`, `:186` `Response{Object: out.Raw.Object,
  Err: out.Raw.Err}`), and since D2 the wire decodes every output with the empty `Raw`; so on a failure-free history
  with a Get of an existing key the checker sees `{nil, nil}`, `validateGet` answers false
  (`correctness/model.go:194`, `output.Err != nil || output.Object == nil`), porcupine finds no linearization:
  `Illegal`. A true statement must still say what the `Raw` fields hold (the raw premises, or an equivalent view),
  so it cannot apply to the deployment's decoded outputs. Before = after (the K12a-8 text). Options for the
  coordinator: (a) delete `realCheck_of_shared` (the docstring of D1/D3 then says Kubernetes' checker is no longer
  related to the dist history); (b) keep it as is, its docstring saying it is about a history whose outputs carry
  the raw responses (the single-process driver's), not the dist history. Recommendation: (a). Ledger:
  "2026-11-30 · D3".
- **Next**: P3 `dist/CompactorShares.lean` (`cN`/`cO` over `compSvcG`, K12b-1's plan), P4, P5, S8.
- Build of record (fk-lean1, head `b945a37d92`): `k8s.dist.CompactorLinked`, `k8s.dist.Results`,
  `k8s.all.TopLevelRobustness`: 12982 jobs, exit 0, `/shared/tmp/k12/build-k12b3.log`. No spec text, axiom or trusted
  text changed. STATUS entry added (oldest moved; status-history 20160 → 20161 lines).

### K12b-4 (2026-11-30): D3 (a) done; P3 done; P4 not started (context budget)

START HERE (next agent):
- **D3 (a)** (decided by etcd-grove-03, 2026-11-30), `4fc8f602ea`: deleted `dist/Results.lean` (`realCheck_of_shared`,
  its only content), `StoreCheck.lean`'s `storeLin_real`, `vals_histOf_box`, `filterMap_range_getElem?`, and
  `dist/NoForeignErase.lean` (722 lines: `noForeign_erase`, `PRun`/`pRun_run`, `FailureFreeL`, and K8-1..K8-3's
  `seedAt`/`runOk_seedShared`, which nothing used). Kept: `storeLin_shared` (RunStore's), etcd3's `NoForeignDefs`/
  `Seeded.NoForeign` (etcd3's own). Comments citing it reworded in `Spec/.../dist/TopLevelRobustness.lean`,
  `Spec/.../dist/RunStore.lean`, `RunStoreLinked.lean` (comments only, no statement changed); ledger D3 decided;
  `k8s-dist-k8-scope.md` K8-8 row. The dist package has no `Results.lean` now (as before K12a-8).
- **P3**, `9b7898ceef`: `dist/CompactorShares.lean` (defs), `cO addrsL` / `cN c addrsL epsL`, both `□`, persistent.
  Forms decided: the net and remote ghost names are existentials inside the shares (`∃ (π : NetProtoGS) (ρ :
  RemoteGS)`): `cN`/`cO`'s types are fixed outside the specs' `∀ [NetProtoGS]`, so the share chooses them and the
  proofs take `Serve.spec`/`Report.spec`/`ConnectRetry.spec`/`cmpClient_of_new` at that `π`, `ρ` (the spec's own
  `NetProtoGS` stays unused). `cO` adds `∀ a ∈ addrsL, ρ.bud a = none` (Report every round: `budUnit` = `True`).
  `cN` has no `mapCtx` (`Serve` does not take it); its kv facts: `Γ.auth = false`, `Γ.kv.cmp`, `Γ.kv.cret = 0`,
  `plainEndpoints epsL`, `membersAt epsL Γ`, `kvInv γr Γ.kv`, `threadBound ≤ 2^30`; arm shares under `c = 0` /
  `1 ≤ c` / `c = compactorMachines - 1`. Not in `cN` (add if P4 needs): `Nonempty (WEnv GF)` (`ConnectRetry`'s
  `V`), which a hypothesis of the proof can give as `RunStore.spec` does.
- **P4 notes** (not started): the shared arm's goroutines get their tokens from the `go` itself (Perennial
  `Lifting.wp_fork_tok`: a fresh `threadTok` per fork, back at exit; `threadTok_level0` gives `levelTok 0` for
  `NewShared`/`Sample`), with `sync/WaitGroupTokJoinL.lean`'s `wp_fork`/`start_threadTok` for the `WaitGroup`;
  `ls[i]` per goroutine is a disjoint slice cell. `NewOwn` takes no `levelTok`; `NewShared`/`Sample`/`WriterAt` thread
  it. The CompactorNode spec gives `threadTok`: split with `threadTok_level0` for `ConnectRetry`'s `levelTok 0`.
  Serve's `tok sys` := `levelTok 0 ∗` the arm's client facts (persistent ones can be in `svcOp`'s closure).
- Build of record (fk-lean1, head `9b7898ceef`): `k8s.dist.{CompactorShares,CompactorLinked,RunStoreLinked,
  TopLevelWitness,InitLinked}`, `k8s.all.TopLevelRobustness`: 13086 jobs, exit 0, `/shared/tmp/k12/build-k12b4.log`
  (D3's alone: 13017 jobs, `/shared/tmp/k12/build-k12b4-d3.log`). No axiom, `sorry`, trusted text or spec premise
  changed. STATUS entry added (oldest moved; status-history 20161 → 20162 lines).
- **Next**: P4 `CompactorNode.wp_proof` (shared arm first), P5 `RunCompactor.wp_proof`, S8.

### K12b-5 (2026-11-30): P4 started, not committed (context budget)

START HERE (next agent):
- **WIP** (one theorem, `sorry` in the writer and own arms and after the shared arm's first loop):
  `/shared/tmp/k12/CompactorNode.wip.lean` → copy to `Proof/.../k8s/dist/CompactorNode.lean` (proof tier; imports the
  callee specs, `CompactorShares`, `Perennial.Proof.sync.{Results,Link}`, `client/v3/InvKVConn` for `wp_fork_level0`).
  `CompactorNode.wp_proof` takes `hV : Nonempty (WEnv GF)`, `wp_ConnectRetry`/`wp_Watch` `∀ [π]`, `wp_Serve` `∀ [π] [ρ]`
  (`I := Nat`, `O := List LogM`), `Rotate`, `WriterAt`, `Sample`, `NewOwn`, `NewShared`, `compactorCodec`, `distEtcd_laws.law`,
  `ErrAny`, `hAs`, and proves `CompactorNode.spec (cN …)`. Checks (lc.sh) up to: `cN` opened at its `π ρ Γ γr`,
  `threadTok_level0`, the switch (`Servers = 3`, `SharedServers = 2`, `hc4 : sint.Z c = compactorMachines - 1`), the
  `clis` loop's invariant (`□ [∗list]` of `cmpClient_of_new`'s four facts, `levelTok 0`, `clL.length = sint.nat k ≤ 2`) and
  its body through `ConnectRetry`, `cmpClient_of_new`, `wp_slice_literal (t := PointerType Client.ty)`, `wp_slice_append`.
  **Stuck at** `wp_for_post` right after `wp_slice_append` (the goal is `forPostcondition … executeVal`; `wp_for_post`
  fails with "executeVal is not a GooseLang WP"): try `iapply wp_for_post_do` by hand and look at the goal (the store
  `clis := ns` may already be done; then `wp_pures`/`wp_auto` on the post's `i++`).
- **Form decided (no spec text changed)**: the shared arm's wait group by **`sync.join`** (`WaitGroupJoin`: `Add` with
  `num_added < 2^31-1`, here ≤ 2) and **`wp_fork_level0`**, as `etcd3/NewCompactor.lean` — not `tokJoinL`: its `start`/`wp_fork`
  stashes the goroutine's `levelTok 0` in the invariant until `Done`, so the goroutine could not call `NewShared`/`Sample`
  (both need `levelTok 0`). The goroutine's `Done` resource: `∃ v m, ls[i] ↦ v ∗ logAt v m ∗ ⌜LogOk m⌝`; after `Wait`,
  gather the cells, `ownSlice_persist` for `compWire.ovAt`. `tok sys := levelTok 0` for `Serve` (persistent client facts in
  `svcOp`'s closure). `writerShare`/`cmpShare`/`epOf` are persistent (in `cN`'s `□`), so each op call reuses them.
- Next: finish the shared arm, then writer (`WriterAt` with `clientKvOkNR`, `writerShare`; `cwP <+: WriteKeyShared`),
  own (`Rotate`, `membersAt_sub`/`mem_rotateL`, `NewOwn` then `Sample`), `Serve` per arm; P5; S8.
- No commit of proof, no build (nothing new to build). No spec, axiom or trusted text changed.

### K12b-6 (2026-11-30): shared arm's loops proved; stopped at a spec gap (`compWire.ovAt`'s byte bound)

START HERE (next agent):
- **WIP** `/shared/tmp/k12/CompactorNode.wip.lean` (copy to `Proof/.../k8s/dist/CompactorNode.lean`; 3 `sorry`s, checks
  with `lc.sh -a`, 0 errors). Proved: the `clis` loop (the old `wp_for_post` stop went away: `wp_for_post` works, the only
  error was `simpa using Hif` → `have := Hif; word`), `compactorCodec`, `Serve` (`svcAddr` by `svcAddr_compSvc`, `svcOp` by
  `reportOp_svcOp`, `tok sys := levelTok 0`), and in the op: `make2`, the two cells (`ownSlice_split_all (W64 1)`: goroutine `j`
  owns `slice.slice ls Log (W64 j) (W64 (j+1)) ↦* [zero]`, `sliceIndexRef_slice0` turns its store into index 0 of the
  sub-slice), the wait group (`sync.join`, `ownAdder` normalised to `[∗list] j ∈ range k, cellRes ls j`), the goroutine
  loop with `wp_fork_level0`, `NewShared` (eps: `rw [show (distEtcd …).eps = epsL from rfl]`), `Sample`, the store, `Done`.
- **Left in the shared arm** (the `sorry` after the goroutine loop): `Wait` (`sync.join.WaitGroup.wp_Wait _ n wg_ptr`, k = 2),
  `range 2 = [0,1]`, recombine the cells (`(ownSlice_split_all (W64 1) ls _ [v0,v1] _).2`, `ls.len = W64 2`), `ownSlice_persist`,
  return; `HΦr` needs `compWire.ovAt v [m0,m1]` and `compQ`.
- **STOP (spec gap, needs a decision)**: `compWire.ovAt` requires `(logsBytes o).length < 2^63`, and nothing gives it:
  `Sample.spec`'s post is `logAt v m ∗ ⌜LogOk m⌝`; `LogOk` bounds neither `m.samples.length` (only `< 2^63` from the slice,
  and `logBytes` has 8 bytes per sample) nor `m.value` when `hasKey = false`. The Go code does bound both (`samples` iterations;
  `Value` is `""` unless `HasKey`, then `fmtInt`). Same gap in the own arm. Recommendation: strengthen `Sample.spec`'s post
  (stronger post on an internal spec, its proof in `compactor/Sample.lean` to redo) with `m.samples.length = samples ∧
  (m.hasKey = false → m.value = "")` (or directly `(logBytes m).length < 2^60`), plus a pure lemma bounding `logsBytes` of two
  such logs; or move the bound out of `ovAt` (wire text: decide with the coordinator).
- Then: writer arm, own arm (unchanged plan from K12b-5), build of record, STATUS entry.

### K12b-7 (2026-11-30): `Sample`'s post strengthened (committed); shared arm finished in the WIP; writer arm started

START HERE (next agent):
- **Committed** (`85d67aa176`): `Sample.spec`'s post was `∃ m, logAt v m ∗ ⌜LogOk m⌝`, is now `⌜LogOk m ∧ LogShape m⌝`,
  `LogShape m := m.samples.length = 10 ∧ (m.hasKey = false → m.value = [])` (`compactor/LogDefs.lean`; decided by
  etcd-grove-03; ledger entry). `Sample`'s proof re-done (loop invariant keeps `ss.length = sint.Z i ≤ 10`). Pure lemmas
  in `dist/CompactorWire.lean`: `logBytes_length_le` (≤ 189), `logsBytes_length_le`, `logsBytes_length_lt` (`< 2^63` for
  fewer than `2^50` logs). `compWire`/`ovAt` unchanged. All three files check with `lc.sh -a`. No build of record yet.
- **WIP** `/shared/tmp/k12/CompactorNode.wip.lean` (target `Proof/.../k8s/dist/CompactorNode.lean`; NOT in the
  worktree, but `lc.sh` had synced a copy to fk-lean1's worktree: copy the WIP back before checking). The **shared arm
  is proved** (no sorry): `Wait` (`sync.join.WaitGroup.wp_Wait _ n wg_ptr`, its `▷` already stripped), cells recombined
  with `ownSlice_split_all (W64 1) ls DFrac.discard [v0,v1]`, `HΦr` with `logsBytes_length_lt`. Change: `cellRes` now
  holds the cell **persistently** (`↦*□`, `LogOk ∧ LogShape`): the goroutine does `imod ownSlice_persist` after its
  store (inside a WP), because the op's final goal `Φr #v` admits no `|==>`.
- **Writer arm**: written up to after `WriterAt` (ConnectRetry, `cmpClient_of_new`, `Hw $$ %hc0`, `simp only
  [dist.writerAttempt]`, codec, `Serve`, `reportOp_svcOp`); left: the empty `[]comp.Log{}` literal and `HΦr` with `o = []`
  (`ovAt`: `logsBytes [] = 8 bytes`, `bigSepL2_nil`; `compQ` trivial). **Blocker** in the helper `cwP_writeKeyShared :
  cwP <+: go!"/k8sdist-compactor/w"`: `cwP` is a `String` coerced by `stringToGoString`, and `String.toUTF8` has no
  exposed body (module system), so `decide`/`rfl` fail; `simp [stringToGoString]` leaves
  `List.map (·.toBitVec) "/k8sdist-compactor/".toByteArray.toList ++ [119#8] = [...]`. Options: find a core simp
  lemma/simproc evaluating `String.toByteArray` of a literal; or restate `cwP` as `go!"/k8sdist-compactor/"` in
  `CmpInv.lean` (a definition change of an internal predicate's parameter: check `CmpInv` still builds; ask if it reaches
  an exported statement).
- **Own arm**: still `sorry` (plan unchanged: `Rotate` with `rotateL`, ConnectRetry, NewOwn, `Sample`, a one-element
  literal; `logsBytes_length_lt` with one log).
- Then: commit `CompactorNode.lean` when sorry-free with `-a`; build of record (`etc/importers.py --leaves`, incl.
  `k8s.all.TopLevelRobustness`); STATUS entry.

### K12b-8 (2026-11-30): `CompactorNode.wp_proof` (S7 P4) done, sorry-free (`7bb34e43ce`)

START HERE (next agent):
- **Committed** `7bb34e43ce`: `dist/CompactorNode.lean` (proof tier; not linked: S8 passes its callees). All three arms:
  writer (`WriterAt`, then `wp_slice_literal` for `[]comp.Log{}`, `ovAt` at `o = []`), own compactor (`Rotate`,
  `ConnectRetry` over `rotateL epsL c`, `membersAt_rotateL` (local lemma), `cmpClient_of_new`, `NewOwn`, `Sample`, a
  one-element literal), shared (K12b-7's). Checks with `lc.sh -a` (kernel included).
- **`cwP`** (`CmpInv`) is now `go!"/k8sdist-compactor/"` (option B, decided by etcd-grove-03): `importers.py --uses cwP`
  reaches only `CmpInv`, `Spec/.../compactor/WriterAt.lean` (K11's internal spec), its proof and `CompactorNode`; no
  TopLevel, axiom or trusted text. `cwP_writeKeyShared` is `rfl`. WriterAt spec/proof re-checked.
- **`cN`** (`CompactorShares`) gains `epsL.length < 2 ^ 32` (last conjunct of its pure part): `Rotate.spec` needs
  `c + len(eps) ≤ 2^63`, and `eps ↦*□ epsL` gives no bound (Perennial's `ownSlice_string_length_lt_maxAddr` needs full
  ownership). No constructor of `cN` exists yet; the start proof discharges it from `members.length ≤ maxMembers` (1000).
- **Build of record**: fk-lean1, `CompactorNode`, `compactor.DistLinked`, `k8s.all.TopLevelRobustness` at `7bb34e43ce`:
  exit 0 (log `/home/ubuntu/eg/logs/k12a_2026-11-29-20261130-041519.log`; local copy `/shared/tmp/k12/build-k12b8.log`).
- **Next**: P5 `RunCompactor.wp_proof` (not started), then S8 (link `CompactorNode`/`RunCompactor` with
  `DistLinked`'s `wp_*`, construct `cN`/`cO` in the start proof).

### K12b-9 plan (2026-11-30): S7 P5 `RunCompactor.wp_proof`

Proof tier, `dist/RunCompactor.lean`; callees as hypotheses: `AwaitAccept`, `CallAll`, `Report` (`∀ [π] [ρ]`, at
`I := Nat`, `O := List LogM`), `compactorCodec`, `CheckLog`, `itoa`, `ended`. `cO` opened at its `π`, `ρ`.
Steps, riskiest first:
1. **What an answer gives** (the risk): `Report` at `compSvc` (`svcAddr_compSvc`; `budUnit` = `True` by `ρ.bud a =
   none`; `unkAns` = `False` for a report), `Φ := compQ`: an answered `v` has `compWire.ovAt v o` (`ovRcv` = `ovAt`) and
   `∀ l ∈ o, LogOk l`: the type assertion `.([]comp.Log)` succeeds (`v = mkOk (SliceType Log) sl`) and each element
   `vs[j]` has `logAt vs[j] o[j]` (`bigSepL2` lookup), so `CheckLog` applies. If `ovRcv` is not `ovAt` by `rfl`: stop.
2. The `CallAll` closure (`reportAll`'s proof as the model), `P c` := `True` (all facts persistent), `Q c v ok` :=
   Report's post at `Φ := compQ (c+1)`; `addrs[1:]` by `ownSlice_slice`, `ins` by the append loop (`xs[c] = mkOk int (c+1)`).
3. The results loop (`slice.forRange` → index loop, `pure_wp_slice_for_range`), cells of `outs`/`oks` consumed per index
   (`remoteWriters`' pattern); inner loop over `sl ↦*□ vs` (`wp_load_slice_index`).
4. The round loop: invariant `levelTok 0` and the counters; the writer's `go Report(addrs[0], 0, …)` by Lifting's
   token-free `wp_fork` (Report needs no token; its post discarded).
5. Prologue/epilogue: length check, `AwaitAccept` (`svcAddr` is `addrProto`), `ready`, `ended`/`itoa`/`max`.
No spec text change expected (`RunCompactor.spec` as drafted).

### K12b-9 (2026-11-30): `RunCompactor.wp_proof` (S7 P5) done, sorry-free (`668d1447b9`)

START HERE (next agent):
- **Committed** `668d1447b9`: `dist/RunCompactor.lean` (proof tier; not linked: S8 passes its callees). Hypotheses:
  `AwaitAccept`, `CallAll`, `Report` (`∀ [NetProtoGS] [RemoteGS]`, `I := Nat`, `O := List LogM`), `compactorCodec`,
  `CheckLog`, `ended`, `itoa`; proves `RunCompactor.spec (cO …)`. The plan's step 1 (the risk) held as planned: `cO`
  opened at its `π`, `ρ`; `reportPre` gives `Report`'s `svcAddr compSvc` (`svcAddr_compSvc`), `upd` at `compQ` and
  `budUnit` (`budUnit_none`, from `ρ.bud a = none`); `reportSvc`'s `unkAns` is `False`; an answer is `ansLogs v` (the
  unfolded `compWire.ovAt` with `LogOk`, without the byte bound), so the type assertion reduces and each element's
  `logAt` comes by `bigSepL2_lookup`. Writer's call: Lifting's token-free `wp_fork`. `max` by `bufio.wp_max_int`
  (imports `Proof/bufio/Base.lean`, a defs module; no API list for bufio). `resCell` = `CallAll`'s per-index cells.
- **Notes for S8**: the shadowed loop variables (`for i := range` allocates its own `i`) are taken by
  `rename_i` + `irename i => …` twice (`Server__register.lean`'s pattern); `compWire.ovAt`/`compQ` do not unify with
  their bodies under `iexact` (use `compQ_eq` (`rfl`) or the unfolded `ansLogs`).
- **Forms decided**: none on spec text (`RunCompactor.spec` unchanged). Internal defs/lemmas in the proof file:
  `svcAddr_list_proto`, `budUnit_none`, `reportPre`, `ansLogs`, `compQ_eq`, `resCell`, `compSvc_ivAt`.
- **Build of record**: fk-lean1, head `668d1447b9`, targets `k8s.dist.RunCompactor` (`importers.py --leaves`: itself)
  and `k8s.all.TopLevelRobustness`: 12984 jobs, exit 0 (log `/home/ubuntu/eg/logs/k12a_2026-11-29-20261130-080412.log`;
  local copy `/shared/tmp/k12/build-k12b9.log`). No axiom, `sorry`, trusted text or exported premise changed.
- **Next**: S8 (`dist/CompactorLinked.lean`: link `CompactorNode`/`RunCompactor` with `DistLinked`'s `wp_*`; construct
  `cN`/`cO` in the start proof).

### K12b-10 plan (2026-11-30): S6 `StoreNode.wp_proof`

Riskiest first. (a) **The far op** `storeOp_svcOp`: `svcOp (storeSvc (storeUpdD γ γl γp g0 factsOf (srvAnsOk c g0))) a
(fun _ => threadTok-part) op` from `k8s_etcd3.Serve.spec` (at the machine's `c := storeCfgK kc cl K mt lt γh`), the
storeUpdD branches turned into `Serve`'s atomic update over `kStateD` by PendD's firing lemmas (commit: `linAUD`;
landing: `pendTokD`; no commit: read at the far side), the answer `o := SOut.ofOut y b` (`b` from `Serve`'s `∃ b,
rawCompOk x y.Raw' b` and `compacted.spec`/`wp_compacted` for `ovAt`'s triple), `srvAnsOk_of_serve` for the commit
branch and `factsOf x o := ∃ oc, srvAnsOk c g0 x oc o` for the others (`Hunk` = `srvAnsOk_unk`). (b) **The share
`sN w a addrsL epsL`** (defs module `StoreShares.lean`, as `CompactorShares`): `□ ∃ π ρ Γ γ γl γp g0 γs γsh σ₀ okS l0
γh c0`, the cluster facts (`Γ.auth = false`, `plainEndpoints epsL`, `membersAt epsL Γ`, `kvInv`-style KV facts), the
store's persistent pieces `kInvD γ c0 g0 γs γsh σ₀` (its `σ₀.rev + receiptBound GF ≤ 2^61` is inside `kInvD`, so sN
carries the allocated invariant; S8's start proof allocates it, discharging the bound from adequacy's `receiptBound GF
≤ 2^48` and `σ₀.rev < 2^61 - 2^48`), `kvPfxHP Γ.kv regP γs okS γsh σ₀`, `monoListLbOwn γsh l0`, `pendCtxD γ γl γp g0`,
`mapCtx`, and `∀ c, c % apiservers = a → svcAddr (storeSvc (storeUpdD …)) addrsL[c]` with `ρ.bud = none`; the
threadBound and `uint.nat g0.st.rv ≤ g0.hist.length` pure facts. (b') **Many machines, one invariant**: each machine
`a` has its own `c` (`kc`, `cl`, `K` with `Rotate(eps, a)`, `mt`, `lt`), but `kInvD` (owning lintest's and the store's
histories) is one invariant, and `storeDoOk` names one `c`: neither depends on those fields (`cfgWith`, checked).
(c) `StoreNode.wp_proof` over callee specs: `newKubeClient` (`kubernetes.New` loop, `Rotate`), `NewStoreOnly`,
`StoreCodec`, `storeClients`, `remote.Serve` at `storeSvc` with `wp_fork_level0` per goroutine, `holdForever`.

### K12b-10 (2026-11-30): STOP at (a): the far op cannot meet `Serve.spec`'s input premise

START HERE (next agent):
- **Committed**: `StoreShares.lean` (defs tier): `cfgWith c kc cl K mt lt`, `storeCfgK_with` (`rfl`), `KOkD_cfgWith`,
  `kInvD_cfgWith`, `cachedObjOk_cfgWith`, `kInOk_cfgWith`, `srvAnsOk_cfgWith`: plan (b') holds, `lc.sh -a` 0 errors.
- **Finding (design step false as defined; hard stop)**: `Serve.spec`'s precondition has `kInOk c g0.st.rv (boxIn x)`
  (`GenInA x ∧ FloorOk g0.st.rv x` and `cachedIn c x`), but nothing the far op receives carries it: `svcOp` gives
  `tok sys ∗ S.ivAt x i ∗ S.upd i Φ ∗ budUnit a`; `storeSvc.ivAt` is the value equality only, and `storeUpdD` is
  `pendCtxD` and its three branches. The client has the facts (`storeDoOk`'s precondition) and drops them
  (`StoreDoOk.lean`, `storeDoOk_of_Do`: `iintro %Φ' ⟨%hg, -, Htt⟩ HAU`). So `storeOp_svcOp` is unprovable over
  today's `storeUpdD`.
- **Options**: (A, recommended) `storeUpdD` takes a persistent input-facts parameter `inOk : Input → IProp GF` and gains
  the conjunct `inOk i` (instantiated `fun i => kInOk c g0.st.rv (boxIn i)` at the orchestrator's `c`; `kInOk_cfgWith`
  moves it to a machine's `c`); `storeUpdD_read` and `pendD_choice` take `inOk i`; `storeDoOk_of_Do`/
  `storeDoOk_of_StoreCodec` keep the facts (`⌜GenInA x ∧ FloorOk g0.st.rv x⌝ ∗ cachedIn c x` is `kInOk` at `boxIn x`)
  and pass them. Internal defs and proofs only (PendD, StoreDoOk, K10's); no text of `storeDoOk`, `RunStore.spec`,
  `Serve.spec` or any exported/top-level statement changes. (B) put the facts in `storeSvc.ivAt`: impossible, the
  server's `DecIn` must produce `ivAt` from bytes (`wireOk`). (C) drop `kInOk` from `Serve.spec`: an exported premise
  and needed by its proof: no.
- Other far-op checks done: `remote.Serve` is serial per address (`serveConn` in the accept loop), so `tok sys :=
  threadTok` per goroutine works, the goroutines' tokens from `wp_fork_level0` (CompactorNode's pattern); `ovAt`'s
  `compacted` triple comes from `wp_compacted` with `Serve`'s `rawCompOk` (needs `rawComp` persistent: check).
- **Next** (on (A)): change `storeUpdD` and its two lemmas, re-check `PendD.lean`, `StoreDoOk.lean` (and importers:
  `etc/importers.py --uses storeUpdD`), then (a) `storeOp_svcOp` in a new proof-adjacent defs file, then `sN`, then
  `StoreNode.wp_proof`. No spec text change, axiom, `sorry` or trusted text so far; `StoreNode.spec` unchanged.

### K12b-11 (2026-11-30): option (A) done; the far op's pieces proved (`StoreFar.lean`); stopped at the context budget

START HERE (next agent):
- **Committed** (branch `k12a/2026-11-29`): `5365ceec15` option (A) (decided by etcd-grove-03): `storeUpdD` takes
  `inOk : Input → IProp GF` with the conjunct `□ inOk i`; `storeUpdD_read`/`pendD_choice` take `□ inOk i`;
  `storeDoOk_of_Do` keeps `cachedIn c x` and builds `storeInOk c g0 x := kInOk c g0.st.rv (boxIn x)`
  (`storeInOk_intro`). `19838639cb` `dist/StoreFar.lean` (defs tier): `pMF_step_dec`, `pendDN_drvED`,
  `storeUpdD_au` (all three branches turned into `Serve`'s linearization point over `kStateD` at `drvED`; landing
  and no-commit outputs go through `Hf : srvOk i oc o ⊢ factsOf i o`), `storeServe_ans` (`Serve`'s post gives
  `storeSvc.ovAt (mkOk Output #y) (SOut.ofOut y b)`, the `compacted` triple from `compacted.spec`, and
  `srvAnsOk`), `serveOk γ sp c g0` (`Serve.spec`'s per-input triple, persistent), and **`storeServe_op`**:
  `{{ threadTok ∗ storeUpdD … (fun x o => ∃ oc, srvAnsOk c g0 x oc o) (storeInOk c g0) (srvAnsOk c g0) x Φ }}
  Serve(sp, x) {{ y, RET #y; threadTok ∗ ∃ o, (storeSvc upd).ovAt (mkOk Output #y) o ∗ Φ o }}`, given
  `serveOk γ sp (cfgWith c kc cl K mt lt) g0` (the machine's config) and `isPkgInit dist`. `PendD.lean` gains
  `pendD_fire_read` (L2 on the invariant). `storeInOk` moved from `StoreDoOk` to `StoreFar` (StoreDoOk imports it).
- **Exported text**: `git diff 87f783abcc HEAD -- Spec Proof/.../dist/RunStoreDefs.lean Proof/.../k8s/all` is empty;
  only `PendD`, `StoreDoOk`, `StoreFar` changed. No axiom, `sorry`, trusted text or premise of an exported spec.
- **Builds**: fk-lean1, `RunStoreLinked StoreDoOk StoreFar StoreShares all.TopLevelRobustness` (12993 jobs, exit 0).
- **Next**: (a) is done but for the closure: in `StoreNode.wp_proof`, `svcOp` of the closure `op` is
  `wp_auto` through `in.(Input)` (`ivAt` gives `x = mkOk Input #i`) and `Convert Output any`, then
  `storeServe_op` (tok sys := `threadTok`; the `budUnit` dropped; `factsOf := fun x o => ∃ oc, srvAnsOk c g0 x oc o`,
  so `Hunk` = `srvAnsOk_unk`, `Hsrv` = id). Then (b) `sN` in `StoreShares.lean` (plan (b): its store pieces now
  include what `serveOk` needs from `Serve.spec`: `kvPfxHP`, `kInvD`, `monoListLbOwn`, `pendCtxD`, the feature
  gates per machine), then (c) `StoreNode.wp_proof` (WIP under /shared/tmp/k12/; commit only sorry-free).

### K12b-12 (2026-11-30): `sN` defined; `kubernetes.New`'s post strengthened; `StoreNode.wp_proof` not started (context budget)

START HERE (next agent):
- **Committed** (branch `k12a/2026-11-29`): `5deacbbc44` `dist/StoreNodeShares.lean` (defs tier, new module: `sN` needs
  `storeInOk` from `StoreFar`, which imports `StoreShares`): `storeSvcAt γ γl γp g0 c0` (= `storeSvc (storeUpdD … (fun x o =>
  ∃ oc, srvAnsOk c0 g0 x oc o) (storeInOk c0 g0) (srvAnsOk c0 g0))`) and **`sN w a addrsL epsL`** = `□ ∃ π ρ Γ γ γl γp g0 kc0
  cl0 K0 mt0 lt0 γh γs γsh σ₀ l0`, `⌜Γ.auth = false ∧ plainEndpoints epsL ∧ threadBound GF ≤ 2^30-1 ∧ uint.nat g0.st.rv ≤
  g0.hist.length⌝ ∗ membersAt epsL Γ ∗ kInvD γ (storeCfgK kc0 cl0 K0 mt0 lt0 γh) g0 γs γsh σ₀ ∗ kvPfxHP Γ.kv regP γs (fun _ =>
  True) γsh σ₀ ∗ monoListLbOwn γsh l0 ∗ ∀ c ad, ⌜c % sint.nat w.apiservers = sint.nat a ∧ addrsL[c]? = some ad⌝ → svcAddr
  (storeSvcAt … (storeCfgK kc0 … γh)).toRSvc ad`; `sN_persistent`. `ce7cc5c650`: `kubernetes.New.spec`'s post gains `clientF cl
  go!"cfg" ↦□ cfg` (`clientv3.New`'s; needed for `clientNoProxy`, which `cmpClient_of_new` takes); its proof and users
  (`etcd3/startCluster`, `etcd3/Main`) check (`lc.sh -a`).
- **Forms decided** (no exported/top-level text): `sN` drops plan (b)'s `pendCtxD` and `mapCtx` (the far op's `storeUpdD`
  carries `pendCtxD`; `remote.Serve` takes no `mapCtx`) and `ρ.bud = none` (only `Do` needs it): a weaker share, easier for
  S8. `okS := fun _ => True`; `γk := Γ.kv` (the machine's `K := distEtcd (rotateL epsL a) V Γ` has `kvs = [Γ.kv]`). The
  orchestrator's `c0` is `storeCfgK kc0 cl0 K0 mt0 lt0 γh` so that `storeCfgK_with` (rfl) + `kInvD_cfgWith` move `kInvD` to
  the machine's `storeCfgK kc cl K mt lt γh` (`NewStoreOnly` at sN's `γh`). `kubernetes.New.spec`: stronger post of a proved
  internal spec. `StoreNode.spec` unchanged.
- **Next, `StoreNode.wp_proof`** (WIP none yet; new `Proof/.../k8s/dist/StoreNode.lean`, pattern `CompactorNode.lean`):
  1. Two small callee specs+proofs first (one triple per function): `Spec/.../k8s/dist/holdForever.lean` (copy of putgetk's:
     `{{True}} holdForever #() {{RET #(); False}}`, proof over `time.Sleep`) and `Spec/.../k8s/dist/newKubeClient.lean`:
     `∀ eps epsL V, threadBound ≤ 2^30 → plainEndpoints epsL → {{ isPkgInit dist ∗ levelTok 0 ∗ eps ↦*□ epsL }} … {{ kc,
     RET #kc; levelTok 0 ∗ ∃ cl, kc ↦□ Client.mk cl (mkOk *Client #kc) ∗ isNewClient cl epsL V ∗ clientNoProxy cl }}`;
     proof = `ConnectRetry`'s loop + `etcdstart/NewClients`'s `WithNoProxy`/`noProxyOptsAt` steps over `kubernetes.New.spec`
     (`clientAuthPre_anon`, `NewNop`, `Sleep`).
  2. `StoreNode.wp_proof` hypotheses: `hV : Nonempty (client.WEnv GF)`, `hRot`, `wp_newKubeClient`, `wp_NewStoreOnly`,
     `wp_Serve_k8s : k8s_etcd3.Serve.spec`, `wp_StoreCodec`, `wp_Serve : ∀ [π] [ρ], remote.Serve.spec (I := Input) (O := SOut)`,
     `wp_storeClients`, `wp_holdForever`, `wp_compacted`, `hl : distEtcd_laws.law`, `wp_Watch`, `wp_ErrAny`, `hAs`,
     `storageErrTyOk`. Steps: unfold `sN`; `Rotate` → `newKubeClient` (rotated `plainEndpoints`/`membersAt_rotateL`) →
     `cmpClient_of_new` (k8sClient, `clientWatchOk cl Γ.kv`) and `client_ctx_field` → `NewStoreOnly` (γh := sN's): `ok =
     false` returns; else `storeWatchOk` from its `□ ∀ γk` at `Γ.kv`; `Serve.spec` at `storeCfgK kc cl K mt lt γh` gives
     `serveOk γ sp (cfgWith c0 kc cl K mt lt) g0` (rewrite `kInvD_cfgWith`); the loop `c < storeClients` (invariant: `c ≤
     storeClients`, `threadTok` kept); in the `c % A = a` branch get `svcAddr` from sN (word: Go `smod` on non-negative ints =
     Nat `%`), `StoreCodec` at `storeSvcAt …` (`doCodecOk` ⊢ `wireOk`), fork by `wp_fork_tok_body` (gives `threadTok`;
     `wp_fork_level0` gives only `levelTok 0`), `remote.Serve` with `tok := fun _ => threadTok` and `svcOp` from `storeServe_op`
     after the closure's `TypeAssert Input` (`ivAt` ⇒ `x = mkOk Input #i`) and `Convert Output any` (`Hunk`/`Hsrv` not needed
     at the far side); after the loop `holdForever` (post `False`).
- **Builds**: fk-lean1, the leaves of the two commits (`etc/importers.py --leaves`, 8 targets incl. `k8s.all.TopLevelRobustness`): 13025 jobs, exit 0 (log `/shared/tmp/k12/build-k12b12.log`).
- **S8 must supply** (so far): `sN` per machine (`kInvD` allocated with its `2^61` bound; `svcAddr` of `storeSvcAt` per
  address, the same `γ γl γp g0 c0` as the orchestrator's `storeDoOk`), and Link entries for the new callees.

### K12b-13 (2026-11-30): S6 complete: `StoreNode.wp_proof` sorry-free (`7717268e35`)

START HERE (next agent): **S6 complete.** Next is S8 (the link and the deployment's shares).
- **Committed** (branch `k12a/2026-11-29`): `3f8835cdd5` `dist/holdForever` spec+proof (putgetk's, over
  `time.Sleep`); `e66d12d788` `dist/newKubeClient` spec+proof (`{{ isPkgInit dist ∗ levelTok 0 ∗ eps ↦*□ epsL }}` for
  `threadBound ≤ 2^30`, `plainEndpoints epsL`, any `V`; post `levelTok 0 ∗ ∃ cl, kc ↦□ Client.mk cl (mkOk *Client #kc) ∗
  isNewClient cl epsL V ∗ clientNoProxy cl`; `kubernetes.New` in `ConnectRetry`'s loop, `clientNoProxy` as `NewClients`);
  `7717268e35` `Proof/.../k8s/dist/StoreNode.lean`: `StoreNode.wp_proof … : StoreNode.spec (sN (hG := hG))`, hypotheses
  `hV`, `hRot : etcd_dist.Rotate.spec`, `wp_newKubeClient`, `wp_NewStoreOnly`, `wp_ServeK : k8s_etcd3.Serve.spec`,
  `wp_StoreCodec`, `wp_Serve : ∀ [π] [ρ], remote.Serve.spec (I := Input) (O := SOut)`, `wp_storeClients`,
  `wp_holdForever`, `wp_compacted`, `hl : distEtcd_laws.law`, `wp_Watch`, `wp_ErrAny`, `hAs`, `hSE : storageErrTyOk`.
  Shape as K12b-12's plan; `serveOk` at `cfgWith c0 kc cl K mt lt` taken directly from `Serve.spec` at that config
  (`isStore`/`storeWatchOk` moved by `rw [← storeCfgK_with]`, `kInvD` by `iExactEq` + `kInvD_cfgWith`); the remote
  goroutine's token from `wp_fork_tok_body`; svcOp by `dsimp only [storeSvcAt, storeSvc]` then `storeServe_op`.
- **Forms decided** (no exported/top-level text): `sN`'s pure conjunct gains `epsL.length < 2 ^ 32` (`client.Rotate`'s
  premise `a + len ≤ 2^63`; `cN` has the same bound, so S8 discharges both alike) — internal parameter def, not
  `StoreNode.spec`'s text. `membersAt_rotateL` moved from `CompactorNode.lean` (proof tier) to `CompactorArms.lean`
  (defs; it now imports `etcd/dist/client/Shares`), name and statement unchanged. `StoreNode.spec` unchanged.
- **Builds**: fk-lean1, the 5 `--leaves` (`--git 6b8d2a7023`) plus `k8s.dist.TopLevelWitness` and
  `k8s.all.TopLevelRobustness`: 13088 jobs, exit 0 (log `/shared/tmp/k12/build-k12b13.log`).
- **S8's obligations** (full list):
  1. `sN w a addrsL epsL` per store machine `a` (persistent): one `π ρ Γ γ γl γp g0 kc0 cl0 K0 mt0 lt0 γh γs γsh σ₀ l0`
     shared with the orchestrator's `storeDoOk` (same `γ γl γp g0 c0 := storeCfgK kc0 cl0 K0 mt0 lt0 γh`); `Γ.auth =
     false`, `plainEndpoints epsL`, `threadBound ≤ 2^30-1`, `uint.nat g0.st.rv ≤ g0.hist.length`, `epsL.length < 2^32`;
     `membersAt epsL Γ`; `kInvD γ c0 g0 γs γsh σ₀` allocated (with its `2^61` revision bound); `kvPfxHP Γ.kv regP γs (fun _
     => True) γsh σ₀`; `monoListLbOwn γsh l0`; for each `c` with `c % A = a` and `addrsL[c]? = some ad`, `svcAddr
     (storeSvcAt γ γl γp g0 c0).toRSvc ad` (at the orchestrator's names for the store addresses).
  2. `cN` per compactor machine (as `CompactorNode.spec` takes it, K12b-8) and `svcAddr (compSvc …)` at the
     orchestrator's names.
  3. Link entries (k8s dist's Link, `etc/gen-link.py`): `holdForever.wp_proof` (`time.wp_Sleep`), `newKubeClient.wp_proof`
     (`kubernetes.wp_New`, `zap.wp_NewNop`, `grpc.wp_WithNoProxy`, `time.wp_Sleep`), `StoreNode.wp_proof` (the 16
     hypotheses above), `CompactorNode.wp_proof`, `RunCompactor.wp_proof` (callees as K12b-8/9 list).

## K12 S1: the start design (K12b-14, 2026-11-30)

Read against the committed shares (`cO`, `cN`: `CompactorShares.lean`; `sN`: `StoreNodeShares.lean`;
`orchShareK`/`nodeShareK`/`storeOrchShare`: `DispatchDefs.lean`), `RunStore.spec`, `storeDoOk_of_Do`
(`StoreDoOk.lean`), the remote library (`Net/Proof/.../lib/remote/Defs.lean`) and etcd-dist's start
(`etcd/dist/Start.lean` `etcd_start`, `watch_start`; `TopLevelRobustness.lean` `etcdBootNCOffAuth_holds`). Riskiest first.

### D1 (riskiest, a FINDING): `sN` as committed cannot be produced by the start

`sN` fixes, at the machine's boot, the store's seeded state `g0`, the store's ghost names `γ γl γp` and
`kInvD γ c0 g0 γs γsh σ₀`, and sets the store addresses' protocol to `svcAddr (storeSvcAt γ γl γp g0 c0)`; K12b-13's
obligation 1 needs them equal to the orchestrator's (`storeDoOk c (seedSharedL r1 r2) …`). But `g0 = seedSharedL r1 r2`
is known only inside `storeOrchShare`'s wand, after the seeds ran, and `r1`, `r2` are the cluster's revisions at the
seeds, nondeterministic (the compactor writer writes the same cluster concurrently). Every machine's share is made by
the start, before any step (`Robust`'s boot: one `={⊤}=∗` then the machines' WPs), so no start can supply `sN`'s `g0`.
`kInvD` (needs lintest's history and `kStateD γ g0`, `pendD_alloc` needs `kStateD γ g0 (fInit g0)`) and `pendCtxD γ γl
γp g0` can only be allocated in that wand. Nor can the address be set late: `RunStore.spec` takes `addrProto` of every
store address up front, and `StoreNode`'s `remote.Serve` takes `svcAddr` when it listens, concurrently with the seeds.
(A once-cell does not rescue the fixed form: `svcAddr S a` is `addrProto a (reqP S a) (repP S)`, agreement on the
protocol itself, and a late protocol is not internally equal to `reqP (S v)` under a persistent once-fact.)

**Recommendation (L1, no remote-library change, no trusted text): bind the late values in the slot update.** A defs-tier
service `storeSvcLate c0 := storeSvc (storeUpdLate c0)` with
`storeUpdLate c0 x Φ := ∃ v : StoreLate, □ lateOk c0 v ∗ storeUpdD v.γ v.γl v.γp v.g0 (factsOfD c0 v.g0) (storeInOk c0 v.g0) (srvAnsOk' c0 v.g0) x Φ`,
`StoreLate := {γ γl γp g0}` and `lateOk c0 v := kInvD v.γ c0 v.g0 γs γsh σ₀ ∗ pendCtxD v.γ v.γl v.γp v.g0 ∗
⌜uint.nat v.g0.st.rv ≤ v.g0.hist.length⌝` (`γs γsh σ₀` are the start's, fixed). The dialer (the orchestrator, after
the wand allocated them) chooses `v` per call and carries its persistent facts in the request; the far side reads them
from the request it serves. No agreement is needed: a reply's `Φ` sits under the same existential as its request.
`storeSvc`'s other fields (`ivAt`, `ovAt`, `ovRcv`: `StoreWire.lean:319`) do not mention `g0`.
What changes (all internal, defs and proofs; `StoreNode.spec`, `RunStore.spec`, `storeDoOk` unchanged):
- `sN`: drop `γ γl γp g0`, `kInvD` and the `rv ≤ hist` conjunct; `svcAddr (storeSvcLate c0)` per served address; keep
  `kvPfxHP … σ₀`, `monoListLbOwn γsh l0`, `membersAt`, the pure facts, and `γs γsh σ₀ γh` (start-allocated).
- `StoreNode.wp_proof`: `Serve.spec` (k8s etcd3) is applied per call inside the far op, after the request's `v` is
  opened, not before the loop. Its arguments are persistent (`isStore`, `kvPfxHP`, `kInvD`, `monoListLbOwn`,
  `rangeStreamOff`, `storeWatchOk`, `watchListOn`: `↦□`-built), so keep them under `□` and re-apply. ~100 lines moved.
- `storeServe_op` (StoreFar): an `∃ v` elimination in front (a late variant, a few lines).
- `storeDoOk_of_Do`/`_of_StoreCodec`: restated at `svcAddr (storeSvcLate c0)` with `lateOk c0 v` as a hypothesis
  (the dialer's `∃ v` introduction where it builds the slot update). Check first that `factsOf`/`srvOk` are used only
  inside the slot update (they are `storeUpdD`'s arguments, so they sit under the `∃ v`); if `Do.spec_svc` uses one of
  them outside the update (the unknown-outcome arm's `factsOf`), fall back to L2.
- **L2 (fallback)**: a once-cell `γo` (a `mono_list` of length ≤ 1, auth in the store orchestrator's share, set in the
  wand; `monoListLb γo [v]` persistent, two lower bounds agree) with `onceIs γo v` added to `lateOk`, giving agreement
  where L1 has none. Also internal; costs one invariant-free lemma (`[v] ≼ [v'] ∨ [v'] ≼ [v] → v = v'`).
Size: L1 about one session (the StoreNode rework is the bulk). Decide before S8: it changes `sN`, which `NodeMain`'s
`StoreNode.spec sN` hypothesis is generic in (no other text moves).

### D2: two protocols, one net, two `RemoteGS` (Q4's "one `RemoteGS`" is unnecessary)

`mapCtx (I := I)` is `inv mapN (mapInv I)` over a ghost map `Nat → SlotNames × I` at `ρ.slots`, so one `ρ` cannot carry
both the store's `I := Input` and the compactor's `I := Nat`. It need not: `cO`, `cN` and `sN` each quantify their own
`∃ π ρ`, and `storeDoOk` names no `ρ`. **Recommendation**: the start allocates `ρS` (`mapCtx_alloc (I := Input) ⊤ [] 0
List.nodup_nil`) and `ρC` (`mapCtx_alloc (I := Nat) ⊤ [] 0 List.nodup_nil`), both at the one `π` of `netProto_alloc`
(as `etcdBootNCOffAuth_holds`), and runs `addrs_set_proto` twice, on the store addresses (`reqP (ρ := ρS)
(storeSvcLate c0)`) and on the compactor addresses (`reqP (ρ := ρC) compSvcG`), splitting `[∗list] a ∈ addrs, addrUnset a`
by `Deployment.WellFormed`'s joint `Nodup` (members' peer/client, store addresses, compactor addresses). Two invariants at
`mapN` are fine: `inv_alloc` needs no fresh namespace, and `Do`/`Serve`/`Report` are each generic in one `ρ`, so none
opens two. No remote-library change; kvremote, writers and principals untouched.

### D3: call budgets: none (no `mapCtx_alloc` generalization needed)

Both protocols want unbounded budgets: `cO` says `∀ a ∈ addrsL, ρ.bud a = none` (`RunCompactor` reports every round to
every machine) and `storeDoOk_of_Do`'s `Hbud : ∀ a ∈ addrsL, ρ.bud a = none`. `mapCtx_alloc … [] 0` gives
`ρ.bud = fun _ => none` (`∀ a, ρ.bud a = if a ∈ [] then some 0 else none`) and no `budUnits`. The per-address `N :
GoString → Nat` of §3.2 S1 is not needed. (If a budget were ever wanted per address, the generalization would be
`mapCtx_alloc' (N : GoString → Option Nat)` with `ρ.bud = N` and `[∗list] a ∈ addrs, budUnits a (N a).getD 0`, a direct
generalization of `mapCtx_alloc`, built on `bud_alloc` per address: not needed now.)

### D4: where `kInvD` is allocated, and its `2^61` bound

`kInvD γ c0 g0 γs γsh σ₀ := inv drvDInvN (kInvDBody …) ∗ ⌜σ₀.rev + receiptBound GF ≤ 2^61⌝`. **σ₀ is the boot state**:
the start allocates the shared KV's prefixes with `kvPfx_alloc` from `etcdKV c.γk σ₀` at `σ₀ := kvModelSt c.γk (bootEntries
bl)`, for which `bootSt_facts` gives `kvs = []`, `changes = [[]]`, `rev = 1` (as `pfx_start`). The prefixes: `regP`
(the store, owner's half to orchestrator 0, `okS := fun _ => True`), `cwP` (the compactor writer's), `compactRevKey`
(K11's `okC`); pairwise not prefixes (`hap`). That fixes `γs` (regP's), `γsh` (the history), `l0 := σ₀.changes`. The
bound: `receiptBound GF ≤ etcdSteps = 2^48` is the boot hypothesis (`etcdBootNCOffAuth_holds`'s `hb`), so
`σ₀.rev + receiptBound GF = 1 + receiptBound GF ≤ 1 + 2^48 ≤ 2^61` (`omega` after `unfold etcdSteps`). **Allocation
site**: inside `storeOrchShare`'s wand (after the seeds), with `γh` and `c0` chosen at the start: needs a new internal
lemma `kInvD_alloc` (from regP's owner half at the seeded state, the seeds' `Q kA σ1`, `Q kB σ2`, the store history's
auth at `γh`: none exists; `pendD_alloc` exists and takes the `kStateD γ g0 (fInit g0)` it returns). The wand's other
obligation `uint.nat r2 < storeRevBound` (2^61) comes from `Q kB σ2`: `Q` (the start's choice) must carry K10's
revision law (σ2.rev below `σ₀.rev + receipts`), i.e. a `receipt`/revision fact in the seed AU's `COMM`.

### D5: choosing `cN`/`sN`/`cO` and `storeDoOk`'s names consistently

All three shares and `storeOrchShare` are made in one start, so one choice serves all: `π` (netProto_alloc), `ρS`, `ρC`
(D2), the cluster view `Γ := c.view` (auth off, `Γ.kv.cmp = true`, `Γ.kv.cret = 0`, D6), `membersAt d.eps Γ` (as
`etcd_start`), `kvInv` (`kvInv_of_clusterFacts`), the prefixes (D4), `γh`, and the orchestrator's configuration `c0 :=
storeCfgK kc0 cl0 K0 mt0 lt0 γh` with arbitrary `kc0 cl0 mt0 lt0` and some `K0` (they never matter: `cfgWith`,
`kInvD_cfgWith`). The late values `γ γl γp g0` are the wand's (D1). Node `n`'s share is `nodeShareK sN cN d n`
(`DispatchDefs`), orchestrator `j`'s is `orchShareK cO d j`: the start proves `[∗list] n < d.nodeCount, nodeShareK sN cN d n`
by `Deployment.nodeOf` (store machine `a` gets `sN d.storeW a d.storeAddrs d.eps`, compactor machine `c` gets
`cN c d.compAddrs d.eps`). `cN`'s arms: the writer's `writerShare Γ.kv γw` (c = 0) and every compactor machine's
`cmpShare Γ.kv γ` (K11's allocations from the `cwP`/`compactRevKey` prefixes), and the shared machine's `epOf ep Γ.kv`
for every endpoint (claimed at the start from each endpoint's `regAuth ∅`, as `CompactorShares`' header says). Pure:
`epsL.length < 2^32` (members ≤ the cluster's bound, `Deployment.WellFormed`), `threadBound ≤ 2^30 - 1` from
`etcdThreads = 2^28`, `plainEndpoints d.eps` (`eps_plain`).

### D6: `k8s_start`'s statement (step 4 included)

`etcd_start` cannot be reused whole: on the workload-free cluster (class E) it drops the client's `etcdKV`, which the
prefixes need, and it fixes `cmpOf d.cluster = (false, 0)` (retention 0) where `cN` needs `cmp = true`. So `k8s_start`
repeats its steps 0-3 (`clusterStartDC` at `lm := .none`, `cmp := true`, `cret := 0`: `v3compactor.bootCfg_off` holds at
retention 0, which `Deployment.WellFormed` requires; `Hon` from auth off; then `membersAt`, `kvInv`), then step 4:
```lean
theorem k8s_start (d : k8s_dist.Deployment) (Hd : d.WellFormed) (boot : List LogEntry)
    (Hbf : etcd_dist.BootFacts d.cluster boot) (Hrb : receiptBound GF ≤ 2 ^ 48)
    (hV : Nonempty (client.WEnv GF)) (hAs : errors.AsTarget …EtcdError.ty) (hSE : storageErrTyOk) :
    ⊢ regCtx -∗ ([∗list] a ∈ d.addrs, addrUnset a) ={⊤}=∗
      ([∗list] i ↦ _m ∈ d.cluster.members, ∃ c, memberShareD c .none d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i) ∗
      ([∗list] j ∈ List.range orchCount, orchShareK cO d (W64 j)) ∗
      [∗list] n ∈ List.range d.nodeCount, nodeShareK sN cN d (W64 n)
```
(`d.addrs` = the members' peer/client addresses ++ `storeAddrs` ++ `compAddrs`; `memberShareD`'s `c.γk.cmp = true`: check
that `member_boot_dist` is generic in the names' `cmp`/`cret`, as its `clusterStartDC` arguments suggest, else the members'
boot needs `bootCfg_off` passed through.) Step 4's parts: the prefixes (D4); `ρS`, `ρC` and the two `addrs_set_proto`
(D2); `cO` (`ρC`, `mapCtx`, `svcAddr compSvcG` of every compactor address); orchestrator 0's `storeOrchShare`: the store
addresses' `addrProto` (from `svcAddr`), the seed AUs for `kA`, `kB` over regP's prefix share with a `Q` carrying the
revision fact, and the wand (D4: `kInvD_alloc`, `pendD_alloc`, then `storeDoOk_of_StoreCodec` at the late service, D1);
the nodes' shares (D5). The member boot (`server.member_boot_dist` at `etcdDistGF`) and the orchestrator/node boots
(`MainDeployment`/`NodeDeployment` linked over these shares) are S8's assembly, as `etcdBootNCOffAuth_holds`.

### D7: the members-alone case (`BootBad`)

`dist.WellFormed` fails (a malformed `d` whose cluster is well formed): every orchestrator and client machine returns at
once (`MainDeployment`/`NodeDeployment`: `err ≠ nil` → return, their specs' posts need no share), so only the members
need shares. The statement's premises give `etcd_dist.BootFacts d.cluster boot` and `ServerStart` per member, and
`etcd_dist.WellFormed d.cluster` is checked by the members' `MainDeployment` too. **Recommendation**: a case split on
`d.WellFormed` in `k8sBootNC_holds`. True: `k8s_start` (D6). False: the members alone, by etcd-dist's start at
`d.cluster` (a workload-free cluster: class E, `etcd_start` with auth off gives only the members' shares; when
`d.cluster` itself is malformed, the members exit too, as in etcd-dist's own malformed branch); the k8s machines'
shares are `True`. Reuse etcd-dist's member arm as a lemma if it is one; else it is a ~20-line copy.

### What the remote library lacks: nothing for L1

L1 needs no new remote fact. `mapCtx_alloc`, `addrs_set_proto`, `svcAddr`, `Do.spec_svc`, `Serve.spec`, `Report.spec`
serve as they are. Q4's generalization (one slot type, per-address budgets) is dropped. New internal (untrusted) lemmas
S8 needs: `kInvD_alloc` (D4), the late service's `storeServe_op`/`storeDoOk_of_Do` variants (D1), `k8s_start` (D6).

### The linking inventory (part 2, not built in K12b-14: context budget)

The closed linked results for a `NodeLinked.lean` (linking tier; pattern `RunStoreLinked.lean`; section variables as
`StoreNode.lean`'s plus `[NaInvG GF]`, `[HasExt reflectExt]`):
- `wp_holdForever := holdForever.wp_proof time.Sleep.wp_proof`.
- `wp_newKubeClient := newKubeClient.wp_proof EtcdGrove.kubernetes.wp_New EtcdGrove.zap.NewNop.wp_proof
  EtcdGrove.grpc.WithNoProxy.wp_proof time.Sleep.wp_proof` (`kubernetes/Link.lean`; `kubernetes.Assumptions` from
  `dist.Assumptions`'s import field).
- `wp_StoreCodec := StoreCodec.wp_proof EncInput.wp_proof DecInput.wp_proof EncStoreOut.wp_proof DecOutput.wp_proof
  (IsWrite's)` (each of those to link over enc's, as `CompactorLinked.wp_compactorCodec`).
- `wp_StoreNode := StoreNode.wp_proof (etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds)
  etcd_dist.Rotate.wp_proof wp_newKubeClient k8s_etcd3.wp_NewStoreOnly k8s_etcd3.wp_Serve wp_StoreCodec
  (fun {_ _} => EtcdGrove.remote.wp_Serve) storeClients.wp_proof wp_holdForever wp_compacted distEtcd_laws_law_holds
  etcd_dist.Watch_dist.wp_proof context.ErrAny.wp_proof EtcdGrove.rpctypesEtcdError_asTarget
  k8s_etcd3.storageErrTyOk_holds` (`Watch_dist.wp_proof` is N3's reviewed axiom, `WatchDist.lean:136`).
- `wp_CompactorNode`: `CompactorNode.wp_proof` over `ConnectRetry`'s linked proof (S5), `Rotate`, `k8s_compactor.wp_{WriterAt,
  Sample,NewOwn,NewShared}` (`compactor/DistLinked.lean`), `wp_compactorCodec`, `remote.wp_Serve`, `distEtcd_laws_law_holds`,
  `Watch_dist.wp_proof`, `ErrAny`, `rpctypesEtcdError_asTarget`.
- `wp_RunCompactor`: `RunCompactor.wp_proof RunStoreLinked.wp_AwaitAccept (CallAll's linked proof) (fun {_ _} =>
  EtcdGrove.remote.wp_Report) wp_compactorCodec k8s_compactor.wp_CheckLog ended.wp_proof (itoa.wp_proof strconv.Itoa.wp_proof)`.
None of these leaves an open hypothesis but the shares themselves (`sN`, `cN`, `cO`: S8's start) and, after D1's L1, the
StoreNode one is re-linked unchanged (its hypotheses do not mention `sN`).

### START HERE (K12b-14 handoff)

1. Decide D1 (recommend L1) — the one design point that moves committed internal text (`sN`, `StoreNode.wp_proof`,
   `storeDoOk_of_Do`'s service). Then do L1 (≈1 session).
2. Build `NodeLinked.lean` from the inventory above (≈0.3 session; builds `k8s.all.TopLevelRobustness` as the record).
3. S8: `kInvD_alloc`, `k8s_start` (D6), `BootBad` branch (D7), the boots, `k8sBootNC_holds`, `k8s_safe_nocrash`.

## K12b-15 (2026-11-30): D1 L1 done; `NodeLinked`

**L1, not L2**: `Do.spec_svc`'s `Fu` (the unknown arm's facts) is a free argument, used only as the slot update's `Φ`
(`□ S.upd i Fu` for a read, `S.upd i Fu` in the unknown arm), so the dialer passes the facts at the `v` it chose; no
agreement between dialer and server is needed, and no once-cell.
- `StoreNodeShares.lean`: `StoreLate {γ γl γp g0}`, `lateOk c0 γs γsh σ₀ v` (`kInvD`, `pendCtxD`, `rv ≤ hist`;
  persistent), `storeUpdLate c0 γs γsh σ₀ x Φ := ∃ v, □ lateOk … v ∗ storeUpdD v.γ v.γl v.γp v.g0 (∃ oc, srvAnsOk c0
  v.g0 …) (storeInOk c0 v.g0) (srvAnsOk c0 v.g0) x Φ`, `storeSvcLate := storeSvc (storeUpdLate …)`;
  `storeDoOk_of_DoLate`, `storeDoOk_of_StoreCodecLate` (the start's wand uses the latter: `lateOk` of its `v` gives
  `storeDoOk c0 v.g0 (pendDLib v.γl v.g0) pendDE addrsL cd`). `sN` lost `γ γl γp g0`, `kInvD` and the `rv` conjunct;
  serves `svcAddr (storeSvcLate c0 γs γsh σ₀)` (`storeSvcAt` removed).
- `StoreDoOk.lean`: `upd_choice_mono`, `storeDoOk_of_Do_upd` (any `upd` that `storeUpdD` entails, persistently);
  `storeDoOk_of_Do` is now its instance (same statement).
- `StoreNode.wp_proof`: `HsOkL : □ ∀ v, lateOk … v -∗ serveOk v.γ sp (cfgWith c0 …) v.g0` before the loop (from
  `Serve.spec`); in the far op the request's `v` is opened and `storeServe_op` applied at it (unchanged lemma).
- Exported text: the files of `storeDoOk` (`RunStoreDefs`), `RunStore.spec`, `Serve.spec` (k8s etcd3), `StoreNode.spec`
  and every top-level statement are untouched (`git diff cd1cc729ea --stat`: StoreDoOk, StoreNode, StoreNodeShares,
  NodeLinked and notes only).
- `NodeLinked.lean` (linking): the inventory's six results, closed (no hypothesis; section variables are the
  packages' `Assumptions`, `[NaInvG GF]`, `[HasExt reflectExt]`). `tier-check --check` ok.
- Commits `b56206be32` (L1), `6a9a0bc4f8` (NodeLinked). Build of record (fk-lean1): NodeLinked, StoreNode,
  RunStoreLinked, StoreDoOk, `k8s.all.TopLevelRobustness`: 13194 jobs, exit 0.

### START HERE (K12b-15 handoff)

S8, from D4-D7 above, with L1's names: the start's wand chooses `v := ⟨γ, γl, γp, seedSharedL r1 r2⟩` after
`kInvD_alloc` (to write) and `pendD_alloc`, and gets `storeDoOk` by `storeDoOk_of_StoreCodecLate` at
`storeSvcLate (storeCfgK kc0 cl0 K0 mt0 lt0 γh) γs γsh σ₀`; `sN`'s witnesses are start-time only (`π ρS Γ`, the
`c0` parameters, `γh γs γsh σ₀ l0`). Then `k8s_start` (D6), the `BootBad` branch (D7), the boots over `NodeLinked`'s
results, `k8sBootNC_holds`, `k8s_safe_nocrash`.

## K12b-16 (2026-11-30): S8 task 1 answered (cmp = true works); STOP at D4/D6: the seed AUs need receipts at boot

### (1) D6's open question: the members' boot at `cmp = true`, `cret = 0`, `lm = none`, auth off, retention 0: **yes, no generalization**

- `server.member_boot_dist` (`server/AdequacyMember.lean:71`) takes the share `∃ c, memberShareD c lm d …`, generic in
  the names `c`; `memberShareD` (`server/MemberDefs.lean:184`) itself quantifies `∃ cmp cret` with
  `ClusterOk c … lm cmp cret d.ids d.cfg.auth` (so `c.γk.cmp = cmp`) and `v3compactor.bootCfg d.cfg.compactorMode
  d.cfg.retention cmp cret`. Nothing in the member's boot fixes `cmp = false`.
- `clusterStartDC` (`server/ClusterStartD.lean:484`) takes any `cmp cret` with `Hcmp : bootCfg mode ret cmp cret` and
  `Hon : auth = true → cmp = false ∧ cret = 0`. At the k8s settings: `Hcmp := v3compactor.bootCfg_off _ _ true 0 hret`
  where `hret : d.cluster.cfg.retention = W64 0` from `Deployment.WellFormed`'s `sint.Z retention = 0` (a one-line word
  lemma); `Hon` vacuous (`auth = false`, also from `WellFormed`); `hap` vacuous at `lm = .none`; `Hrb : receiptBound ≤
  2^60` from `2^48`. Its post's auth-off, `lm = none` arm gives the client's `etcdKV c.γk (kvModelSt c.γk (bootEntries
  …))` (what `kvPfxP_alloc` needs, D4) and `c.γk.cmp = true`, `c.γk.cret = 0` (what `cN` needs).
- `ClusterOk`'s `on = true → cmp = false` vacuous; `kvInv_of_clusterFacts` is generic in `cmp`.
So `k8s_start` calls `clusterStartDC d.cluster … .none (fun h => nomatch h) true 0 (bootCfg_off …) (by simp [hau])` and the
members boot by `member_boot_dist` at `lm := .none` unchanged. No trusted or exported text moves.

### (2) FINDING (design step false as written): `storeOrchShare`'s seed AUs cannot be built at boot from the prefix share

`RunStore.spec`'s precondition (`Spec/.../k8s/dist/RunStore.lean:77`; `storeOrchShare`, `DispatchDefs.lean`) holds, at the
orchestrator's boot, two AUs `AU <{∃∃ σ, etcdKV Γ.kv σ}> @ (⊤∖srvRaftN)∖kvN, ∅ <{etcdKV Γ.kv (kvOpStep (seedOp k) σ) ∗
⌜kvRoom σ⌝, COMM Q k σ}>` (k ∈ [kA, kB]). After `kvPfxP_alloc` (D4) `etcdKV Γ.kv σ` lives in `kvPfxInvP`, which holds
`⧗ (σ.rev - σ₀.rev)` (the receipts that bound the shared KV's revision); every update raising the revision must add one
receipt, so the only AU constructor, `kvPfxP_au1H`/`_au1HE` (`KVPfxHist.lean:449/352`), takes `⧗ 1` in hand. Receipts
are minted only by program steps (`wp_go_step_receipt`); the boot (`Robust`'s one `={⊤}=∗`, `DistBootWpSLT`'s
obligation) has none (`receipt_zero` only). So no start produces `storeOrchShare` once the prefix invariant exists, and
the prefix invariant must exist at boot (the compactor writer's `cN` writes the same cluster concurrently). D4/D6 did not
check this (D4 named the `Q` revision fact, not the receipt). Not a soundness issue: a gap in the start's design.

Options (each needs a decision; none touches a top-level statement or an axiom):
- **(A) `RunStore.spec`'s seed AUs take a receipt**: `⧗ 1 -∗ AU <{…}>` for each seed (or the list under one wand).
  `RunStore.wp_proof` mints the receipt at a step before each seed's `Put` (`wp_go_step_receipt`; lintest's clock already
  mints receipts in this package's proofs). Changes the text of `RunStore.spec` (exported between the orchestrator and the
  start: hard stop) and `storeOrchShare` (defs), and `RunStore.wp_proof`'s seed arm (where `HAU` is consumed,
  `RunStore.lean:369-392`, and the callee that takes the AUs, likely `SeedShared`'s spec in `k8s/etcd3`, whose AUs may also
  need the `⧗ 1 -∗` form: a second exported-ish spec). The faithful reading of the program: the seeds are puts the
  orchestrator makes, after steps of its own. Recommended if `SeedShared.spec` can mint inside (it makes the puts).
- **(B) prepaid updates in the prefix invariant**: `kvPfxP_alloc'` hands out `pre` tokens (a ghost counter) and the
  invariant holds `⧗ (σ.rev - σ₀.rev - pre_used…)`, with an AU constructor spending a token instead of `⧗ 1`. Internal
  only (etcd-dist's `KVPfxHist` defs, k8s internals), no exported text; but every law's revision bound weakens to
  `σ.rev - σ₀.rev < receiptBound + 2` and the k8s firings' arithmetic (`StoreFire`, `StoreRW`, `StoreRead`, `StoreList`,
  `CallD`, `CmpInv`) and `kInvD`'s `σ₀.rev + receiptBound (+2) ≤ 2^61` follow. Larger (≈1 session) and touches a shared
  etcd-dist module other parts use (putget/durable use `KVPfxDist`, not `KVPfxHist`, so only k8s is affected).
- (C) allocate the shared KV's prefix invariant late (after the seeds): refuted, `cN`'s writer/compactors write the cluster
  from boot, and an AU over `etcdKV` held outside the invariant cannot be shared with them.
Checked: `RunStore.wp_proof` passes the AUs whole to `wp_SeedShared` (`RunStore.lean:292`, hypothesis `SeedShared.spec`,
k8s etcd3's Spec), which consumes them at `wp_cliPutR`; so (A) changes two spec texts (`RunStore.spec`, `SeedShared.spec`)
and `SeedShared.wp_proof` mints `⧗ 1` at a step before each put. Recommendation: (A) (faithful to the program, small
proof change, no shared-module arithmetic), subject to approval of the two spec texts; (B) if those specs are frozen.

### What was not done (stopped at (2), per the brief's hard stop)

`kInvD_alloc` (D4) is not written: its premises are what `Q kA σ1`, `Q kB σ2` carry, and `Q` is fixed by how the seed
AUs are built (the open decision above). What it will need (for whoever writes it): `σl := kvOpStep (seedOp kB) σ2`,
`v := pfxVH regP σl` with the owner's half `ghostVar γs ½ v` (from `Q kB`), `monoListLbOwn γsh σl.changes`, fresh
`γ.h` (`ghostVar` 1 split), `γ.p` (`ghostMapAuth ∅`), `revOwnD γ σl` (fresh `γ.r` map with `σl.rev ↦□ σl`, `γ.ch`
mono list at `σl.changes`, `KHistID γ σl`: the regP changes are exactly the two seeds, from `pfxChs regP` agreement
through the seeds), `shistOwn c σl` (from the history auth at `γh` at `σ₀`, `shistOwn_catchup`), and the pure
`KVExt σ₀ σl`, `run (pMF g0 decOp) (fInit g0) [] = some (fInit g0)`, `KOkD c g0 (fInit g0) σl ∅ 0` by `kOkD_init`
(its `KRelH (seedSharedL r1 r2) σl`, `keysOkP`, `valsOkP`, `kvWf`, `kvWfHist`, `hist.length = σl.rev`: the dist analogs
of `k8s/etcd3/Seed.lean`'s `seed_krel`/`seed_keys`/`seed_vals`/`seed_wf`, with foreign revisions in between, padded as
`seedSharedL`'s `padL`). The bound: `σ₀.rev = 1` (`bootSt_facts`), `1 + receiptBound GF ≤ 1 + 2^48 ≤ 2^61`.

### START HERE (K12b-16 handoff)

1. Decide the seed-AU receipt gap ((2) above; recommend (A) after checking the AUs' consumer in `RunStore.wp_proof`).
2. Then `kInvD_alloc` (spec in "What was not done"), `k8s_start` (D6, with (1)'s arguments), D7, the boots, `k8sBootNC_holds`.
No Lean changed in K12b-16; no build needed (notes only).

## K12b-17 (2026-11-30): option (A) done; STOP at D4's `kInvD_alloc`: the two seed AUs cannot both hold regP's owner half

### (1) Done: the seed AUs take a receipt (decided (A), etcd-grove-03)

Ledger entry first (`notes/specs-only/ledger.md`, "2026-11-30 · the seed AUs take a receipt"). In `RunStore.spec`'s and
`SeedShared.spec`'s preconditions, and `storeOrchShare` (`DispatchDefs`), each seed AU is now
`⧗ 1 -∗ AU <{ ∃∃ σ, etcdKV Γ.kv σ }> @ (⊤∖srvRaftN)∖kvN, ∅ <{ etcdKV Γ.kv (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM Q k σ }>`
(before: the bare AU); posts unchanged. `SeedShared.wp_proof` takes the receipt at `Put`'s method resolution
(`wp_take_receipt`, after a `wp_apply_core` of `bytes_to_string`: plain `wp_apply` resolves the next call and drops its
receipt) and specializes the AU. `RunStore.wp_proof` and `MainReady` check unchanged. Callers: `SeedShared.spec` is used
only by `RunStore.wp_proof` and `SeedSharedLinked`; `RunStore.spec` only by `MainReady` and `RunStoreLinked`: the
single-process theorem does not use either. Commit `e434facd4f`. Build (fk-lean1): `k8s.all.TopLevelRobustness`,
`k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.NodeLinked`, `k8s.dist.MainReady`: 13199 jobs, exit 0.

### (2) FINDING (design step false as written): D4's `kInvD_alloc` from `Q kA σ1`, `Q kB σ2` needs regP's owner half in `Q kB`; no start gives it

The only AU constructors over the prefix share, `kvPfxP_au1H`/`_au1HE` (`KVPfxHist.lean:352/449`), take the owner's
half `ghostVar γs ½ v` from an invariant `inv (kvClientN.@s) (∃ v, ghostVar γs ½ v ∗ W v)` (the constructors'
form). `γs` has two halves only:
`kvPfxInvP` holds one, the owner the other. Both seed AUs are built at boot (RunStore's precondition has both at once),
so the owner's half must sit in such an invariant before either fires; an `inv` is permanent, so the half never comes
out, and `kInvD`'s own invariant (`inv drvDInvN (∃ v, ghostVar γs ½ v ∗ kInvDV … g0 …)`, at the late `g0`) cannot get
it. Nor can one seed AU hold the half and hand it to the other (`Q kA` would have to build the second AU: both exist at
boot). Not a soundness issue: D4 assumed the `Q`s return the half.

Options (internal only: no spec text, statement, axiom or trusted text; each needs a decision):
- **(T) a cancelable seed invariant** (recommended): Iris has cancelable invariants (`Iris/Instances/Lib/CInvariants.lean`).
  The start puts the owner half in `cinv Ns γc (∃ v, ghostVar γs ½ v ∗ Wseed v)`; each seed AU holds `cinvOwn γc ½` in
  its private state and returns it in `Q k σ`; after both seeds the orchestrator (in `storeOrchShare`'s wand) has
  `cinvOwn γc 1`, cancels, and gets the half with `Wseed`'s record (the two seeds' changes, for `KHistID`'s regP changes
  and `kInvD_alloc`'s `pfxChs` agreement). Needs a generalization of `kvPfxP_au1HE` from `inv` to an accessor (or a
  `cinv` variant: the open takes the token fraction, given back on abort and to the step on commit; ~90 lines copied
  from `kvPfxP_au1HE`), `Wseed` (which seeds fired, at which states: `pfxVH regP` at each), and the start's two AUs.
  About one session, then `kInvD_alloc` as K12b-16 specified it.
- (U) the half in one AU's private state (a variant constructor; it is given back on abort): refuted for two seeds,
  both AUs need the half at boot.
- (V) give `kInvD` a phase disjunct (`kInvDBody` ∨ seed phase): touches every firing proof (`StoreFire`, `StoreRW`,
  `StoreRead`, `StoreList`, `CmpInv`); larger than (T).

### START HERE (K12b-17 handoff)

1. Decide (2) (recommend (T)). Then: `kvPfxP_au1HE`'s cancelable/accessor variant (`KVPfxHist`), `Wseed`, the start's seed
   AUs, then `kInvD_alloc` (K12b-16, "What was not done", with `γs`'s half from the cancelled seed invariant; bound
   `1 + receiptBound GF ≤ 1 + 2^48 ≤ 2^61`), `k8s_start` (D6 + K12b-16 (1)'s `clusterStartDC` arguments), D7, boots,
   `k8sBootNC_holds`.
2. Branch head after this session: `e434facd4f` + this notes commit. No WIP under /shared/tmp/k12/ (nothing started past (1)).

## K12b-18 plan (2026-11-30): option (T), the seed phase (decided by etcd-grove-03)

Iris's `cinv` needs `CInvG GF`, which no `GF` here has (no `CInvG` in this repository or Perennial), so the
cancelable invariant is built from a ghost variable, as `cinv`'s cancel needs only fractions: the token is
`ghostVar γc q ()`, and the seed-phase invariant (new module `k8s/dist/SeedPhase.lean`, defs tier) is
```
inv (client.kvClientN .@ "seed") ((∃ v, ghostVar γs ½ v ∗ seedW v) ∨ ghostVar γc 1 ())
seedW v := ∃ oA oB : Option KVState, ghostVar γA ½ oA ∗ ghostVar γB ½ oB ∗
              lbOpt γsh fA oA ∗ lbOpt γsh fB oB ∗ ⌜seedRec regP σ₀ fA fB v oA oB⌝
```
(`f_k := kvOpStep (seedOp k)`, `lbOpt γsh f (some a) := monoListLbOwn γsh (f a).changes`; `seedRec` says which
seeds fired, at which pre-states, in which order (`(f_first a).changes <+: b.changes`), and the view `v` after
the last). Opening with a token fraction excludes the right disjunct (`q + 1 ≤ 1` false); cancelling with the
whole token takes the left one and puts the token back.
- The token split: `ghostVar γc 1 ()` at allocation, one half in each seed AU's private state (with that seed's
  `ghostVar γk ½ none`); `Q k σ := ghostVar γc ½ () ∗ ghostVar γk ½ (some σ) ∗ monoListLbOwn γsh (f_k σ).changes
  ∗ ⌜KVExt σ₀ σ ∧ kvRoom σ ∧ σ.rev - σ₀.rev + 1 < receiptBound GF⌝`.
- The AU: `kvPfxP_au1HT`, `kvPfxP_au1HE` with the invariant above and the token fraction in the private state
  (given back on abort, in the post on commit); the seed's step updates `γk` to `some σ` and `seedW`.
- The wand: `Q kA σ1 ∗ Q kB σ2` gives the whole token; cancel; `γA`/`γB` agreement gives `oA = some σ1`,
  `oB = some σ2`; `σ1.rev < σ2.rev` picks the A-then-B disjunct, so `v = pfxVH regP (f_B σ2)`,
  `pfxVH regP σ2 = pfxVH regP (f_A σ1)`, `pfxVH regP σ1 = pfxVH regP σ₀`: regP's owner half at the seeded state,
  for `kInvD_alloc`.

## K12b-18 (2026-11-30): task (1) done: the seed phase (`SeedPhase.lean`); `kInvD_alloc` not started (context budget)

Done, sorry-free, in the new defs-tier module `Proof/.../k8s/dist/SeedPhase.lean` (imports `KVPfxHist` only;
nothing imports it yet), as the plan above (no `CInvG`: the token is a ghost variable):
- `seedInvBody γ γc W`, `seedTok_excl`; `kvPfxP_au1HT` (`kvPfxP_au1HE` over `inv (kvClientN.@s) (seedInvBody …)`
  with `ghostVar γc q ()` private, `COMM (ghostVar γc q () ∗ Q σ)`); `seedInv_alloc` (owner half + `W v` → the
  invariant and two token halves); `seedInv_cancel`.
- `seedRec` (pure: which seed fired, at which state, order, view), `seedRec_swap`/`_step`/`_final`; `lbOpt`,
  `lbOpt_prefix`, `seedW γA γB γh fA fB p σ₀`, `seedW_swap`, `seedQ γ1 γh f σ₀ σ` (flag `some σ`, lb of `(f σ).changes`,
  `KVExt σ₀ σ ∧ kvRoom σ ∧ σ.rev - σ₀.rev + 1 < receiptBound GF`), `seedStep`/`seedStepB`.
- `seedAU b …`: seed A (`b = true`) or B's AU at mask `E`, from `kvPfxHP`, the invariant, a token half, its flag's
  half at `none`, `monoListLbOwn γh l0`, `⧗ 1`; post `ghostVar γc ½ () ∗ seedQ …`. So the start's
  `Q k σ := ghostVar γc ½ () ∗ seedQ (γOf k) γh (kvOpStep (seedOp k)) σ₀ σ`.
- `seedInv_end`: both token halves + flags `some σ1`, `some σ2` + `σ1.rev < σ2.rev` (the wand's `r1 < r2`) →
  `ghostVar γs ½ (pfxVH p (fB σ2))` and `pfxVH p σ1 = pfxVH p σ₀ ∧ (fA σ1).changes <+: σ2.changes ∧
  pfxVH p σ2 = pfxVH p (fA σ1)`.
Commits: `76450cc140` (plan), `fd00b60954`, `f8c9901365`. Build of record (fk-lean1, at `f8c9901365`): `k8s.dist.SeedPhase`,
`k8s.all.TopLevelRobustness`, `k8s.dist.NodeLinked`, `k8s.dist.RunStoreLinked`: 13195 jobs, exit 0.

### START HERE (K12b-18 handoff)

1. Small lemmas the start needs for `seedAU`: `seedW_init` (allocate `γA`, `γB` at `none`, one half each into
   `seedW … (pfxVH regP σ₀)` via `seedRec`'s `none, none` case, the other halves to the AUs); `PfxLocal regP
   (kvOpStep (seedOp k))` (`pfxLocal_putKey` at `mkeyL k`, under regP), `h1` = `kvOpStep_rev_le_succ`, `hfA`/`hfB` from
   `PfxLocal`'s second part, `hok` trivial (`okS := fun _ => True`).
2. `kInvD_alloc` (K12b-16 "What was not done"): its inputs are `seedInv_end`'s post (owner half at
   `pfxVH regP σl`, `σl := kvOpStep (seedOp kB) σ2`, and the three view facts) and `seedQ`'s (`monoListLbOwn γh
   σl.changes`, `KVExt σ₀ σ2`, the revision bound: `σ₀.rev = 1`, `1 + receiptBound GF ≤ 1 + 2^48 ≤ 2^61`).
3. Then `k8s_start` (D6, K12b-16 (1)'s `clusterStartDC` arguments), D7, boots, `k8sBootNC_holds`.
No WIP under /shared/tmp/k12/ (only the build log).

## K12b-19 (2026-11-30): the seed lemmas and `kInvD_alloc_of` (the ghost half); the pure half and `k8s_start` not started (context budget)

Done, sorry-free:
- `SeedPhase.seedW_init`: `⊢ |==> ∃ γA γB, seedW γA γB γh fA fB p σ₀ (pfxVH p σ₀) ∗ ghostVar γA ½ none ∗ ghostVar γB ½ none`.
- New defs module `dist/StoreStart.lean` (imports `SeedPhase`, `StoreInv`, `StoreFire`, `etcd3.Seed`, `KVOpStepRev`):
  `seedOp_local k : PfxLocal regP (kvOpStep (seedOp k))` (`pfxLocal_putKey` at `regP_mkeyL`: `linkv.putOp` and
  `putKeyOp` are the same `txn.putOpOf`), `pfxLocal_changes_prefix`, `seedOp_changes_prefix`, `seedOp_rev_le`, and the
  forms `seedAU` takes at `fA := kvOpStep (seedOp kA)`, `fB := kvOpStep (seedOp kB)`, `okp := fun _ => True`:
  `seedOp_local_if b` (`hf`), `seedOp_rev_le_if b` (`h1`), `seedOp_ok_if b` (`hok`); `hfA`/`hfB` := `seedOp_changes_prefix`.
- `kInvD_alloc_of c g0 γs γsh σ₀ σl E (hext : KVExt σ₀ σl) (hok : KOkD c g0 (fInit g0) σl ∅ 0)
  (hh : σl.compacted = 0 ∧ OneChangeP σl ∧ 1 ≤ σl.rev) (hb : σ₀.rev + receiptBound GF ≤ 2^61) :
  ghostVar γs ½ (pfxVH regP σl) ∗ monoListLbOwn γsh σl.changes ∗ shistOwn c σl ⊢ |={E}=> ∃ γ, kInvD γ c g0 γs γsh σ₀ ∗
  kStateD γ g0 (fInit g0)` (fresh `γ.h`, `γ.p`, `γ.r` with `σl.rev ↦□ σl`, `γ.ch` at `σl.changes`, `γ.b0 := σl.base`;
  `kStateD` is what `pendD_alloc` takes).
Commits `6fd1026024`, `b5b34417c7`. Build of record (fk-lean1, at `b5b34417c7`): `k8s.dist.StoreStart`, `k8s.dist.SeedPhase`,
`k8s.all.TopLevelRobustness`, `k8s.dist.NodeLinked`: 13196 jobs, exit 0.

### What `kInvD_alloc` still needs (the pure half and the store history), at `σl := fB σ2`, `g0 := seedSharedL r1 r2`

From `seedInv_end` (`pfxVH regP σ1 = pfxVH regP σ₀`, `(fA σ1).changes <+: σ2.changes`, `pfxVH regP σ2 = pfxVH regP (fA σ1)`)
and the two `seedQ`s (`KVExt σ₀ σk`, `kvRoom σk`, revision room): by `pfxChs_same_ext` (`KVPfxHist.lean:133`) the
revisions of `σ₀ → σ1` and `fA σ1 → σ2` change no key under `regP`, so `σl.changes = σ₀.changes ++ m1 ++ [cA] ++ m2 ++ [cB]`
with `m1`, `m2` foreign and `cA`, `cB` the seeds' single changes. Then:
1. `OneChangeP σl`, `σl.compacted = 0` (`σ₀`'s, `PfxLocal` keeps it), `1 ≤ σl.rev`: direct.
2. `shistOwn c σl`: allocate `histAuth c.γh σ₀` at the start (as `kInv_seed`'s `ghost_map_alloc_empty` at `γh`), then
   `shistOwn_catchup` over `m1`, a one-change step for `cA` (a variant of `shistOwn_foreign1` for a change under `regP`:
   `oneKeyRevs` allows one key), `m2`, `cB`. The one-key step is new (≈40 lines, pattern `shistOwn_foreign1`).
3. `KOkD c g0 (fInit g0) σl ∅ 0` via `kOkD_init`: `kvWf`, `kvWfHist`, `keysOkP`, `valsOkP`, `KRelH (seedSharedL r1 r2) σl`,
   `g0.hist.length = σl.rev` (with `uint.nat r1 = σ1.rev + 1`, `uint.nat r2 = σ2.rev + 1`: the wand's facts). Cleanest
   route: induction along the changes with `kOkD_foreign`'s machinery (`kvWfHist_foreign1`, `filter_runFrom_other`) for
   the foreign stretches, and the dist analogs of `etcd3/Seed.lean`'s `seed_krel`/`seed_keys`/`seed_vals`/`seed_wf` for
   the two seeds; `seedSharedL`'s `padL` gives the history entries at the foreign revisions. ≈ one session.
Then `kInvD_alloc` := those + `kInvD_alloc_of`, and the wand: `pendD_alloc`, `v := ⟨γ, γl, γp, seedSharedL r1 r2⟩`,
`storeDoOk_of_StoreCodecLate`.

### `k8s_start`'s statement and tier (decided form, not yet in Lean)

D6's statement unchanged, with one premise more: `storeOrchShare` holds a Hoare triple of `StoreCodec`, so the start takes
`StoreCodec.spec` (the callee's spec) as a hypothesis, and `k8s_start` is a defs-tier lemma in a new `dist/Start.lean`
(importing `StoreStart`, `server/ClusterStartD`, `DispatchDefs`, `StoreNodeShares`, `CompactorShares`); the linking module
of the top-level proof passes `NodeLinked.wp_StoreCodec`. Its `cO`/`sN`/`cN` are the committed shares at the start's
choices (D5).

### START HERE (K12b-19 handoff)

1. `kInvD_alloc`'s pure half and store history (above: `shistOwn` one-key step, then `KOkD` at `seedSharedL`), in
   `StoreStart.lean`; then `kInvD_alloc` and the wand (`pendD_alloc`, `storeDoOk_of_StoreCodecLate`).
2. `k8s_start` (D6 + the `StoreCodec.spec` premise above) in `dist/Start.lean`: steps 0–3 by `clusterStartDC` with K12b-16 (1)'s
   arguments, step 4: `netProto_alloc`'s `π`, `ρS`/`ρC` (`mapCtx_alloc … [] 0`), `addrs_set_proto` per address set, the
   prefixes (`kvPfx_alloc`: regP, `cwP`, `compactRevKey`), `seedW_init` + `seedInv_alloc` + `seedAU` ×2 (args from
   `StoreStart`), `sN`/`cN`/`cO`/`storeOrchShare` (D5). Then D7, the boots, `k8sBootNC_holds`.
Branch head: `b5b34417c7` + this notes commit. No WIP under /shared/tmp/k12/ (only the build log).

## K12b-20 (2026-11-30): the store's history through the seed phase; the pure `KOkD` not started (context budget)

Done, sorry-free, in `dist/StoreStart.lean` (`83342b89e4`):
- `shistOwn_one1`: `shistOwn_foreign1` with the entry's bound `((chgOf σa σb).map Prod.fst).filter (c.pfx <+: ·)).length ≤ 1`
  as the hypothesis (no `CfgD` needed); `chgOf_one_key K q`: a step keeping every other key's key-values gives that bound.
- Seed facts: `seedOp_kvs` (`putKv` at `σ.rev + 1`), `seedOp_hist` (compacted, base kept, `changes ++ [[ch]]`), `seedOp_kvs_other`,
  `seedOp_ext : KVExt σ (fk σ)`, `kvExt_trans`; `shistOwn_seed1`.
- `shistOwn_congr` (reads compacted/base/changes only), `shistOwn_catchup0` (foreign stretch, possibly empty, at a `KVExt`).
- `seeded_foreign k1 h1 h2 e1 hp e2`: from `seedInv_end`'s facts (and `seedQ`'s `KVExt σ₀ σ1`, `KVExt σ₀ σ2`), the stretches
  `σ₀ → σ1` and `fA σ1 → σ2` (as `changes.drop`) change no key under `regP`.
- `shistOwn_seeded c hcd k1 k2 h1 h2 e1 hp e2 hr : shistOwn c σ₀ ⊢ |==> shistOwn c (fB σ2)` (`hr : (fB σ2).rev < 2^63`).
Build of record (fk-lean1, at `83342b89e4`): `k8s.dist.StoreStart`, `k8s.all.TopLevelRobustness`, `k8s.dist.NodeLinked`: 13196 jobs, exit 0.

### START HERE (K12b-20 handoff)

1. The pure `KOkD c (seedSharedL r1 r2) (fInit _) (fB σ2) ∅ 0` via `kOkD_init` (needs `kvWf`, `kvWfHist`, `keysOkP`, `valsOkP`,
   `KRelH`, `hist.length = rev`). σ₀ is the boot state: `kvs = []`, `changes = [[]]`, `rev = 1`, `compacted = 0` (`bootSt_facts`); take
   these as premises. Plan: (a) pure `krelH_foreignN` (induction as `kOkD_foreign_aux`, over `krelH_foreign1`, `kvWfHist_foreign1`,
   `keysOkP_foreign`, `valsOkP_foreign`) ending at `foreignL^[n] h`; (b) `foreignL^[n] h = ⟨⟨h.st.items, rv+n⟩, h.hist ++ padL h.st.items
   (rv+1) (rv+n+1)⟩` (so `seedStepL` = n foreign steps then the seed's store); (c) `krelH_seed1` etc.: one seed put from `KRelH h σa`
   to `KRelH ⟨st', h.hist ++ [st']⟩ (fk σa)`, `st' = ⟨setItemL h.st.items (seedItem k rv), rv⟩` (patterns: `etcd3/Seed.lean`'s
   `krelS_st2`/`absK_seed`, `dec_v0A/B`); the same for `kvWfHist`/`keysOkP`/`valsOkP`; (d) the start at σ₀ with `seedInitL`;
   `uint.nat r1 = σ1.rev + 1`, `uint.nat r2 = σ2.rev + 1` from the wand. `OneChangeP (fB σ2)` from `seeded_foreign` + `seedOp_hist`.
2. Then `kInvD_alloc` (`shistOwn_seeded` + the above + `kInvD_alloc_of`), the wand (`seedInv_end`, `pendD_alloc`,
   `v := ⟨γ, γl, γp, seedSharedL r1 r2⟩`, `storeDoOk_of_StoreCodecLate`), then `k8s_start` (K12b-19 "`k8s_start`'s statement").
Branch head: `83342b89e4` + this notes commit. No WIP under /shared/tmp/k12/.


## K12b-21 (2026-11-30): the relation at the seeded state and `kInvD_alloc` done; the wand not started (context budget)

Done, sorry-free, in `dist/StoreStart.lean` (now imports `etcd3.SeedSharedDefs`):
- Pure: `foreignN n h` (n foreign steps; `foreignN_succ'`), `foreignL_iter` (closed form: items kept, rev `rv+n`, history
  `++ padL items (rv+1) (rv+n+1)`), `seedL h k` (one seed put on the model's history at `h.st.rv + 1`),
  `seedStepL_eq : seedStepL h k rv = seedL (foreignN (rv - h.st.rv - 1) h) k` (`a8c89d3d40`).
- `SeedOk c h σ := KRelH h σ ∧ h.hist.length = σ.rev ∧ kvWfHist c σ ∧ keysOkP σ ∧ valsOkP σ`; `seedOk_foreignN` (foreign
  revisions `m` → `foreignN m.length`), `seedOk_seed1` (a seed put of a workload key whose `v0` decodes to `(d, false)`),
  `seedOk_init` (σ₀ with `kvs = []`, `changes = [[]]`, `compacted = 0`), `seedOk_seeded` (seeds A then B, `seedInv_end`'s
  facts, `uint.nat r1 = σ1.rev + 1`, `uint.nat r2 = σ2.rev + 1`, `(fB σ2).rev + 1 < 2^63`), `kOkD_seeded`
  (`KOkD c (seedSharedL r1 r2) (fInit _) (fB σ2) ∅ 0`) (`b1557f73b3`).
- `oneChangeP_seeded`; `kInvD_alloc c hcd γs γsh E` (boot facts, seed facts, `r1`/`r2` facts, rev room,
  `1 + receiptBound GF ≤ 2^61`): `ghostVar γs ½ (pfxVH regP (fB σ2)) ∗ monoListLbOwn γsh (fB σ2).changes ∗ shistOwn c σ₀ ⊢
  |={E}=> ∃ γ, kInvD γ c (seedSharedL r1 r2) γs γsh σ₀ ∗ kStateD γ _ (fInit _)` (`4b5ebf3965`).
Build of record (fk-lean1, at `4b5ebf3965`): `k8s.dist.StoreStart`, `k8s.all.TopLevelRobustness`, `k8s.dist.NodeLinked`:
13196 jobs, exit 0.

### START HERE (K12b-21 handoff)

1. `storeOrchShare`'s wand (`DispatchDefs.lean:135`), at `Q k σ := token half ∗ seedQ …` (`seedAU`'s post): from `Q kA σ1`,
   `Q kB σ2` and the `r1`/`r2` facts: `seedInv_end` (needs `σ1.rev < σ2.rev` from `1 < r1 < r2`, and `hfB` =
   `seedOp_changes_prefix`) gives regP's owner half at `fB σ2` and the facts `kInvD_alloc` takes; the `monoListLbOwn` at
   `(fB σ2).changes` and `kvRoom`/rev room from `seedQ`; `shistOwn c σ₀` allocated at the start (it is `kInvD_alloc`'s premise);
   then `pendD_alloc` (`NoWrap ⟨seedSharedL r1 r2, []⟩`), `libState := pendDLib γl g0`, `v := ⟨γ, γl, γp, seedSharedL r1 r2⟩`,
   the triple by `storeDoOk_of_StoreCodecLate` (needs `lateOk … v`, `svcAddr`s, `mapCtx`); `uint.nat r2 < storeRevBound`
   from the rev room. Read `lateOk`/`StoreLate` (`StoreNodeShares.lean`) and `seedQ` (`SeedPhase.lean`) first.
2. `k8s_start` (K12b-19 "`k8s_start`'s statement").
Branch head: `4b5ebf3965` + this notes commit. No WIP under /shared/tmp/k12/ (only the build log).

## K12b-22 (2026-11-30): task (1) done: the store orchestrator's contract (`storeContract_alloc`); `k8s_start` not started (context budget)

Done, sorry-free:
- Gap found and filled (decided myself, internal): `storeOrchShare`'s codec triple was `{{ True }}`, but `StoreCodec.spec` needs
  `isPkgInit dist`, which no start can give (it exists only after initialization). `DispatchDefs`: the wand is now
  `storeContract c Q E addrsL P` with the triple under `P`, `storeOrchShare` carries it at `P := isPkgInit dist`;
  `storeContract_close` (`□P ∗ storeContract … P ⊢ storeContract … True`); `MainReady.wp_proof` closes it before `RunStore`.
  `RunStore.spec` (and every Spec file) unchanged (`3f09846446`).
- New defs module `dist/StoreOrchStart.lean`: `seedQK γc γA γB γsh σ₀ k σ` (the share's `Q`: token half ∗ `seedQ` at the
  key's flag), `seedQK_A`/`_B`; `change_countable_eq` (mvcc's two `Pos.Countable Change` instances, `InvIndex`'s and the
  API's, are `rfl`-equal: `SeedPhase`'s ghost state is elaborated at the first, `StoreStart`'s at the second; `rw [←
  change_countable_eq]` before framing); `storeContract_alloc wp_Do wp_StoreCodec c hcd γs γsh γc γA γB N σ₀ hk hch hc0 hb
  addrsL Hbud : inv N (seedInvBody γs γc (seedW γA γB γsh fA fB regP σ₀)) ∗ shistOwn c σ₀ ∗ mapCtx ∗ [∗list] svcAddr
  (storeSvcLate c γs γsh σ₀) ⊢ storeContract c (seedQK …) pendDE addrsL (isPkgInit dist)` (`be558499cc`).
Build of record (fk-lean1, at `be558499cc`): `k8s.dist.StoreOrchStart`, `k8s.dist.MainReady`, `k8s.all.TopLevelRobustness`,
`k8s.dist.NodeLinked`: 13201 jobs, exit 0.

### START HERE (K12b-22 handoff)

1. `k8s_start` (K12b-19 "`k8s_start`'s statement", D5, D6) in a new defs module `dist/Start.lean` importing `StoreOrchStart`,
   `server/ClusterStartD`, `CompactorShares`. Names found: `clusterStartDC` (`server/ClusterStartD.lean:484`, args per K12b-16 (1));
   `netProto_alloc E : ⊢ |={E}=> ∃ π, regCtx` (`GooseLang/Ext/Net/Proto.lean:606`); `addr_set_proto [π] E a P Q` (`:724`, per
   address; `svcAddr` = `addrProto a (reqP S a) (repP S)`, `remote/Defs.lean:419`); `mapCtx_alloc E addrs N hnd` (`remote/Defs.lean:535`,
   use `[] 0`: `ρ.bud a = none` everywhere, `Hbud`); `kvPfxP_alloc` (`KVPfxHist.lean:656`, pfxs regP/cwP/compactRevKey, gives
   `ghostVar γs ½ pfxV0`, `seedW_init` wants `pfxVH regP σ₀`: show equal at `kvs = []`); `seedW_init`, `seedInv_alloc` (N :=
   `client.kvClientN .@ s`), `seedAU` ×2 (AU mask `(⊤ \ srvRaftN) \ kvN` must contain `kvClientN`); `shistOwn c σ₀` (histAuth
   alloc, as `kInv_seed`); then `storeContract_alloc` at `c := storeCfgK kc0 cl0 K0 mt0 lt0 γh`.
2. Then D7, the boots, `k8sBootNC_holds`.
Branch head: `be558499cc` + this notes commit. No WIP under /shared/tmp/k12/ (only build logs).

## K12b-23 (2026-11-30): `k8s_start`'s statement elaborates (WIP, not committed); proof not started (context budget)

- Task (1), the two small facts, already exist: `pfxVH p σ₀ = pfxV0` at `σ₀.kvs = []` and `σ₀`'s changes all empty is
  `pfxVH_init h0 hc0` (`KVPfxHist.lean`, used inside `kvPfxP_alloc`); the seed AU's mask fact is
  `client.kvClientN_mask : ↑kvClientN ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN` (`client/v3/InvServerKV.lean:283`). Nothing to commit.
- `k8s_start`'s statement elaborates (checked with lean-check) in `/shared/tmp/k12/Start.lean.wip` (copy to
  `Proof/.../k8s/dist/Start.lean`; proof `sorry`). Forms decided (internal, defs tier):
  - `wp_Do : ∀ [ρ : RemoteGS], Do.spec_svc …` (the start allocates `ρS` itself; `storeContract_alloc` takes it at `ρS`).
  - **a `k8s.regAuth ∅` premise** (third wand): `cN`'s shared-machine arm needs `epOf ep Γ.kv _` at the section's
    `reg`, minted by `epOf_alloc` per endpoint (endpoints distinct: `WellFormed`'s Nodup of `memberAddrs`). The linking
    boot (`k8sBootNC_holds`) gets it by `regAuth_alloc` before choosing `reg := ⟨γ⟩` (as `k8s/all/Adequacy.lean:189`).
  - indices `W64 (Int.ofNat j)`; addresses `d.memberAddrs ++ d.storeAddrs ++ d.compAddrs`.
- Header gotchas: don't `open client` before `variable [sem : go.Semantics]` (it resolves to another `go`); a
  `[GoLocalContext]` variable on the `go_gctx` line made `go.Semantics` unresolvable for the specs. `clusterStartDC`
  needs `[GoLocalContext]`: add it next to `[sem]` as `etcd/dist/Start.lean:215` does, and recheck.
- Prefixes are `regP`, `cwP`, `cmpP` (not `compactRevKey`); `cN`'s pieces: `winvD_alloc` (writerShare), `cinvD_alloc`
  (cmpShare, one `CNamesD` for every compactor machine), `epOf_alloc`. Pattern for the prefix step: `etcd/dist/Start.lean`
  `pfx_start` (`:416`) and `bootSt_facts`.

### START HERE (K12b-23 handoff)

1. Copy the WIP to `dist/Start.lean`; fix the `GoLocalContext` placement; then the proof: steps 0–3 as `etcd_start`
   (`clusterStartDC d.cluster Hd.1 boot Hbf (by omega) .none (nomatch ·) true 0 (bootCfg_off …) (by simp [auth])`,
   `bootSt_facts`, `membersAt`, `kvInv_of_clusterFacts`); step 4: `kvPfxP_alloc` [regP, cwP, cmpP]; `netProto` is the
   section `π` (regCtx is a premise); `mapCtx_alloc` twice (`ρS : Input`, `ρC : Nat`, `[] 0`); `addr_set_proto` per address;
   `seedW_init`/`seedInv_alloc`/`seedAU` ×2 (mask `kvClientN_mask`, `pfxVH_init`); `shistOwn c σ₀` (histAuth alloc as
   `kInv_seed`); `storeContract_alloc`; `winvD_alloc`, `cinvD_alloc`, `epOf_alloc`; distribute shares by `nodeOf`.
   Split into helper lemmas (prefix step, store orchestrator share, compactor shares, node distribution) committed one by one.
2. Then D7 (BootBad), the boots over NodeLinked, `k8sBootNC_holds`, the Proof `TopLevelRobustness`, link/collection/tier/bounds.
Branch head: `253cd8a361` + this notes commit.

## K12b-24 (2026-11-30): `k8s_start`'s step-4 helpers, part 1 (`dist/StartParts.lean`); `k8s_start` not started

New defs module `Proof/.../k8s/dist/StartParts.lean` (imports `CmpInv`, `etcd3.InvP`, `StoreOrchStart`), sorry-free,
checked with `lean-check -a`:
- `pfx3_apart`, `pfx3Ok`, `pfx3_alloc γk σ₀ h0 hc0 E`: `etcdKV γk σ₀ ={E}=∗ ∃ γh γr γw γc, monoListLbOwn γh σ₀.changes ∗
  (regP share ∗ γr half pfxV0) ∗ (cwP share at okW ∗ γw half) ∗ (cmpP share at okC ∗ γc half)` (`0f669b51fb`).
- `cmpShares_alloc γk γh γw γc σ₀ (1 ≤ σ₀.rev) E`: Lb ∗ cwP part ∗ cmpP part ⊢ |={E}=> (∃ γ, writerShare γk γ) ∗
  ∃ γ, cmpShare γk γ (`0f669b51fb`).
- `seed_alloc γk γr γh σ₀ h0 hc0 E`: regP share ∗ γr half pfxV0 ∗ Lb ⊢ |={E}=> ∃ γc γA γB, inv (kvClientN .@ "seed")
  (seedInvBody γr γc (seedW γA γB γh fA fB regP σ₀)) ∗ the two `⧗ 1 -∗ AU` exactly as `storeOrchShare` (COMM
  `seedQK γc γA γB γh σ₀ k σ`) (`3b8fb30ca8`). Its inv is `storeContract_alloc`'s first premise at `γs := γr`,
  `γsh := γh`, `N := kvClientN .@ "seed"`.
- `shist_alloc mk hmk σ₀ h0 (σ₀.rev = 1)`: `⊢ |==> ∃ γh, shistOwn (mk γh) σ₀` (`62b9d38aea`): use
  `mk := storeCfgK kc cl K mt lt` (any values; `K` from `hV`, e.g. `inProcEtcd [] V`), `hmk := fun _ => rfl`.
Pitfall (cost two rounds): mvcc's two `Pos.Countable Change` instances. A statement elaborated in a k8s/dist file
carries the API instance; `SeedPhase`/`kvPfxP_alloc`/`winvD_alloc` the other. Symptom: `iframe` "cannot frame
ghostVar …"/`monoListLbOwn …`, or "IntoWand synthesis failed" on identical-looking terms. Fix: `rw
[← change_countable_eq]` on the goal first (done in `pfx3_alloc`, `cmpShares_alloc`, `seed_alloc`). Also `open
k8s_etcd3` (else `regP`/`seedOp` are auto-bound as variables), and unfold `seedQK` with `simp only [seedQK, ↓reduceIte]`
(rewriting `seedQK_A` inside an AU fails on the telescope).

### START HERE (K12b-24 handoff)

1. Remaining helpers: (b) `ρS`/`ρC`: `mapCtx_alloc E addrs 0 hnd` (`Net/.../lib/remote/Defs.lean:535`) at
   `ρS : Input` over `d.storeAddrs`, `ρC : Nat` over `d.compAddrs`, then `addr_set_proto` per address (svcAddr);
   (e') `epOf_alloc` per endpoint from `regAuth ∅` (`CompactorDefs.lean:299`); (f) the node distribution by
   `nodeOf` (pattern `etcd/dist/Start.lean` `distribute`, `nodes_of_sole`).
2. `k8s_start` (WIP `/shared/tmp/k12/Start.lean.wip`, now importing `StartParts`): steps 0–3 as `etcd_start`
   (`clusterStartDC … .none (nomatch ·) true 0 (bootCfg_off …)`, `bootSt_facts`, `membersAt_of_members`,
   `kvInv_of_clusterFacts`); then `pfx3_alloc` on the client half `etcdKV c.γk σ₀`; `seed_alloc`; `shist_alloc`;
   `storeContract_alloc` (needs `CfgD (storeCfgK …)`, `1 + receiptBound ≤ 2^61` from `Hrb`); `cmpShares_alloc`;
   assemble `clusterShare`/`storeOrchShare`/`cO`/`sN`/`cN` and distribute. Commit only sorry-free.
3. Then D7, boots, `k8sBootNC_holds`, Proof `TopLevelRobustness`.
Branch head: `62b9d38aea` + this notes commit. Build of record: in the STATUS entry.

## K12b-25 (2026-11-30): `k8s_start`'s step-4 helpers, part 2 (`dist/StartParts.lean`); `k8s_start` not started

New in `StartParts.lean`, sorry-free, checked with `lean-check -a`:
- `svcAddrs_set`, `svcs_alloc S E addrs` (`aed072b5c4`): `⊢ regCtx -∗ [∗list] addrUnset ={E}=∗ ∃ ρ, ⌜∀ a ∈ addrs,
  ρ.bud a = none⌝ ∗ mapCtx (ρ := ρ) (I := I) ∗ [∗list] a ∈ addrs, svcAddr (ρ := ρ) S a` (`mapCtx_alloc E [] 0`,
  `addr_set_proto` per address). Use twice: `(storeSvcLate c γr γh σ₀).toRSvc` over `d.storeAddrs` (ρS, `I := Input`),
  `compSvcG` over `d.compAddrs` (ρC, `I := Nat`); split the address list with `bigSepL_append`.
- `eps_claim γk recorded eps M hnd hM` (`aed072b5c4`): `regAuth M ⊢ |==> [∗list] ep ∈ eps, epOf ep γk recorded`;
  use at `M := ∅`, `recorded := fun _ => iprop(True)`, `eps := d.eps` (Nodup: from `Hd`'s last conjunct, the members'
  client addresses are a sublist of `memberAddrs`).
- `nodes_dist d hks hkc S C hS hC k` (`aed072b5c4`): `□ (S ∗ C) ⊢ [∗list] n ∈ List.range k, nodeShareK sN cN d (W64 n)`
  given `∀ a, S ⊢ sN d.storeW a ..` and `∀ c, C ⊢ cN c ..` (`hks := Hd.2.2.2.2.1.1`, `hkc := Hd.2.2.2.2.2.1.1`).
- `writer_readAu γk γ` (`bec827a988`): `writerShare γk γ ⊢ kvReadAu γk (fun _ => iprop(True))` (`kvPfxP_readAuH` at
  `cwP` over `winvD`, which keeps nothing): `clusterShare`'s `kvReadAu`, so the S8 decision to drop it from
  `AwaitCluster.spec`/`clusterShare` (coordinator note after K12a-7) is not needed for the start.
Form decided: `k8s_start` takes `Htb : threadBound GF ≤ 2 ^ 30 - 1` (in the WIP): `sN` needs it, `cO`/`cN` `≤ 2^30`.

### START HERE (K12b-25 handoff)

1. `k8s_start` (WIP `/shared/tmp/k12/Start.lean.wip`, statement with `Htb`; its proof comment lists the order):
   steps 0–3 as `etcd_start` (`clusterStartDC d.cluster Hd.1 boot Hbf (by omega) .none (nomatch ·) true 0
   (bootCfg_off …) (by simp [auth])`; `bootSt_facts`; `membersAt_of_members`; `kvInv_of_clusterFacts`; split the
   unset addresses `memberAddrs ++ storeAddrs ++ compAddrs`); `pfx3_alloc` on the client `etcdKV`; `shist_alloc`
   (`mk := storeCfgK kc cl K mt lt`, any `kc cl mt lt`, `K := inProcEtcd [] V` from `hV`); `seed_alloc`;
   `svcs_alloc` ×2; `storeContract_alloc (ρ := ρS)` (`CfgD (storeCfgK …)` should be `⟨rfl, rfl⟩`; `σ₀.compacted = 0`
   from `rev = 1`, `changes = [[]]`); `cmpShares_alloc`; `writer_readAu`; `eps_claim`; `nodes_dist`; members by
   `bigSepL_impl` (∃ c). Not yet checked: the pure side facts of `cN`/`sN` (`plainEndpoints d.eps` = `eps_plain Hd`,
   `d.eps.length < 2^32`, `Γ.kv.cmp = true`, `cret = 0` from `Hc`). Commit only sorry-free.
2. Then D7, boots, `k8sBootNC_holds`, Proof `TopLevelRobustness`.
Branch head: `bec827a988` + this notes commit.

## K12b-26 (2026-11-30): `k8s_start` proved (`dist/Start.lean`, sorry-free)

- Side facts (`StartParts.lean`, `65b6b82830`): `start_pure hd : plainEndpoints d.eps ∧ d.eps.length < 2^32 ∧ d.eps.Nodup ∧
  d.cluster.cfg.retention = W64 0` (Nodup: `eps_sublist`, the endpoints a sublist of `memberAddrs`); `storeCfgK_cfgD` (`⟨rfl, rfl⟩`);
  `compacted_boot` (`changes = [[]]`, `rev = 1` → `compacted = 0`). `Γ.kv.cmp`/`cret` come straight from `clusterStartDC`'s `Hc`.
- `k8s_start` (`0dcae64def`; new defs module `dist/Start.lean`, imports `etcd.dist.Start` for `bootSt_facts`): as the WIP's order.
  Form decided: the WIP's `hAs`, `hSE` premises were unused and are dropped. `#print axioms k8s_start`: no `sorryAx`.
- Pitfalls met (cost a round each): `c.view.kv` vs `c.γk` is not unified by `iexact`/`iframe`: `simp only [show c.view.kv = c.γk
  from rfl]` AFTER `iunfold clusterShare`/`storeOrchShare`/`sN`/`cN` (`rw` on the Iris goal hits the AU telescope's type check);
  `if W64 (Int.ofNat 0) = W64 0` and `wlShareK`'s `if`s: prove the unfolding as a pure `have h : X ⊢ orchShareK …` (`rw [show
  W64 (Int.ofNat 0) = W64 0 from rfl, if_pos rfl]; simp only [hks, ↓reduceIte]`) and `iapply h`; `BigSepL.bigSepL_mono` with an
  Iris proof: `refine BigSepL.bigSepL_mono ?_; intro k x _; iintro …` inside a `have`, not a `fun … => by iintro`; a `[∗list]` of
  `svcAddr` in a `have`'s premise was "not persistent" for `#`: box it (`□ [∗list] …`); `iintro %⟨-, h⟩` does not parse (`%h` then
  `obtain`); a `_` for `σ₀` before a `(by omega)` side goal leaves it a metavariable (pass `σ₀`); lc.sh reports can be stale until `-a`.
- Build of record: fk-lean1 `k12a_2026-11-29-20261130-102603` (Start, StartParts, `k8s.all.TopLevelRobustness`, `NodeLinked`,
  `MainReady`; 13223 jobs, exit 0). `etc/tier-check.py --check` ok (`Start` is defs).

### Remaining for `k8s_safe_nocrash` (Spec `k8s/dist/TopLevelRobustness.lean`, `k8s_robust_nocrash.spec`)

Pattern: etcd-dist's `BootSkel.lean` (129 lines), `BootBad.lean` (266), `BootDist.lean` (160), `TopLevelRobustness.lean` (209).
1. The skeleton (linking or defs): `K8sBootNC`/`K8sBootNCBad` (`EtcdBootNC`'s analogs over `machines d σs σo σn`) and
   `k8s_safe_nocrash_of_boot` (adequacy over `DistCrashNstepsBelow`, `machines_fsInit`-style facts) — ~150 lines, 1 session.
2. D7 `BootBad`: `¬ d.WellFormed` — the members alone by etcd-dist's start at `d.cluster` (class E, or its own malformed branch
   when `d.cluster` is malformed), the orchestrator and client machines exit (`MainDeployment`/`NodeDeployment`: `err ≠ nil`
   → return, posts need no share) — reuse etcd-dist's member arm; ~150-250 lines, 1 session.
3. The boots over the linked results: member boot (`server.member_boot_dist` at `etcdDistGF`, unchanged), orchestrator boot
   (`MainDeployment` over `MainReady.wp_proof` + `NodeLinked`'s `wp_RunCompactor`/`wp_StoreCodec`, share `orchShareK cO`),
   node boot (`NodeDeployment` over `wp_StoreNode`/`wp_CompactorNode`, share `nodeShareK sN cN`) — ~150 lines, 1 session.
4. `k8sBootNC_holds`: case split on `d.WellFormed`; True: `regAuth_alloc` (as `k8s/all/Adequacy.lean:189`) before fixing
   `reg`, then `k8s_start` (its `wp_Do` from the remote library's linked `Do`, `wp_StoreCodec` from `NodeLinked`, `Hrb ≤ 2^48`,
   `Htb ≤ 2^30 - 1`, `hV` from the GF's facts), distribute the shares to the boots of (3); False: (2) — ~150 lines, 1 session.
5. Proof `TopLevelRobustness.lean` (`theorem k8s_safe_nocrash : k8s_robust_nocrash.spec`), `etc/tcb-collections/k8s-dist.txt`,
   gen-link/tier/bounds baselines, `etc/tcb-report.py --collection … --check --update` — ~0.5 session.
Estimate: 4-5 sessions of this size (K12b-sized). Risks: `GF` instantiation at `etcdDistGF` (the GF facts `threadBound ≤
2^30 - 1`, `receiptBound ≤ 2^48` must hold there; check first) and the deployment's machine list order vs `machines d …`.

### START HERE (K12b-26 handoff)

1. Check the GF bounds first: `etcdDistGF`'s (or the k8s deployment's GF) `threadBound ≤ 2^30 - 1` and `receiptBound ≤ 2^48`
   (`k8s_start`'s `Htb`, `Hrb`); if they fail, report (a GF or statement change).
2. Then (1)-(5) above, in order; each as its own committed module, sorry-free.
Branch head: `0dcae64def` + this notes commit. WIP copy of `Start.lean`: `/shared/tmp/k12/Start.lean.wip` (= committed).

## K12b-27 (2026-11-30): the GF bounds hold; skeleton `BootSkel.lean`; STOP: the shares are not start-transportable

### (1) The GF bounds (`k8s_start`'s `Hrb`, `Htb`): **numerically yes**
- The statement instantiates `etcd_dist.etcdDistGF` (the bridge `Net.robust_of_distBootILT (GF := etcdDistGF)`, as
  etcd-dist). `receiptBound` is a field of the GLOBAL ghost state (`GooseGlobalGS.goose_receiptGS`, Perennial
  `GooseLang/Lifting.lean:731`): the start update gets `receiptBound etcdDistGF ≤ etcdSteps = 2 ^ 48` (`K8sBootNC`'s
  hypothesis, from the bridge's `receiptBound GF ≤ bound`), exactly `Hrb`.
- `threadBound` is a field of the LOCAL ghost state (`GooseLocalGS.goose_threadGS`, `Lifting.lean:747`: per machine,
  per generation). Every machine's boot WP (`Net.DistBootWpSLT etcdThreads …`, `DistBridgeExts.lean:239`) gets
  `threadBound GF = etcdThreads = 2 ^ 28 ≤ 2 ^ 30 - 1`. So `Htb` holds on every machine.

### The finding (a design step false in Lean): `k8s_start`'s shares cannot be the boot's `Ps`
- The start update (`K8sBootNC`, as `EtcdBootNC`) has only `GooseGlobalGS`; there is no `threadBound` there. Each
  machine's boot WP is proved for EVERY `hG : HeapGS` whose global part is the start's (`DistBootWpSLT`: `∀ hG,
  hG.goose_globalGS = G → …`), its local part (heap, thread tokens) the machine's own. etcd-dist's shares
  (`startShares`, `etcd_start`) are written over `Gg : GooseGlobalGS` only, so this never arose.
- `k8s_start` is stated under one `hG : HeapGS`, and its shares depend on `hG`'s LOCAL part: `orchShareK` (store
  arm) → `storeOrchShare` → `storeContract` holds a Hoare triple `{{ isPkgInit dist }} StoreCodec #() {{ … }}`
  (`DispatchDefs.lean:139`), a WP at `hG`'s heap; `sN`/`cN`/`cO` hold `⌜threadBound GF ≤ …⌝` at `hG`. Applied at a
  start-chosen `hG₀ = ⟨G, L₀⟩`, the triple is about `L₀`'s heap, not the orchestrator machine's: unusable.
- Options:
  A. (recommended) Restate `k8s_start` as an internal lemma under `GooseGlobalGS` whose conclusion is
     `∀ L : GooseLocalGS GF, ⌜L.goose_threadGS.threadBound ≤ 2 ^ 30 - 1⌝ → <the same shares at ⟨G, L⟩>` (Iris
     ∀-intro keeps the spatial context, so the non-persistent pieces — AUs, `shistOwn`, member shares — stay). Proof:
     the same updates first (all global: cluster start, prefixes, seeds, services, compactor shares, `epOf`), then
     `iintro %L %hT` and the share constructions (`storeContract_alloc` is an entailment taking `wp_Do`/
     `wp_StoreCodec` at `⟨G, L⟩`; `wp_StoreCodec`, `wp_Do` taken for every `hG` over `G`). `Ps i := ∀ L, ⌜…⌝ →
     share`; each boot instantiates `L := hG'.goose_localGS` (`hG' = ⟨G, hG'.goose_localGS⟩` by eta). No spec text
     changes. ~1 session (mostly re-threading `k8s_start`'s instance arguments).
  B. Make the shares local-free: drop the codec triple from `storeContract` (the orchestrator's boot builds it from
     the linked `wp_StoreCodec`/`wp_Do`) and the `threadBound` conjuncts from `sN`/`cN`/`cO` (the boots supply
     `threadBound = etcdThreads`). Touches `RunStore.spec`'s/`MainReady`'s/`StoreNode`'s proofs; more work.
- The member shares (`memberShareD (G := hG.goose_globalGS)`) are global already.

### (2) The skeleton: `dist/BootSkel.lean` (`cee2558536`), sorry-free, checked `-a`
`machines_fsInit`, `Deployment.WellFormed.addrs` (members' addresses valid from `d.cluster.WellFormed`'s `addrs`),
`BootPremises`, `K8sBootNC` (start from `memberAddrs ++ storeAddrs ++ compAddrs` unset), `badAddrs d` (the cluster's
addresses when `d.cluster.WellFormed`, else none; `badAddrs_ok`), `K8sBootNCBad` (form decided: also a start update,
from `badAddrs d` unset, with `BootPremises`, so D7 can boot the members by etcd-dist's start when only the k8s part
is malformed), `k8s_safe_nocrash_of_boot` (cases on `d.WellFormed`, bridge at the matching addresses). Tier: defs.
Build of record: fk-lean1 `k12a_2026-11-29-20261130-112732` (BootSkel, `k8s.all.TopLevelRobustness`; 12955 jobs, exit 0).

### START HERE (K12b-27 handoff)
1. Coordinator decides option A or B above. Under A: `k8s_startG` (new, beside `k8s_start` in `dist/Start.lean`, or
   replacing it) and the boots' `L := hG'.goose_localGS` instantiation.
2. Then D7 (`K8sBootNCBad`: members by etcd-dist's start/member boot at `d.cluster` when it is well-formed, its
   malformed branch otherwise; k8s machines return), the boots, `k8sBootNC_holds`, the Proof `TopLevelRobustness`.
Branch head: `cee2558536` + this notes commit.

## K12b-28 (2026-11-30): STOP: option A (`k8s_startG`) is false in Lean as designed

### What was tried
- `k8s_startG [G : GooseGlobalGS] (L₀ : GooseLocalGS GF)`: run `k8s_start`'s updates at `hG := ⟨G, {L₀ with goose_go_local_context
  := lctx}⟩` (the section takes `[lctx : GoLocalContext] [sem : go.Semantics]`: `go.Semantics` depends on the local context, so each
  share is at `⟨G, {L with goose_go_local_context := lctx}⟩`, `putget/Defs.lean`'s `heapAt` form; a boot destructures `L` and substs its
  `hL`, as `etcd/dist/BootBad.lean`), then per machine `∀ L, ⌜threadBound ≤ 2^30-1⌝ → share` (per conjunct of the big-seps: `∀ L` does not
  distribute over `∗`). WIP: `/shared/tmp/k12/Start.lean.wip28` (statement elaborates; proof errors below); with the defeq tests:
  `/shared/tmp/k12/Start.lean.wip28-tests`.
- `L₀` exists: `dist/LocalDummy.lean`'s `localDummy : GooseLocalGS etcdDistGF` (AllG + default names; committed, checks).

### The finding
`k8s.StoreCfg GF Obj` (`Store.lean:68`) is a structure indexed by `[HeapGS]` (its `S : ObjSpec`, `Contract.lean:170`, has the heap
predicate `objAt` and `newObj`). The start's store objects are therefore terms at `L₀`, not at a machine's `L`:
- `mk γS : StoreCfg (hG := ⟨G,L₀⟩)`: rejected where `storeContract_alloc (hG := ⟨G,L⟩)` takes a `StoreCfg (hG := ⟨G,L⟩)` (different types);
- the store service `storeSvcLate (mk γS) …` (one `RSvc`, registered by `svcs_alloc` at the start, read by `sN` on every API-server
  machine): `svcAddr S₀ a ⊢ svcAddr S_L a` by `.rfl`: `whnf` timeout at 3M heartbeats;
- `shistOwn (storeCfgK … γS) σ` (`histAuth c.γh σ ∗ oneKeyRevs c σ.rev`): the elaborator accepts `.rfl`, the kernel times out;
- the seed AUs (`seedQK`), `writerShare`/`cmpShare`/`epOf`: `iexact`/`iframe` refuse them (transparency); `writerShare` by `.rfl` passes.
Semantically these predicates look global (`cachedObjOk`, `kInOk`, `kInvD` use `c` through its names and prefix), but no proof in Lean
can move them from `L₀` to `L` cheaply. K12b-27's analysis (only `storeContract`'s triple and the `threadBound` facts depend on `L`) missed
that the store's configuration type itself is `HeapGS`-indexed.

### Options
1. (recommended if the store vocabulary can take it) **A global store configuration for what crosses machines**: split `StoreCfg`
   into its global part (`γh`, prefixes, `K`'s ghost names, the codec's pure part: what `shistOwn`, `kInvD`, `storeSvcLate`,
   `cachedObjOk`, `versionAt` read) and the local `ObjSpec`; restate the shared predicates over the global part. Large: K10's store
   vocabulary and its proofs (`StoreInv`, `StoreDo`, `StoreFar`, `Calls`, `Cache`, `Inv`), all internal (no spec text if `RunStore.spec`'s
   form is kept via the projection). Several sessions.
2. **Propositional transport lemmas**: per shared predicate, unfold until `c` occurs only through projections of `storeCfgK` (`.γh`,
   `.pfx`, …), rewrite them (`rfl` lemmas), close with `.rfl` on the global leaves (as `writerShare`). Mechanical but the service's
   chain is deep (`storeSvc`, `storeUpdLate`, `lateOk`, `kInvD`, `storeUpdD`, `srvAnsOk`, `k8setcd3S.ioOk`, `cachedObjOk`,
   `versionAt`); the `RSvc` equality needs `funext` + `propext`-free IProp equalities of each field. Unknown size; the kernel timeouts on the
   simplest case suggest the unfolding must stay explicit everywhere.
3. **Option B** (K12b-27): shares local-free — but the store service's `RSvc` is still built from a `StoreCfg`, so B needs (1) as well.
No commit changes a spec, statement, axiom or trusted text.

### Committed (K12b-28)
- `StartParts.lean`: `node_dist` (one client machine's `nodeShareK`), `nodes_dist` now by it (statement unchanged).
- `dist/LocalDummy.lean` (defs): `localDummy`.

### START HERE (K12b-28 handoff)
1. Coordinator decides among options 1-3 above (or another way to give the start's store objects a machine-independent type).
2. Under option 1 or 2, resume `k8s_startG` from `/shared/tmp/k12/Start.lean.wip28` (its statement elaborates; the distribute step is
   written, only the transports are missing), then D7, the boots, `k8sBootNC_holds`, the Proof `TopLevelRobustness`.
Branch head: K12b-28's commit.

## K12b-29 (2026-11-30): global/local design (design only; experiments in `/shared/tmp/k12/ScratchK29.lean`, not committed)

### Top finding: the store service's slot update reads the far side's heap (semantic, not a transport cost)
`storeUpdLate` (`dist/StoreNodeShares.lean:69`) passes `srvAnsOk c0 v.g0` as `storeUpdD`'s `factsOf`/`srvOk`
(`PendD.lean:428`). `srvAnsOk` (`StoreDo.lean:128`) holds `(k8setcd3S g0).ioOk (boxIn x) (boxOut y)`
(`etcd3/MDefs.lean:411`) → `rawOk` (`etcd3/RawOk.lean:78`) → `respRep` (`correctness/Defs.lean:209`) → `deepRO`, and
`wrawOk` → `evsRO`: points-to facts about the API server's Go output `y` on ITS heap. The registered `RSvc` is one term
for the dialer (orchestrator) and the far side (API server), so no choice of `L₀` makes it provable at the far side:
K12b-28's options 1 and 2 cannot work for the service as it stands. Checked: `(k8setcd3S (hG := heapAt G L₀) g0).ioOk i o
= (… L …).ioOk i o` and `rawOk` across L are rejected at once by `rfl` (E3, E3c: a genuine dependence, not a timeout).
(The K10 store proofs never met this: each was proved at one `hG`; only the composition at two machines needs one term.)
**The dialer never uses the heap part**: `storeDoOk`'s facts are `soFacts`/`ansPost` (`StoreDo.lean:111,121`: pure
`storeIoOk` + `cachedObjOk`, ghost), reached by `srvAnsOk_soFacts` (`StoreDo.lean:211`). No Spec file mentions
`srvAnsOk`/`storeUpdLate`/`storeSvcLate` (`Spec/.../k8s/etcd3/Serve.lean` and `runWatchD.lean` mention only `kInvD`).
So the fix is internal: no top-level statement, exported spec, remote-library or trusted text changes.

### The pattern in the existing distributed proofs
- (c) The remote library: `RWire`/`RSvc` are indexed by `GF` only (`Net/Proof/.../lib/remote/Defs.lean:92,128`);
  `svcAddr` is over `[Gg : GooseGlobalGS]` (`:236`, `:419`). `ivAt`/`ovAt` may read memory (doc `:85-91`): they are the
  PER-MACHINE values; a service's protocols read only its bytes and its `upd`. So the `upd` (and anything an invariant
  or saved predicate allocated at the start holds) must be a closed term over the global GS.
- (a) etcd-dist's writer service (`etcd/dist/client/WriterWire.lean`): `writerWireG` (`:133`, values `True`, bytes
  only), `writerSvcG` under `Gg` (`:210`) whose `upd` (`wP`/`wQ`, `:197-207`) is over `Gg`; the machine's `writerSvc`
  under `hG` (`:229`) with heap-reading values (`writerWire`, `:148`, `sl ↦*□`); `svcAddr_writerSvc` by `rfl` at ONE
  `hG` (`:241`); `kmInvG` (`:188`) the invariant's body under `Gg`, `kmInv_eq_G` by `rfl` (`:233`); the start's share
  `writersShare` (`:217`) and `startShares` (`etcd/dist/Start.lean:146`) are over `Gg` only. Never a cross-L defeq.
- (b) putget (`etcd/dist/putget/Defs.lean`): `heapAt G L lctx := ⟨G, {L with goose_go_local_context := lctx}⟩`
  (`:52`); an invariant is allocated under `G` with its body written out, then `∀ L, putGetInvK (hG := heapAt G L lctx)`
  by `iunfold putGetInvK; iexact Hinv` (`:105-127`): the "∀ L at the allocation" form, cheap because the body's leaves
  are `Gg`/`GF`-level.
- (d) The compactor (K12b-2): `compWireG`/`compSvcG` (`k8s/dist/CompactorWire.lean:311,325`; `compQ` pure, `:322`),
  the machine's `compSvc` (`:347`), `svcAddr_compSvc` by `rfl` (`:351`). The same as (a); it needed no config.

### Why K12b-28's transports timed out, and what is cheap (experiments, `lc.sh -a`, kernel included)
- E1 `histAuth (hG := heapAt G L₀) γ σ ⊢ histAuth (hG := heapAt G L) γ σ := .rfl`: passes (fast).
- E2a a key-indexed copy `shistOwnK γh pfx σ` (body of `shistOwn` with `c.γh`, `c.pfx` replaced by arguments), across
  `L₀`/`L` by `.rfl`: passes; whole file 10.7 s including imports.
- E2b `shistOwn (storeCfgK … γS) σ = shistOwnK γS (go!"/registry" ++ go!"/objs") σ` at ONE `hG := heapAt G L`: `rfl`
  passes.
- E5 `storeSvcG upd` (an `RSvc` with values `True`, `storeSvc`'s bytes, `unkAns`, `encUnk`, `upd`) under no `HeapGS`:
  `svcAddr (storeSvcG upd) a = svcAddr (storeSvc upd).toRSvc a := rfl` at one `hG`: passes.
- So the timeouts came from comparing `storeCfgK`'s field `S := driverSpec` (`ObjSpec`, `Contract.lean:170`: `objAt`,
  `newObj`, heap) at `L₀` against `L`, not from `hG` itself: section-variable `hG` arguments that the body never uses
  are cheap for the kernel. A shared predicate whose arguments are L-free moves across L by `.rfl`.

### Recommended change (internal; no Spec text)
1. **R1, the heap-free slot update** (~0.5 session; `dist/StoreNodeShares.lean`, the far side's uses in
   `StoreFar`/`StoreShares`/`StoreDoOk`, `storeDoOk_of_DoLate`): `storeUpdLate`'s `factsOf x o := ∃ oc, soFacts c0 g0 x
   oc o` and `srvOk := soFacts c0 g0`; the far side, which gets `srvAnsOk` from `Serve.spec`'s post (`srvAnsOk_of_serve`),
   converts by `srvAnsOk_soFacts` before handing it to `Φ`; the side lemmas of `storeDoOk_of_Do_upd` (identity,
   `srvAnsOk_unk`) become their `soFacts` forms (`srvAnsOk_unk` is proved through `soFacts` already).
2. **R2, a store key** (~1-1.5 sessions): `StoreKey GF` (L-free: the codec's pure part `ObjCodec DObj` (for
   `c.abs`), `pathPrefix`, `resourcePrefix`, `γh`) and `@[reducible] def StoreCfg.key c`; `StoreCfg` and `ObjSpec` do
   NOT change. Each predicate reachable from a start-registered or start-allocated term gets a key form `PK … k …`
   (same section, same body over `k`), and the config form is redefined `P c := PK c.key` (or kept with an `rfl`
   lemma `P_eq_K`, E2b's form, if redefining breaks `unfold`s): `kInvD`/`kInvDBody`/`KOk` (a `Prop` structure over
   `StoreCfg`: its key form), `shistOwn`/`oneKeyRevs`, `versionAt`/`StoreCfg.abs`, `cachedObjOk`, `cachedIn`/`kInOk`/
   `storeInOk`, `soFacts`/`ansPost`, `lateOk`, `storeUpdLate`; and `storeSvcG` (E5's) as the registered service, with
   `svcAddr_storeSvcLate : svcAddr (storeSvcG (storeUpdLateK …)) a = svcAddr (storeSvcLate c0 …).toRSvc a := rfl`
   (the compactor's form). `Serve.spec`'s text (`kInvD γ c …`) is unchanged; its meaning is unchanged (a definition
   below it delegating to an equal body): coordinator to confirm that this is not a spec change.
3. **R3, `k8s_startG`** (~1 session, resumes `/shared/tmp/k12/Start.lean.wip28`): the start's shared terms use the key
   forms at `kS := ⟨…, γS⟩` (a literal or variable, never `mk γS` = `storeCfgK …` at `L₀`); each machine's share
   (`∀ L, … at heapAt G L lctx`, per conjunct as in wip28) gets them by `.rfl` (key forms, E2a) or, for an allocated
   invariant, by putget's `iunfold; iexact`; the boots' config forms by `P_eq_K` at their own `hG`. `sN` keeps its
   text if (R2) redefines through the key (its `storeCfgK kc0 … γh` at the machine's own `hG` has key `kS`).
- **Option 2 (deep transports) is avoided**: with L-free arguments the `.rfl` is immediate; a full `Gg` re-sectioning
  (writer pattern, `…G` forms under `GooseGlobalGS`) is the fallback per predicate if one `.rfl` is slow, but the leaves
  (`histAuth`, `kvSeen`, `pendDLib`, `etcdKV`, …) are `HeapGS`-sectioned too, so a full `Gg` copy cascades: not
  recommended first.

### Reusable from K12b-28
`dist/LocalDummy.lean` (`L₀`); wip28's statement (`heapAt` form, per-conjunct `∀ L`, the distribute step);
`node_dist`/`nodes_dist`; `svcs_alloc`/`svcAddrs_set` (already `Gg`-generic over any `RSvc`). To replace: every
`mk γS` in a shared term.

### Risks
- Untested `.rfl` sizes: `kInvDBody` (with `KOk`, `run (k8setcd3S g0).M`: a projection of a structure with a heap field,
  `rep`; E3 shows the projection `ioOk` does not reduce by `rfl` across L, so `M` may need the same: define `kSpecM g0 :=
  linkv.pM (kSpec g0) decOp` and use it in `kInvDBody` instead of `(k8setcd3S g0).M`), `storeUpdD`'s `linAUD` (`fupd`
  masks: global), `pendCtxD`.
- The seed AUs (`seedQK`), `cmpShare`, `epOf` (K12b-28: `iexact`/`iframe` refuse): if they take `mk γS` they need the
  key form too; otherwise use `exact .rfl`-based conversions (`iexact` works at reducible transparency only).
- `soFacts` still holds `cachedObjOk c (objOfL y)` (ghost: `versionAt` over `γh`, `c.abs`): fine with R2's key form;
  check that no other conjunct of `ansPost` reads the heap (none by inspection: all `⌜…⌝`).

### START HERE (K12b-29 handoff)
1. Coordinator: approve R1 (internal fix of the slot update; no Spec text) and R2's form (key forms; `Serve.spec`'s
   `kInvD` delegating to `kInvDK`).
2. R1 first (it is independent of K12 S8 and makes the store service globalizable), then R2, then R3.

## K12b-30 (2026-11-30): R1 done; R2 groups 1-4 (key forms) done

Decided by etcd-grove-03 (2026-11-30): R1, R2 approved (brief of K12b-30).

- **R1** (`bb30b42bff`): `storeUpdLate`'s `factsOf`/`srvOk` are `srvFacts` (`StoreDo.lean`), not `srvAnsOk`.
  Form decided: `soFacts` alone does NOT suffice: `Hunk` (`srvAnsOk_unk`) needs `x.Kind' ≠ 5 → y.WFailed' = false`,
  which `ansPost` lacks (and `ansPost` is `storeDoOk`'s text, so it is not changed). `srvFacts c g0 x oc o := ∃ y,
  ⌜ofOut⌝ ∗ ⌜that fact⌝ ∗ ansPost …`: heap-free. Lemmas `srvAnsOk_srvFacts`, `srvFacts_soFacts`, `srvFacts_unk`;
  `storeDoOk_of_Do*`'s `Hsrv` targets `soFacts`; `storeDo_post_known` takes `soFacts`; the far side
  (`storeServe_op`) converts `Serve`'s `srvAnsOk` by `srvAnsOk_srvFacts`.
- **R2** (`a02a9be1e5`, `9a86f4d4e8`): `dist/StoreKey.lean` (imports `StoreNodeShares`; nothing imports it yet; no
  existing definition changed, so nothing rebuilt): `k8s.StoreKey Obj` (`C : ObjCodec Obj`, the two prefixes, `γh`;
  no `GF`), `StoreKey.pfx`/`.abs`, `@[reducible] StoreCfg.key c := ⟨c.S.toObjCodec, …⟩`; key forms with their
  equations `P_key : P c … = PK c.key …`: `versionAtK`, `kvWfK`, `kvWfHistK` (`k8s`); `oneKeyRevsK`, `shistOwnK`,
  `cachedObjOkK`, `cachedInK`, `kInOkK` (`k8s_etcd3`); `ansPostK`, `soFactsK`, `srvFactsK`, `storeInOkK`, `KOkDK`
  (a structure: `KOkD_key` by `propext`), `kInvDWK`/`kInvDVK`/`kInvDBodyK`/`kInvDK` (by unfolding + `simp only`),
  `lateOkK`, `storeUpdLateK` (`k8s_dist`). All `rfl` but `KOkD`'s and the four that rewrite through it.
  `kInvDBody` uses `pMF g0 decOp`, not `(k8setcd3S g0).M`: no `kSpecM` needed.
- **Cross-L checks** (`/shared/tmp/k12/ScratchK30.lean`, not committed; `lc.sh -a`, kernel included): every key form
  above at `heapAt G L₀` ⊢ at `heapAt G L` by `.rfl`, and `(storeCfgK … K₀ …).key` at `L₀` = `(storeCfgK … K …).key`
  at `L` by `rfl`: whole file 6.4 s with imports, each instant. **No slow conversion**: no writer-style copy needed.
- **Hazard found**: two `Pos.Countable Input` instances (`k8s_etcd3.Input.countable`, `Inv.lean:77`;
  `k8s_dist.Input.countable`, `StoreWire.lean:98`); a term over `GMap Nat Input` elaborated where both are in scope
  picks the dist one, which the kernel compares with the etcd3 one only by unfolding (a `whnf` timeout in `kInvDW_key`).
  `StoreKey.lean`'s `kinv` section uses `attribute [local instance high] k8s_etcd3.Input.countable`; R3's start file
  must do the same where it writes `ghostMapAuth`/`ghostMapElem` over `Input` (or use the key forms only).
- `Serve.spec`'s text: unchanged (`git diff 6df9847bfc -- Spec 'Proof/**/TopLevel*'` empty); no definition it
  names changed.

### START HERE (K12b-30 handoff)
1. `storeSvcG` (K12b-29's E5, the global service: values `True`, `storeSvc`'s bytes, `unkAns`, `encUnk`, the update)
   in `StoreKey.lean`, with `svcAddr (storeSvcG (storeUpdLateK k …)) a = svcAddr (storeSvcLate c0 …).toRSvc a` at one
   `hG` (`rw [storeUpdLate_key]` first, then `rfl`, as `svcAddr_compSvc`).
2. R3 (`k8s_startG`, resume `/shared/tmp/k12/Start.lean.wip28`): every `mk γS` in a shared term becomes a key form at
   `kS : StoreKey DObj := ⟨driverCodec, go!"/registry", go!"/objs", γS⟩`; each machine's share by `.rfl`; its
   config forms by the `…_key` equations at its own `hG`; mind the `Input` countable hazard above.
3. Builds: leaves `k8s.dist.{StoreKey,StoreNode,NodeLinked,RunStoreLinked,Start}`, `k8s.all.TopLevelRobustness`
   built on fk-lean1 at `9a86f4d4e8` (exit 0; fk-lean1 has 21 GB free).

## K12b-31 (2026-11-30): `storeSvcG`; R3 STOP: the start's endpoint claims (`epOf`) are machine-local

### Committed
- `fbd15501bb`: `dist/StoreKey.lean`: `storeSvcG upd : RSvc GF Input SOut` (section `[GooseExts] [GoGlobalContext]`,
  no `HeapGS`: values `True`, `storeSvc`'s bytes, `unkAns := False`, `encUnk := []`, `upd`) and
  `svcAddr_storeSvcLate : svcAddr (storeSvcG (storeUpdLateK c0.key …)) a = svcAddr (storeSvcLate c0 …).toRSvc a`
  (`show` the `storeSvc` form, `rw [storeUpdLate_key]`, `rfl`).

### R3: what works (WIP `/shared/tmp/k12/Start.lean.wip31`, a full `dist/Start.lean` replacing `k8s_start`; not committed)
- After `shist_alloc`: `kS : k8s.StoreKey DObj := ⟨driverCodec, go!"/registry", go!"/objs", γS⟩`, `hk0 : (mk γS).key = kS := rfl`;
  `svcs_alloc` registers `storeSvcG (storeUpdLateK (hG := hG) kS γr γh σ₀)`.
- `cSvcAt L a`: the registered service's `svcAddr` ⊢ the machine's `storeSvcLate cL …` at `L`
  (`cL := storeCfgK default default (inProcEtcd [] V) default default γS` at `heapAt G L`; `svcAddr_storeSvcLate` at `L`,
  `rw [hkL]`, `Eq.subst … .rfl`). Used by orchestrator 0 (`bigSepL_mono`) and by `hS` (`sN`).
- Orchestrator 0 at `L`: `shistOwn (mk γS) σ₀` (at `L₀`) → `shistOwn cL σ₀` (both `shistOwn_key`, rewrite the keys to `kS`,
  `.rfl`); `storeContract_alloc (hG := hGL) … cL` takes the seed invariant `Hinv` (L₀) by `iframe` as is; the seed AUs by
  `cAu : (letI := hG; AUs) ⊢ AUs := .rfl` (explicit `IProp GF` ascriptions needed). `writerShare`/`cmpShare` in `hC` the same way.
- Checked: with the last step (`cN`'s `epOf`) replaced by `sorry`, the whole file elaborates and kernel-checks, fresh, in 5.6 s
  (`lc.sh -a`). The `Input` countable hazard did not bite (no `ghostMap` over `Input` is written in the start).

### The stop: `cN`'s `epOf` cannot move from `L₀` to a machine's `L`
`cE : (letI := hG; □ [∗list] ep ∈ d.eps, epOf ep c.γk _) ⊢ (… at heapAt G L) := .rfl`: `whnf` timeout. Not a cost problem:
`epOf ep γk rec = epClaim ep (compactorFor γk rec)` (`k8s_io/.../etcd3/CompactorDefs.lean:290`) claims a saved predicate whose
content `isCompactor c cl …` holds points-to facts on the heap, and the heap's ghost state is local (`GooseLocalGS.goose_na_heapGS`).
The start's claims (from one `regAuth ∅` at `L₀`, `eps_claim`) are about `L₀`'s heap: false for the compactor machine.
This is the wip28 design (`regAuth ∅` in `k8s_startG`'s statement), not `CompactorShares`' header, which already says the claims
are made "once at the machine's boot from its own `regAuth ∅`". Go agrees: `StartCompactorPerEndpoint`'s registry is a
per-process package variable.

### Options
1. (recommended) **Per-machine registry**: drop `regAuth ∅` and `eps_claim` from `k8s_startG`; the client machines' share
   becomes `∀ L, ⌜tb⌝ → ∀ (reg : CompactorRegistry), regAuth (reg := reg) ∅ ==∗ nodeShareK (reg := reg) sN cN d n` (or the
   `epOf` conjunct leaves `cN` for a boot-made fact of machine `compactorMachines - 1`); each machine's boot allocates its
   registry by `regAuth_alloc` before fixing `reg` (as `k8s/all/Adequacy.lean:190` does). To check first: whether `sN`/the
   store service read `reg` (their sections declare `[reg]`; `kInOkK` does not take it, `kInOk_key` does); if the registered
   `storeSvcG (storeUpdLateK …)` mentions `reg`, the orchestrator's and the API servers' `reg` must coincide or it must be
   removed from those definitions.
2. Global claims with heap-free content: not sound for the Go registry (per process) and `isCompactor` is heap-based: rejected.

### START HERE (K12b-31 handoff)
1. Coordinator decides on the `epOf` design (option 1 recommended); it changes `k8s_startG`'s internal statement and the
   boots' (D7) duties, no spec text.
2. Then resume from `/shared/tmp/k12/Start.lean.wip31`: everything but the `cN`/`epOf` part checks.

## K12b-32 (2026-11-30): `k8s_startG` proved (R3), per-machine compactor registries

Decided by etcd-grove-03 (2026-11-30): option 1 of K12b-31.

### The `reg` check (done first)
`#check` of the start's terms: `storeUpdLateK`, `storeSvcG`, `sN`, `cO`, `clusterShare`, `nodeShareK`, `seed_alloc`,
`cmpShares_alloc`, `shist_alloc`, `pfx3_alloc`, `writer_readAu`, `shistOwn` take no `CompactorRegistry`; `cN`, `epOf`, `eps_claim`,
`storeOrchShare`, `orchShareK`, `node_dist`, `storeContract_alloc` (through `isPkgInit` of `k8s/dist`) and `StoreCodec.spec` do.
So the registered service is registry-free and the registries need not coincide across machines.

### Committed: `fe2b59be25` (`dist/Start.lean`, replacing `k8s_start`; sorry-free, `lc.sh -a`, tier ok)
`k8s_startG`: no `regAuth ∅` premise, no `eps_claim` at the start. Forms decided:
- orchestrator `j`'s share: `∀ L, ⌜tb⌝ → ∀ reg, orchShareK (reg := reg) cO d j` (no registry authority needed: only the
  orchestrator's own `storeContract`/`isPkgInit` mention `reg`); its boot allocates and keeps its own `regAuth`.
- client machine `n`'s share: `∀ L, ⌜tb⌝ → ∀ reg, regAuth (reg := reg) ∅ ==∗ nodeShareK sN (cN (reg := reg)) d n`; the
  update runs `eps_claim` at the machine's `L`/`reg` (chosen over moving `epOf` out of `cN`: `cN`/`CompactorShares` unchanged,
  and the claim is made where Go makes it, at that process's boot).
- `wp_StoreCodec` is taken `∀ L reg` (its spec reads `reg`); `wp_Do` is unchanged (it does not).
- A section `[reg₀ : CompactorRegistry]` stays, only because `Deployment.WellFormed` and `start_pure` take a registry
  (their sections declare one) without reading it.
- Lean notes: `epOf`'s registry instance is anonymous: give it by `letI : CompactorRegistry := reg'`; a `letI` inside a
  statement's iprop needs `;` and an `iprop(…)` body.

Build of record: fk-lean1 `k12a_2026-11-29-20261130-123110` (`k8s.dist.Start`, `k8s.dist.NodeLinked`,
`k8s.all.TopLevelRobustness`; 13220 jobs, exit 0).

### START HERE (K12b-32 handoff)
1. D7, `K8sBootNCBad` (`dist/BootSkel.lean`), not started. Model: etcd-dist's `etcd/dist/BootBad.lean` (`serverBadWp`,
   `clientBadWp`, `nodeBadWp`, `etcdBootNCBad_holds`). Needed: (a) the k8s orchestrator's and node's main return on
   `¬ d.WellFormed` from nothing (`MainDeployment`'s `WellFormed` check; the boot also allocates its `regAuth`/`reg`, since
   `k8s/dist`'s `isPkgInit` takes one, and prometheus' registry as etcd's do); (b) the members: when `d.cluster.WellFormed`,
   etcd-dist's start at `d.cluster` from `badAddrs d` unset and its member boots; else etcd-dist's malformed member boot.
   Estimate: 1 session.
2. The boots (`K8sBootNC` from `k8s_startG` + `NodeLinked`/`MainReady`; each boot fixes `L := its local GS`, allocates
   `regAuth_alloc` and passes the client machines' `regAuth ∅`), `k8sBootNC_holds`: 1-2 sessions.
3. The Proof `TopLevelRobustness` (`k8s_safe_nocrash_of_boot`), Link/collection/tier/bounds baselines: ~0.5 session.
Branch head: `fe2b59be25` + this notes commit.

## K12b-33 (2026-11-30): D7 proved: `k8sBootNCBad_holds` (`dist/BootBadLinked.lean`, sorry-free)

New linking module `dist/BootBadLinked.lean` (a `*Linked` name: it applies `dist`'s `wp_initialize'` and etcd-dist's
linked boots):
- (a) `orchBadWp`/`nodeBadWp` (+ `orchBootBad`/`nodeBootBad` at `DistBootWpSLT … True`), as etcd-dist's `BootBad`: the
  machine allocates its prometheus rights (`dist_regQsOk`, by the kernel) and a compactor registry (`regAuth_alloc`, the
  authority dropped: only the name is needed for `isPkgInit`), initializes `dist`, evaluates `deploymentLit`; `WellFormed`
  is applied linked locally (`WellFormed.wp_proof` over etcd-dist's `wp_WellFormed`/`wp_AddrOk`, `AddrCount`,
  `storeClients`, `NodeCount`, `ErrorfStrs`), its non-nil error returns (`Orchestrator` through `MainDeployment` and its
  `ended`). The specs' `⌜d.WellFormed⌝ -∗ share` wands were not used: the direct proof needs no linked `Orchestrator`.
- (b) the members: `d.cluster.WellFormed` → etcd-dist's `EtcdBootNC` (`etcdBootNC_of_split etcdBootNCOff_holds
  etcdAuthBootNC_holds etcdAuthLeaseBootNC_holds`; every auth class, since `d.cluster` need not be auth-off when `d` is
  malformed) at `d.cluster` from `badAddrs d = d.cluster.addrs`, its orchestrators' and client machines' start states
  copies of `σo[0]` (a `ClientStart` state: `σo.length = 2`), their shares dropped (`shares_prefix`; the k8s list's
  member prefix is definitionally etcd-dist's `servers d.cluster σs`, `machines_split`); otherwise `badAddrs d = []` and
  `etcdBootNCBad_holds d.cluster`.
- `k8s_safe_nocrash_of_bootWF (HS : K8sBootNC) : k8s_robust_nocrash.spec`.

Commits: `ab58a096ad` (helpers), `5c3243c54c` (main). Checked `lc.sh -a`; tier ok (linking). Build of record: fk-lean1 `k12a_2026-11-29-20261130-124244` (BootBadLinked, `k8s.all.TopLevelRobustness`, `k8s.dist.NodeLinked`; 13995 jobs, exit 0).

### START HERE (K12b-33 handoff)
1. The boots (`K8sBootNC` from `k8s_startG` + `NodeLinked`/`MainReady`; each boot fixes `L := its local GS`, allocates
   `regAuth_alloc` and passes a client machine's `regAuth ∅` to its share; the orchestrators need linked `Orchestrator`/
   `MainDeployment` and the client machines linked `NodeDeployment`, not in `NodeLinked` yet), `k8sBootNC_holds`: 1-2 sessions.
   The bad-boot proofs in `BootBadLinked.lean` show the initialization steps (prometheus rights, registry, `wp_initialize'`).
2. The Proof `TopLevelRobustness` (`k8s_safe_nocrash_of_bootWF k8sBootNC_holds`), Link/collection/tier/bounds baselines.
Branch head: `5c3243c54c` + this notes commit.

## K12b-34 (2026-11-30): `k8sBootNC_holds` and `k8s_safe_nocrash` proved (no `sorry`)

- `dist/DispatchLinked.lean` (linking): `wp_WellFormedK`, `wp_AwaitCluster` (etcd-dist's `AwaitCluster` over
  `newClient`, `WithTimeoutBackground`, `ErrAny`, client `kv.wp_Get`, `Client.wp_Close`, `Sleep`), `wp_Orchestrator :
  Orchestrator.spec cO` (`MainDeployment`/`MainReady` over `wp_RunStore`, `wp_RunCompactor`), `wp_NodeDeployment :
  NodeDeployment.spec sN cN` (`NodeMain` over `wp_StoreNode`/`wp_CompactorNode`) (`35ed8a224f`).
- `dist/BootLinked.lean` (linking): `orchBootK`/`nodeBootK` (`DistBootWpSLT` from `k8s_startG`'s share forms: the
  boot fixes its `L`, allocates prometheus rights and `regAuth_alloc`; a client machine feeds its `regAuth ∅` to the
  share's update) (`a784ff4357`); `idx_bigSepL`, `range_bigSepL_idx`; `k8sBootNC_holds : K8sBootNC`: `netProto_alloc`,
  `k8s_startG` at `localDummy` (`wp_Do` = `remote.Do.wp_proof_svc` over `remote`'s linked `attempt`/`hang`, `wp_StoreCodec`),
  `Hrb` from `etcdSteps = 2^48`; members by `member_boot_dist` at `.none` (`Hauth` from `cfg.auth = false`) (`c2cbde9c92`).
- Proof `dist/TopLevelRobustness.lean`: `k8s_safe_nocrash : k8s_robust_nocrash.spec := k8s_safe_nocrash_of_bootWF
  k8sBootNC_holds`, `#print axioms` (no `sorryAx`; the repository's trust-boundary axioms, list in
  `/shared/tmp/k12/axioms34.txt`) (`85be590b93`). The Spec statement file is unchanged.
- Forms decided: `wp_StoreCodec`'s spec binds `[dist.Assumptions] [RemoteGS]` itself: passed as `intro _ _ upd; exact
  wp_StoreCodec … upd`; the start's section registry `reg₀` is `⟨default⟩` (unread, K12b-32).
- Checked `lc.sh -a` each file; tier ok. Build of record: fk-lean1 `k12a_2026-11-29-20261130-125619`
  (`k8s.dist.TopLevelRobustness`, `k8s.all.TopLevelRobustness`; 14019 jobs, exit 0; fk-lean1 free disk 21 GB).

### (Done by K12b-35) START HERE (K12b-34 handoff)
1. Baselines and accounting: `k8s_safe_nocrash` is not under a `Link`/`Results`, so `etc/proof_roots.py` does not see
   it: add a `Results.lean` (or list it) and `etc/tcb-collections/k8s-dist.txt` (roots `k8s_safe_nocrash`; needs a full
   `lake build` then `etc/tcb-report.py --collection … --check --update`); `etc/tcb-report.py --check` (no axiom added
   here); `etc/bounds-check.py --check`; `etc/tier-check.py --check` (ok now).
2. Review: the K12 statement chain is closed (no hypothesis): `k8s_safe_nocrash` ← `k8sBootNC_holds` + `k8sBootNCBad_holds`.
3. Full gates (`FKLEAN1_GATES=1`) before the land stop.
Branch head: `85be590b93` + this notes commit.

## K12b-35 (2026-11-30): landing readiness of `k8s_safe_nocrash`

- Merge of lean `8ec7a5f9ed` (Perennial `d76fe0fd5`) (`a5cc8845ab`): one conflict, `dist/NoForeignErase.lean` (lean had
  renamed `histN` to `k8s_etcd3.histN` in it; deleted here by D3 (a), kept deleted); `gen-init.py` rewrote
  `dist/PkgTable.lean`; every `gen-link.py` mode, `gen-btree-link.py`, `copy-part.py --check`, `gen-raft-tla.py --check`
  and `goose.py --check --perennial /shared/perennial-d76fe0fd5` up to date.
- Merge break (`57ac069735`): `dist/TopLevelWitness.lean`'s `machine_state`/`robustStart_nocrash` take the members'
  `nameOk` (lean's etcd-dist `start_state` needs it since `84c6cc23d1`), the witness passes
  `etcd_dist.witnessDeployment_names`.
- Trust base (`2d7e255b07`): `etc/tcb-collections/k8s-dist.txt`, roots the Proof `TopLevelRobustness.lean` (already a
  root of `etc/proof_roots.py`, as etcd-dist's: no `Results.lean` needed, form decided); baseline 179 axioms, 0 sorries,
  63 opaques; each axiom is in `etcd-dist.txt`'s or `k8s-all-single-process.txt`'s baseline. `etc/tcb-report.py --check`:
  matches `etc/tcb-baseline.txt` unchanged (355 axioms, 0 sorries, 86 opaques).
- Bounds: `newKubeClient.spec`'s `threadBound ≤ 2^30` (K12b-13) was a new `spec-thread` match: allowed in
  `etc/bounds-allow.txt` as `ConnectRetry`/`AwaitCluster` (K12a-8), for the coordinator to confirm. Bounds ok (383).
- Gates run 1: everything ok but `api` (`etc/api/grpc.txt`, `etc/api/mvcc.txt`): `dist/NodeLinked.lean` imported
  `Proof.google_golang_org.grpc.WithNoProxy` and `mvcc.ApiResults` (not importable; `*Linked` is not in the lists'
  `exempt` regex). Fixed (proof edit): both come through `etcdstart`'s Link, already imported; `grpc.WithNoProxy.wp_proof`
  replaced by `etcdstart`'s linked `EtcdGrove.etcdstart.grpc.wp_WithNoProxy`. Gates run 2: see the START HERE.
- Land request draft: `/shared/tmp/k12/queue.md` (not posted).
- Gates run 2 at `fc72142df6`: **all passed** (`/shared/tmp/k12/gates.log`; build `20261130-151000-1993116`, 32410 jobs).

### START HERE (K12b-35 handoff)
1. Ready for the land stop: the coordinator reviews `/shared/tmp/k12/queue.md` (the land request draft) and runs
   `etc/land.sh` (merge lean again first if it moved; a Perennial pin past `d76fe0fd5` needs the coordinator).
2. To confirm: the `newKubeClient` bounds-allow entry (K12b-35, as K12a-8's `ConnectRetry`/`AwaitCluster`).
3. Environment: this worktree builds on this machine (`.lake/packages` a link to /shared/etcd-grove's,
   `--packages=/shared/tmp/manifest-d76f.json`, `PERENNIAL_DIR=/shared/perennial-d76fe0fd5`).
