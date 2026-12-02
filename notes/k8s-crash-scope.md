# `k8s_safe` with crashes: scope (KC-1 for etcd-grove-03, 2026-12-01)

Read-only scoping for the user's decision. No Lean, Go, spec or statement was changed. Base: `lean` @
`31a46f6816`. Sources: `Spec/.../examples/k8s/dist/TopLevelRobustness.lean` (`k8s_robust_nocrash.spec`),
`Spec/.../examples/etcd/dist/TopLevelRobustness.lean` (`etcd_robust.spec`, the crash statement), etcd-dist's
`BootSkel.lean`, `notes/etcd-dist-d6.md`, `notes/etcd-dist-restart-axioms.md`, `notes/dist-crash-bridge.md`,
`notes/k8s-dist-k12-scope.md` §1.2, `examples/k8s/dist/*.go`, `examples/lib/remote/remote.go`, issue #50 and its
comments (to 2026-12-01), CLAUDE.md "Top-level results and trust".

## 0. Summary

- The crash statement is a small change. `etcd_robust.spec` already states members crashing (`Robust (servers d σs)
  (clients d σc ++ nodeMachines d σn) …`). `k8s_safe` with crashes is `k8s_robust_nocrash.spec` with the members moved
  to `Robust`'s crashing list. The premises stay the same. The Go driver needs no change: `TestDist` already crashes
  members (`robust.CrashKill`, or `CrashMixed` with power losses where the device mapper is available).
- The proof is gated on `etcd_safe`'s crash proof, which is not on `lean`. What is on `lean` is etcd-dist's reduction
  `etcd_safe_of_boot : EtcdBootC → EtcdBootCBad → etcd_robust.spec` (`BootSkel.lean`), the crash bridge
  `robust_of_dist_crash_adequacy_etcdNet` (`NetExtsCrash.lean`), and the idIssue crash interpretation (D4b,
  `GooseLang/Ext/IdIssue/Impl.lean`'s `idIssueCrash`). Still missing: the member's crash boot (D6 T7/T8, after T2/T5/T6
  and P2's `NewServer.wp_proofC`), and bootstrap's restart path (3ed02d4d's `etcd-safe-bootrestart/2026-11-29`).
- Recommendation: option A, members crash and every k8s machine stays stable. Start its skeleton now: the statement,
  a `k8s_safe_of_boot` over etcd's `EtcdBootC`, and a crash mode in the non-vacuity test. Close it when `etcd_safe`
  lands. Do not use option C (an axiom for the member's crash boot) unless the user wants a Figure 4 row before
  `etcd_safe` lands.

## 1. The statement

**Which machines crash.**

| Machine | Program | Crashes? | Why |
|---|---|---|---|
| etcd members (`k ≥ 1`) | `serverProg d i` = etcd-dist's `examples/etcd/dist/server` | **yes** | the point of the theorem; exactly `etcd_robust`'s crashing list, with the same restart (same program, files from `etcdFsSem`'s crash relation: a power loss, or a kill followed by a sync) |
| store orchestrator, compactor orchestrator | `orchProg d j` (`RunStore`, `RunCompactor`) | **no** | they hold the history and the compactor logs the checks read; a checker on a crashing machine loses its state, so the check would mean less (as in etcd_safe, kvraft) |
| store API server machines | `nodeProg d n`, `StoreNode` (k8s `storage/etcd3` over a kube client) | A: no; B: yes | see options A/B |
| compactor client machines (writer, API servers with a compactor) | `nodeProg d n`, `CompactorNode` | A: no; B: yes | see options A/B |

**What the checker panics on.** The same checks as today: porcupine on `etcd3.SharedModel` (the store's history is
linearizable), "compacted" on an operation at no old revision, and `compactor.CheckLog` (the compactor revision does
not decrease and is not ahead of the cluster). Under member crashes these checks start testing durability: a
committed write lost across a member restart makes the history non-linearizable (a later read misses it), and a lost
compaction or revision makes `CheckLog`'s "ahead of the cluster" fire. No checker change is needed. The only Go
change is to the tests: `TestNonVacuity` gets a member-crash mode (it runs `DIST_NV_FAULTS=net|none` today), so the
non-vacuity evidence covers crashing runs. That is a test change, not a driver change ("The driver stays fixed").

**Premises.** Exactly `k8s_robust_nocrash.spec`'s, which are `etcd_robust.spec`'s at `d.cluster`: `BootFacts`,
`EtcdEnv`, `ServerStart`/`ClientStart`, `EtcdVerifyOff`, `GodebugFips140Off`, and the `Assumptions`/`log.NewModel`
binders. The crash adds no premise. What it relies on lives in the semantics (`etcdFsSem`'s crash relation, its
W1/P1 filters) and in idIssue's crash record. The idutil model's clock assumption, that the wall clock does not step
back across a restart, comes into play once members restart. The header must say so, and it must drop today's
sentence "no machine crashes here, so no restart's generator is in question".

**Draft (sketch, not a file).** Option A. `members`/`others` split today's `machines` the way etcd-dist's
`servers`/`clients ++ nodeMachines` do:

```lean
/-- **`k8s_safe`**: every deployment of an etcd cluster on machines that may crash and restart, and of the two
Kubernetes workloads over it (orchestrators and client machines, which never crash), is robust: no thread of any
machine is stuck or has an unrecovered panic. -/
def k8s_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    [log.NewModel]
    (d : Deployment)
    (boot : List LogEntry) (Hbf : etcd_dist.BootFacts d.cluster boot)
    (Henv : etcd_dist.EtcdEnv d.cluster)
    (σs σo σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.cluster.members.length ∧
      ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ)
    (Hσn : σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    (HEnv : EtcdVerifyOff) (Hfips : crypto.fips140.GodebugFips140Off),
    Robust (members d σs) (others d σo σn) g
      (threads := etcd_dist.etcdThreads) (bound := etcd_dist.etcdSteps)

-- with, beside it:
def members (d : Deployment) (σs : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (serverProg d i, σ))
def others (d : Deployment) (σo σn : List state) : List (Expr × state) :=
  σo.mapIdx (fun j σ => (orchProg d j, σ)) ++ σn.mapIdx (fun n σ => (nodeProg d n, σ))
```

`k8s_robust_nocrash.spec` then becomes a corollary (executions without a crash are among those with crashes),
following no-twins. That needs a framework lemma `Robust c s → Robust [] (c ++ s)` if none exists; I found none named
in `Robustness/`, and etcd-dist's docstring only asserts "`etcd_safe` implies it".

**Conflicts with the new conventions (flagged).**
1. *Statement file.* The new rule says the trusted definitions (`Deployment`, `serverProg`/`orchProg`/`nodeProg`,
   `machines`, the counts) go in the `Spec/` statement file. k8s dist still keeps them in
   `Proof/.../k8s/dist/TopLevelDefs.lean`, an older example awaiting conversion (#76). The crash statement is a new
   statement, so it should either convert as it lands (move the defs into the `Spec/` file) or say why it waits. The
   members' programs are etcd-dist's `serverProg`, so the cleanest move converts etcd-dist's defs too. This is
   coupled to #76, not a blocker.
2. *Assumptions are named axioms.* `BootFacts` and `EtcdEnv` are premises of the statement. The new rule says an
   unproved assumption is a named axiom, never a premise. This is inherited from etcd-dist and applies equally to
   `k8s_safe_nocrash` and `etcd_safe`. The crash statement should follow whatever etcd-dist does there, not diverge.
   It is flagged, not solved here.
3. *Option C* (an interim axiom for the member's crash boot) collides with #50's rule (interim axioms "at an external
   interface only, never over the example's own checks"): the member program is the system under test. See §4.

## 2. What it rests on

Chain: k8s store/compactor → kube client/etcd client → etcd servers (raft, WAL, backend/bbolt, snapshot dir,
bootstrap/restart) → extensions (net, fs, idIssue).

| Layer | No-crash proof | Crash-safe proof | Owner / where |
|---|---|---|---|
| k8s machines (StoreNode, CompactorNode, orchestrators) | landed (`k8s_safe_nocrash`) | not needed under A: they never crash. Their proofs carry over if etcd's client-facing interface is unchanged by crashes (the main risk, §4) | k8s side |
| etcd client (`EtcdClientDist`, remote) | landed | not needed under A (clients stable); members vanishing already looks like net faults | — |
| member boot from empty disk | landed (`member_boot_dist`, `EtcdBootNC`) | — | — |
| member crash boot `EtcdBootC` (D6 T8: the member's `CrashBootWpGT`) | — | **missing**: assembly T7 (`memberGen_crash_law_holds`) after T2, T5, T6 | etcd_safe lead (coordinator-E), #50 |
| raft across a crash (T1 torn law, restart law, P3 lifetime law) | landed | T1 result on branches (§9b); raft crash cut laws landing via #66 tier 2 (T2 stage 3, 2026-12-01); P3 in progress (#50) | raft workers; #66, #22 |
| server's crash-aware durability invariant (T2/P5) | — | in progress, sub-issue #51 (no movement visible since 11-24) | #51 |
| `NewServer.wp_proofC` from a crash image (T4/P2) | — | in progress (#50 P2) | etcd_safe lead |
| WAL after a crash (T5/P8), torn-Save fix (P6) | WAL crash proof landed in WalTester (`etcd_wal_safe`, W1 type bytes, today) | the server-side bridge (`srvFiles`, `walReadFacts`) in progress; #52 | #50 P6/P8 |
| snapshot directory (T6/P7) | — | `SnapDirCrash.lean` on lean; law proof in #53 | #53 |
| backend/bbolt close and crash (C-I1 fix (a)) | — | design fixed (crash-mode `DB.Close` atomic update, one-line fork `fdatasync`); see `etcd-dist-restart-axioms.md` §1 | bbolt-crash |
| bootstrap's restart path (`openWALFromSnapshot`, `bootstrapRaftFromWAL`, the `Metadata` codec) | — | in progress: `etcd-safe-bootrestart/2026-11-29` (3ed02d4d), S2/S3 proved, metacodec fork `d60ae0595` pushed 11-30 | 3ed02d4d, #34 |
| crash bridge, mixed crashing/stable over `[idIssue, fs, net, reflect]` | — | **landed** (`robust_of_dist_crash_adequacy_etcdNet`, `etcd_safe_of_boot`) | — |
| idIssue crash interpretation (D4b) | — | **landed** (`idIssueCrash`) | — |

Note: k8s dist's bundle includes `reflectExt`, and etcd-dist's crash bridge is stated over `etcdNetExts`. k8s's
proof already reuses that bundle, so the crash bridge applies, but this should be checked when the skeleton is
written.

**The collection on day one** (`etc/tcb-collections/k8s-dist.txt`, or a new `k8s-dist-crash.txt`):
- Under option A, "day one" is when `etcd_safe` closes. The collection is then today's `k8s-dist` baseline (179
  axioms, 0 sorry, 63 opaques; 34 axioms beyond `etcd-dist`'s 145) plus whatever `etcd_safe`'s crash collection holds.
  As planned that adds D3's interim restart axioms (`serve_dist`, `GracefulStop_dist`, `NewServer.specC_dist`,
  `Serve_distR`: `etcd-dist-restart-axioms.md` §1-2), the pbutil `Metadata` pattern axioms if route 1 was taken, and
  no `sorry`.
- Under option A's skeleton before that, the k8s crash theorem is a reduction with hypotheses `EtcdBootC`/`K8sBootCBad`,
  like `BootSkel`: no axiom and no `sorry`, and no top-level root yet.
- Under option C, day one is now: today's 179 plus one big interim axiom (the member's crash boot), with no `sorry`.

## 3. Dependencies and order

Must land first (critical path, none of it ours): `etcd_safe`'s `EtcdBootC`. Its pieces are T2/P5, T5/P8, T6/P7,
P2/T4, the bootstrap restart path, then T7 and T8. #50 tracks them. The issue's rules require each trusted change to
get an axiom-skill review, and Upamanyu gets one packet once `etcd_safe` has no `sorry`.

Can start now, in parallel and without touching the critical path:
1. **The statement.** Draft `k8s_robust.spec` (above) for the user's review. Decide whether it converts to the
   statement-file convention (§1 conflict 1).
2. **The non-vacuity test with crashes.** Add a member-crash mode to `TestNonVacuity` (counts per check under kills
   and power losses), and record a `TestDist` crash run. Go test only.
3. **The k8s skeleton.** Add `k8s_safe_of_boot : EtcdBootC' → K8sBootCBad → k8s_robust.spec`, the crash analogue of
   k8s dist's `Start.lean`/`BootLinked`. The members' shares go into the crash bridge's per-generation `Pc`; the
   orchestrators and client machines keep today's stable boots. Also add the malformed-deployment case, the crash
   analogue of `BootBad` (P10 for etcd). This shows early whether the k8s side really reuses etcd's member crash boot
   unchanged, the risk below.
4. **Checking the interface.** List what `k8s_safe_nocrash`'s client machines take from the members' side: the S2
   member shares, the client-address view, and the shared history ghost state that `EtcdClientDist` reads. Then
   check with the etcd_safe lead that `EtcdBootC` provides the same view across generations.

## 4. Options

**(A) Members crash; every k8s machine is stable.** *(recommended)*
- *Meaning:* Kubernetes' storage layer and compactor stay linearizable and monotone while etcd members crash and
  restart, with power losses and kills followed by a sync. It is `etcd_safe`'s guarantee seen through a real client
  stack, the k8s analogue of `etcd_safe`, and it matches what `TestDist` already runs.
- *Effort:* about 1-1.5 sessions now (statement, non-vacuity crash mode, skeleton, interface check). After
  `etcd_safe` lands, about 1.5-3 sessions of assembly (start split, crash-boot `Pc` from etcd's member generation,
  BootBad crash form, link, collection, gates).
- *Risk:* medium, concentrated in one question. Does `etcd_safe`'s proof present the clients the same invariant
  (history, watch and compaction revisions) as the no-crash proof? If its client-facing view changes, for example
  with per-generation facts or what a restarted member's watch may serve, then the k8s side's etcd-client and store
  proofs need rework, possibly several sessions. Members vanishing mid-call is otherwise covered: remote and the
  etcd client already treat it as a net fault, since a write gets one attempt and an unknown outcome.
- *Blocked on:* `etcd_safe` (coordinator-E's lead, 3ed02d4d's bootstrap restart, #51/#52/#53).

**(B) Every machine but the orchestrators crashes (members, store API servers, compactor machines).**
- *Meaning:* A, plus Kubernetes' API servers (store and compactor) crashing and restarting, which is the
  multi-apiserver restart story the k8s compactor's `compact_rev_key` CAS is designed for. It is stronger, but
  `CheckLog` checks one process's log, so an apiserver's restart adds little that the checks see. The extra content
  is mostly "no panic or stuck thread in a restarted apiserver and its clients".
- *Effort:* A plus about 4-8 sessions. Each client machine needs a `CrashBootWp`. The bigger work is the
  linearization argument: a write that etcd applied but whose API server thread was lost in a crash must be resolved
  by an invariant, not by the thread finishing as it does under net cuts today (`PendD`/`SharedPend`). The Go test
  must also crash those machines (`robust`'s restartables group), and the driver must be checked under a node
  restart: `remote.Serve` retries `Listen`, but a restarted `CompactorNode` starts a fresh log mid-round.
- *Risk:* high. The proof is restructured on the k8s side, and the driver may have to change, which the rule
  allows only if it fails to exercise the API.
- *Blocked on:* the same as A. The k8s-side crash work could start now over a stable etcd, but it would mean
  reworking proofs that are landed and green.

**(C) Staged: A's statement over an interim named axiom for the member's crash boot, discharged when `etcd_safe`
lands.**
- *Meaning:* the same statement as A, but the `#print axioms` list contains the axiom `member_crash_boot` (that is,
  `EtcdBootC` assumed), which is essentially "etcd is crash-safe". Until it is discharged it buys only the k8s-side
  composition.
- *Effort:* A's skeleton plus about 1 session (the axiom's statement, an axiom-skill review, link, collection). The
  discharge is free once `etcd_safe` lands.
- *Risk:* the axiom is a whole program's crash-boot Iris statement, so a wrong ghost interface could be unsound or
  vacuous, and it needs a serious review. It also conflicts with #50's rule (interim axioms at external interfaces
  only), and it would put a large assumption into a Figure 4 row.
- *Blocked on:* nothing.

**Recommendation: A**, with its skeleton now (items 1-4 of §3), so that the interface risk shows up before
`etcd_safe` closes. Then assemble when `EtcdBootC` lands. Keep B as a later strengthening if the user wants
apiserver restarts covered. Use C only if a reportable row is needed before `etcd_safe`, and only with an explicit
waiver of #50's rule.

## 5. Questions for the user (theorem meaning)

1. **Which machines crash?** Only etcd members (A), or also Kubernetes' API server and compactor machines (B)? The
   orchestrators never crash in either, because they hold the checks' state.
2. **An interim theorem?** Before `etcd_safe` lands, do you want `k8s_safe` stated and proved over a named axiom
   that assumes the member's crash boot (C), or should it wait for `etcd_safe` and carry no such axiom (A)?
3. **The no-crash theorem.** Once `k8s_safe` (with crashes) holds, should `k8s_safe_nocrash` become a corollary and
   leave Figure 4 (`verify.tex:122` then reports the crash theorem), or stay its own row?

## Decisions (the user, 2026-12-01)

1. **A:** only the etcd members crash; the Kubernetes API server, compactor and orchestrator machines stay stable.
2. **No interim axiom (not C):** build the k8s skeleton over `EtcdBootC` now; the theorem closes when `etcd_safe`'s crash boot lands.
3. **`k8s_safe_nocrash` becomes a corollary** of the crash theorem (via `Robust c s → Robust [] (c ++ s)`); Figure 4 keeps only the crash row.

## Interface check (KC-2, 2026-12-01; §3 item 4)

**Question.** Does `EtcdBootC` (with `etcd_safe_of_boot`) give the k8s client machines the view the no-crash proof uses?

**What the no-crash proof takes from etcd.** `k8s_safe_nocrash_of_boot` is not stated over `EtcdBootNC`: it takes its
own `K8sBootNC`, discharged by `k8s_startG` (`k8s/dist/Start.lean`), which calls etcd-dist's **cluster start**
`clusterStartDC` (`etcd/dist/server/ClusterStartD.lean:484`) and keeps, from its post: the names `c : ClusterNames`;
`clusterFactsOf c`; the client's history view `etcdKV c.γk (kvModelSt …)` (auth off, `lm = .none`); the client-address
view `clientSvcFacts (cmsD d) (c.view false)` (hence `membersAt d.eps c.view`, which `EtcdClientDist`/`kvWatcherK`
read); and per member `memberShareD c .none …`, which the member's boot (`member_boot_dist`) consumes. Every piece
the k8s machines keep is global ghost state, fixed at the start, mentioning no member generation (K12b-27 made the
shares global-only).

**What `EtcdBootC` gives.** Nothing the k8s machines can use, as a black box: it is stated over
`etcd_dist.Deployment` and etcd-dist's own stable programs (`clients d σc ++ nodeMachines d σn`), and its post
existentially hides the names (`∃ Pc Ps`) inside one update; k8s's `Deployment`, programs and shares are not
instances of it. This is the same as in the no-crash case (`EtcdBootNC` is not used by k8s either). So item 3's
`k8s_safe_of_boot : EtcdBootC → EtcdBootCBad → k8s_robust.spec` cannot be proved as worded; the skeleton takes the
k8s analogues `K8sBootC`/`K8sBootCBad` (as the scope note's `EtcdBootC'` anticipated), and the composition is one
level down, at the cluster start.

**Is the client-facing view the same across crashes?** By the crash design, yes, with no k8s rework, provided
etcd_safe's discharge of `EtcdBootC` goes through a crash cluster start of this shape (call it `clusterStartDCC`):
- the same `c : ClusterNames`, `clusterFactsOf c`, `etcdKV c.γk …` and `clientSvcFacts (cmsD d) (c.view false)` as
  `clusterStartDC`'s post (the KV history `γk`, the cluster invariant and the client services are global and
  monotone; D6 §1: "the post unchanged" for `NewServer.specC`; `etcd-dist-restart-axioms.md` §3: `Serve_distR` "as
  `Serve_dist`", i.e. a restarted member serves the same service predicate at the same client address);
- `memberShareD c …` replaced by, per member, `Pc i` (D6's `memberPc C cfg id` at these names) with the member
  program's `Net.CrashBootWpGT etcdCQ …` and the first generation's `Pc i L` from the file start and the empty
  package state (`EtcdBootC`'s third conjunct).
Nothing on `lean` states this yet (`etcd/dist/crash/MemberGen.lean`, `memberPc`, is not on `lean`), so the "yes" is
by the design, not by a Lean statement. A member vanishing mid-call is already a net fault to the k8s clients
(remote: one attempt, unknown outcome), so the stable machines' proofs need no change.

**Verdict.** Not a gap in the view; a gap in the **hypothesis's shape**: `EtcdBootC` is the wrong unit of reuse.
Options: (a) *(recommended)* ask etcd_safe to state the crash cluster start `clusterStartDCC` above as a lemma (its
`EtcdBootC` discharge then uses it, as `EtcdBootNC`'s uses `clusterStartDC`), and discharge `K8sBootC` from it plus
k8s_startG's unchanged k8s half; (b) generalize `EtcdBootC` over the stable machines (a parameter: the stable
programs and a share family taking `c`'s client resources), so etcd and k8s both instantiate it: more invasive to a
statement etcd_safe owns; (c) k8s proves its own crash cluster start by duplicating etcd's: rejected (no twins).
KC-2 proceeds with the skeleton over `K8sBootC`/`K8sBootCBad` (a reduction like `K8sBootNC`'s, reusable under
(a) or (b)) and does not depend on `EtcdBootC`.

## KC-2 (2026-12-01): handoff

**START HERE.** Branch `k8s-crash-scope/2026-12-01` (worktree `/shared/etcd-grove-k8scrash`), not landing yet.
1. *Interface check*: above. Not a view gap; `EtcdBootC` is the wrong unit of reuse. The skeleton takes
   `K8sBootC`/`K8sBootCBad`; their discharge needs etcd_safe to expose a crash cluster start (`clusterStartDCC`,
   option (a)): a request to the etcd_safe lead, through the coordinator.
2. *Corollary*: `Robustness/NoCrash.lean`, `Robust.nocrash : Robust crashing stable g t b → Robust [] (crashing ++
   stable) g t b` (by `distCrashNstepsBelow_more_boots` at no boot). `Robust`'s definition untouched.
3. *Draft and skeleton*: `Proof/.../examples/k8s/dist/CrashDraft.lean` (defs tier, NOT a `TopLevelRobustness`):
   `members`/`others`/`machines_eq`; the DRAFT `k8s_robust.spec` (the §1 sketch, premises exactly
   `k8s_robust_nocrash.spec`'s); `k8s_safe_nocrash_of_crash : k8s_robust.spec → k8s_robust_nocrash.spec`;
   `crashStartPost`, `K8sBootC`, `K8sBootCBad`, `k8s_safe_of_boot : K8sBootC → K8sBootCBad → k8s_robust.spec`.
   No axiom, no `sorry` (the open parts are the two hypotheses, as in `BootSkel`).
4. *Go*: `TestNonVacuity` gains `DIST_NV_FAULTS=crash` (net faults plus members crashing, `CrashKill`, or
   `CrashMixed` where `robust.PowerAvailable`; TestDist's `CrashPause`/`Downtime`), counts kills, power losses and
   restarts per round, fails if no member crashed.
**Next.** (i) User review of the draft statement (and whether it converts to the statement-file convention,
§1 conflict 1, with #76). (ii) The etcd_safe lead's answer on `clusterStartDCC`. (iii) Then: `K8sBootC` from it and
`k8s_startG`'s k8s half (the orchestrators' and client machines' shares are unchanged: the crash bridge's stable
side is `DistBootWpSLT` as in `K8sBootNC`); `K8sBootCBad` from etcd's crash-bad member boot (`EtcdBootCBad`'s member
half, at `badAddrs`) and the k8s bad boots; the statement moved to `TopLevelRobustness.lean`, `k8s_safe_nocrash`'s
proof replaced by the corollary, the collection.

## The new form, for k8s alone (estimate for Upamanyu)

KC-3, 2026-12-01, for #50 (coordinator-E's ask). The question is what the crash theorem `k8s_robust.spec` would take in
CLAUDE.md's "Top-level results and trust" form: no premise, assumptions as named axioms, trusted definitions in the
`Spec/` statement file. This is an estimate only; nothing was changed. The model is vr's statement
(`Vr/Spec/.../vsrnet/TopLevelRobustness.lean`: `∀ … (d) (σ : Nat → state) (g), Robust [] (machines d σ) g threads bound`).
The deployment is already handled the new way: `dist.WellFormed` runs in Go and there is no premise on `d`.

| Premise of the draft | What replaces it | Work | Risk |
|---|---|---|---|
| `BootFacts d.cluster boot` (`∀ boot`; `BootCore` of Go's `distPs`/`distCtxs`) | **(a)** Named axiom `etcd_dist.bootFacts_of_wf : d.WellFormed → ∃ boot, BootFacts d boot`. Testable in Go (TestDist computes the ids and contexts). **(b)** Prove it: `BootGoD.of_wf` already gives the ids' facts; still missing are the node API's `BootLog`, `wire` (proto.Marshal's spec) and `data` (a context's JSON ≤ 2^27-64, which may need a length bound `WellFormed` does not check). | (a) 0.25 + review; (b) 1-2 sessions | (a) low; (b) medium, and if it needs a new length check that is a Go change to etcd-dist's `deployment.WellFormed` |
| `EtcdEnv d.cluster` | `noExpiry` and `peerRequests` are proved (`etcdEnv_of`: k8s has no lease workload). The five opaque fields (`authRecordsFit`, `apply.backendUnderQuota`, `grpcRepliesFit`, `storage.diskOk`, `leasePeersOk`) become named axioms. | 0.25 + axiom review | Each field is an **unindexed global Prop** (no deployment argument), so its axiom is etcd-wide. It asserts, for example, "every backend stays under its quota" for every theorem that imports it. That is the meaning the premise already had, but stated once for all of etcd. A k8s-local axiom over `k8s_dist.Deployment` would be a twin of etcd-dist's later one, so the axioms must be stated on the opaque Props themselves. |
| `ServerStart m σ` (`FsInit` ∧ `etcdWalAreasInit`) | `FsInit` is already redundant: D4a gives `fsSemWithS` the `initLocal := FsInit`. The WAL-area root is a fact about the world that a quantified `σ` cannot carry, so the members' start states become **trusted definitions in the statement file**: P12's `memberState m.name` (`PremiseWitness.lean`, `serverStates_start` proved), moved to `Spec/`. Alternatively a semantics change could give roots in `initLocal`, but that is per-member and not uniform, so it is not proposed. | 0.5 | Low. It narrows the start to one file system per member, with empty data and WAL roots (no unrelated pre-existing files), which the header should say. |
| `ClientStart σ` (`FsInit` only) | Dropped: D4a makes it `Robust`'s own. `σo`, `σn` are free (vr's `σ : Nat → state`), and the length premises go with the indexing. | 0.25 | none |
| `EtcdVerifyOff` | Named axiom (satisfiable: `etcdVerifyOff_unset`). A Go check of the environment in the programs would change etcd-dist's server program only to ease the proof, which "the driver stays fixed" excludes. | 0.1 | Low. Global, so etcd-wide (8 statements carry it). |
| `GodebugFips140Off` (on Perennial's opaque `godebugFips140`) | Named axiom in this repository, not in Perennial (Perennial gets no proof-driven axiom). | 0.1 | Low. 6 statements carry it, the Net/dsverify examples among them, so the name should be shared. |
| `[log.NewModel]`, `[… Assumptions]` | Kept as instance binders, as vr keeps `Assumptions`. `log.NewModel` is the same kind of semantic assumption (a `FuncUnfold`). Folding it into a named axiom is Upamanyu's call. | 0 | none |
| crash-only assumptions (`etcdFsSem`'s crash relation, W1/P1, `idIssueCrash`, idutil's clock across restarts) | Already in the trusted semantics, not premises. The header names them. | 0 | as now |

**Statement file.** `Deployment`, the three program families, `members`/`others` and the start states move into
`Spec/.../k8s/dist/` (the `TopLevelRobustness.lean`, plus a `Deployment.lean` if large). They name etcd-dist's
`Deployment`, `serverProg`, `etcdThreads`/`etcdSteps` and `memberState`, which live in `Proof/.../etcd/dist/TopLevelDefs.lean`
and `PremiseWitness.lean`. Those are **moved** (same names) into a `Spec/.../etcd/dist/` file, and `etcd_robust`'s
statement file imports it: an import-only change to etcd-dist's statement, with no content change and no copies.
Work: 0.5-1 session (mechanical; `etc/importers.py --count` first).

**Does k8s alone force etcd-dist's conversion?** The work, no. `etcd_robust.spec` keeps its premises until #76/etcd-dist
converts it, and k8s's proof composes at the crash cluster start (`clusterStartDCC`, Interface check), which takes
`BootFacts`/`EtcdEnv` as hypotheses whatever form etcd's statement has. The decisions, yes. Every new axiom is on a
global opaque (`backendUnderQuota`, `etcdVerifyEnv`, `godebugFips140`, …) or is stated per `etcd_dist.Deployment`
(`bootFacts_of_wf`). Approving them for k8s approves them for etcd-dist's conversion, which then reuses them. The one way
to make a twin would be to restate them over k8s's deployment, and that is excluded above.

**Total.** The new form adds about **2-3 agent sessions** to option A: about 1.5 for the statement file, the start
states, the axioms and re-plumbing `CrashDraft`'s `k8s_safe_of_boot`; about 0.5-1 for the axiom-skill review of the
~8 axioms; plus 1-2 if `BootFacts` is proved rather than assumed. All of it can be done now, off the critical path
(`etcd_safe`'s crash boot). Converting later with etcd-dist costs about the same work, shared, but means a second
statement review for k8s. `k8s_safe_nocrash` (a corollary, decision 3) is then deleted, or restated premise-free as
`Robust.nocrash` of the new statement.

**Recommendation: the new form now.** The theorem cannot close before `etcd_safe` anyway, so the extra 2-3 sessions
cost no calendar time, and the crash statement is reviewed once instead of twice. The condition is that Upamanyu
decides tomorrow, **etcd-wide**, the axioms: the five `EtcdEnv` fields, `EtcdVerifyOff`, `GodebugFips140Off`, and
`bootFacts_of_wf` (axiom, or proved). If he would rather decide those with etcd-dist's conversion, take the old form
now: the draft as it stands, converted together with etcd-dist later.

## KC-4: the statement for review

KC-4, 2026-12-01, per Upamanyu's rulings on #50 (coordinator-E's posts of 23:21Z and 23:23Z). Merged lean
`dc0999fbb2` first. The statement is written and elaborates; it is posted for review before any proof.

**The statement** (`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/TopLevelRobustness.lean`, after
`k8s_robust_nocrash.spec`, which is untouched):

```lean
def members (d : Deployment) (σs : Nat → state) : List (Expr × state) :=
  (List.range d.cluster.members.length).map (fun i => (serverProg d i, σs i))

def others (d : Deployment) (σo σn : Nat → state) : List (Expr × state) :=
  (List.range orchCount).map (fun j => (orchProg d j, σo j)) ++
  (List.range d.nodeCount).map (fun n => (nodeProg d n, σn n))

def k8s_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    [log.NewModel]
    (d : Deployment) (σs σo σn : Nat → state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = "" ∨ crypto.fips140.godebugFips140 = "off") →
    (etcdVerifyEnv = "" ∨ etcdVerifyEnv = "off") →
    (∀ (i : Nat) (m : etcd_dist.Member), d.cluster.members[i]? = some m →
      (∃ j, (go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd", j) ∈ (extLocal Fs.fsExt (σs i).world).fs.roots ∧
        ∀ b, (extLocal Fs.fsExt (σs i).world).fs.treeDur.entry j b = none) ∧
      (∃ j, (go!"/tmp/etcd-grove-wal/" ++ m.name ++ go!".etcd", j) ∈ (extLocal Fs.fsExt (σs i).world).fs.roots ∧
        ∀ b, (extLocal Fs.fsExt (σs i).world).fs.treeDur.entry j b = none)) →
    Robust (members d σs) (others d σo σn) g (threads := etcd_dist.etcdThreads) (bound := etcd_dist.etcdSteps)
```

**The header** (the section text above it in the file): for every deployment `d` (checked by every program:
`dist.WellFormed`, the members `deployment.WellFormed`), with the members on machines that crash and restart
(each restart runs `serverProg` again on the files `etcdFsSem`'s crash relation keeps: a power loss, or a kill
then a sync) and the orchestrators and client machines never crashing, in every execution with crashes of
fewer than `etcdSteps` steps along which every machine keeps fewer than `etcdThreads` live threads, no thread
of any machine is stuck or has an unrecovered panic -- provided the run's `fips140` setting is unset or `off`,
the run's `ETCD_VERIFY` is unset or `off`, and each member's data directory `/tmp/etcd-grove-data/<name>.etcd`
and WAL area `/tmp/etcd-grove-wal/<name>.etcd` are empty roots of its file system. What panics, the bounds and
the trusted gaps are as for `k8s_safe_nocrash`; the crash adds assumptions of the semantics only (`etcdFsSem`'s
crash relation; `idIssueCrash`: the wall clock does not step back across a restart). The words "premise" and
"assumption" are not used for the three conditions.

**Choices to review.**
- *Start states as functions* (`σs σo σn : Nat → state`, vr's indexing), so no length premises; `ClientStart`
  and `ServerStart`'s `FsInit` gone (`Robust`'s antecedent, `initLocal`).
- *`ETCD_VERIFY`*: written "the same" as fips140, `= "" ∨ = "off"`. Narrower than `EtcdVerifyOff` (every value
  whose lower-case form is not `all`/`assert`/`lock`); the wider plain form needs `strings.lowersTo` in the text.
- *Empty directories*: both roots wholly empty (`treeDur.entry j b = none` for every `b`). Narrower than
  `ServerStart`'s `etcdWalAreasInit` (the WAL area empty only at WAL names, `WalFs.AreaSlot`). Because of this
  and the previous item, `k8s_robust_nocrash.spec` as it stands is not a corollary; `k8s_safe_nocrash_of_crash`
  is removed until the no-crash statement is restated in the new form (approval needed).

**Not done (context budget): the definition moves** (done in KC-5, below). `Deployment`, `orchProg`/`nodeProg`/`serverProg`,
`orchCount`, `nodeCount` are still in `Proof/.../k8s/dist/TopLevelDefs.lean`, and etcd-dist's `Deployment`,
`Member`, `deploymentLit`, `serverProg`, `etcdThreads`/`etcdSteps` in `Proof/.../etcd/dist/TopLevelDefs.lean`.
Plan (mechanical, ~0.5 session): (1) a new `Spec/.../etcd/dist/Deployment.lean` takes, verbatim, `Member`,
`ServerCfg`, `Workload`, `Deployment`, the programs section (`deploymentLit` .. `machines`) and the two bounds;
the Proof `TopLevelDefs` publicly imports it (etcd_robust's statement file unchanged, or one added import);
(2) k8s's `TopLevelDefs` content moves verbatim into the k8s statement file above the statements, and its three
importers (`DeploymentDefs`, `LocalDummy`, `Start`) import the statement file. The k8s statement file then still
imports the Proof etcd `TopLevelDefs` only for the no-crash statement's `BootFacts`/`EtcdEnv`/`ServerStart`.

**Go `WellFormed` additions needed** (post before adding):
- *`BootFacts`*: none. `bootDataOk` needs each boot entry's data ≤ `2^27 − 64` (`bootCtxMax`); the context is
  a member's JSON, bounded by the existing checks (`MaxNameLen = 200`, `MaxLen = 255` for the peer and token,
  `MaxMembers = 1000`): even with every byte escaped (6×) it is a few KB. The proof needs a length bound on
  `json.Marshal`'s model and on the ConfChange's encoding (`proto.Marshal`'s spec), not a new check.
- *`apply.backendUnderQuota`*: **yes**. The backend grows with every write (no etcd compactor; bbolt does not
  shrink), and `WellFormed` bounds only `Clients·Ops + Watchers·WOps < 2^48`. Needed: the k8s workloads' total
  writes times the largest per-write backend growth below the quota (`storage.DefaultQuotaBytes`, 2 GiB,
  `quota.go:30`), i.e. a bound on `Clients·Ops` (store) and `Rounds` (compactor) of order `2^31 / (object
  size + key + revision + bbolt overhead)`; the exact constant needs the store's largest object encoding.
- *`grpcRepliesFit`*: **probably yes**, the same bound: a k8s `List` returns every object of the store, so the
  reply is bounded by the number of keys times their encoding, which must stay below `grpcReplyMax`; the bound
  above (total data < 2 GiB) suffices if `grpcReplyMax ≥ 2^31`, else a tighter one.
- *`authRecordsFit`*, *`leasePeersOk`*: none (`WellFormed` already refuses `Cfg.Auth` and k8s sends no auth
  request; every peer address is a member's peer handler, `deployment.WellFormed`).

**The `storage.diskOk` verdict: it cannot be written as a non-redundant plain condition, and it need not be.**
`diskOk = dbOpensOk ∧ (∀ ss, snap.dirReadOk ss) ∧ (∀ src dst, backend.renameOk src dst) ∧ backend.dbCloseOk`.
- What it is about is already excluded by the trusted semantics the statement has: the file extension at
  `etcdFsSem` (`FsNoErrAll`) has no I/O error on any file operation, no `flock`/`mmap` error. `dbCloseOk` and
  bbolt's `dbOpenOk` are already `True` (S3e: `Open_kv`/`Close_kv` proved over the model); `renameOk` is unused
  (`os.Rename` proved from the model, S5).
- The two left, `dbOpensOk` and `dirReadOk`, are opaque only because two functions are trust-boundary axioms:
  `storage.OpenBackend` (`newBackend`'s goroutine untranslated) and `snap.Snapshotter.DBFilePath`
  (`snap/db.go` untranslated). They are unindexed `Prop`s, not predicates of a state or a trace: the operations
  they speak of are not steps of the execution `Robust` quantifies over (they happen inside the axioms), so no
  condition over `Robust`'s vocabulary, the machines' initial states or the extensions can imply them in Lean.
  A plain "no I/O error" condition in the statement would be redundant with the semantics and still not
  discharge them.
- What is needed: make them `True` as `dbCloseOk` was, by (a) proving `OpenBackend`/`newBackend` and
  `DBFilePath` with their bodies over the file model (S3e's route; est. 1-2 sessions), or (b) revising the two
  axioms to drop the opaque premise, justified by `FsNoErrAll` (an axiom change: axiom-skill review, ~0.5
  session). Until then the ruling's fallback applies: a named axiom (`storage.diskOk`), to be said on #50 first.

**The same structural point for the four workload fields.** `authRecordsFit`, `apply.backendUnderQuota`,
`grpcRepliesFit`, `leasePeersOk` are also unindexed opaque `Prop`s (no deployment or run argument), each a
premise of a trust-boundary axiom (`NewAuthStore`, `NewBackendQuota`, the gRPC server's, `leaseTimeToLive`). An
opaque `Prop` cannot be proved, from `WellFormed` or anything; "proved from the k8s workload's bounds" first
needs each re-expressed: indexed by what bounds it (the deployment's workload, or a ghost invariant of the run)
in the axioms that take it, or turned into a definition. That is an axiom change per field (review each).

**Internal obligations** (in `CrashDraft.lean`, untrusted; no axiom, no `sorry`: hypotheses of the skeleton):
| Obligation | Where | Estimate |
|---|---|---|
| `ObBootFacts`: `WellFormed → ∃ boot, BootFacts d.cluster boot` (`BootGoD.of_wf` has the ids; missing: `BootLog`, `wire`, `data` with the JSON length bound) | for `K8sBootC`'s discharge | 1-2 sessions |
| `ObEnv` `authRecordsFit` (no auth request) | after re-indexing | 0.5 incl. axiom change |
| `ObEnv` `leasePeersOk` (peers are members' handlers) | after re-indexing | 0.5 incl. axiom change |
| `ObEnv` `backendUnderQuota` (Go bound + a backend size invariant; bbolt's `Size()` must be modelled) | after re-indexing | 2-4 sessions, riskiest |
| `ObEnv` `grpcRepliesFit` (reply ≤ store contents) | after re-indexing | 1-2 sessions |
| `ObEnv` `diskOk` (verdict above) | OpenBackend/DBFilePath | 0.5-2 sessions |
| `ObEnv` `noExpiry`, `peerRequests` (`etcdEnv_of`) | done | 0 |
| `ObFsInit`: each machine's `FsInit` (the bridge's `Hfs`; `Robust`'s antecedent since D4a) | a bridge variant without `Hfs` | 0.25 |
| `K8sBootC`/`K8sBootCBad` (now over `CrashConds`, `Nat → state`) | etcd_safe's crash cluster start | as KC-2 |

## KC-5 (2026-12-01): the definition moves

The plan of KC-4's "Not done" paragraph, carried out as verbatim moves (no definition's or statement's text
changed; the declarations were compared block by block against the files before the move, and every
statement of the two statement files compared as text: identical).

- **etcd-dist**: new `Spec/.../examples/etcd/dist/Deployment.lean` (spec tier; imports only the two
  programs' `GeneratedProof` modules) holds, verbatim and under the same names, `Member`, `ServerCfg`,
  `Workload`, `Deployment`, the programs section (`deploymentLit`, `serverProg`, `clientProg`, `nodeProg`,
  `servers`, `clients`, `nodeMachines`, `machines`) and the bounds `etcdThreads`/`etcdSteps`.
  `Proof/.../etcd/dist/TopLevelDefs.lean` publicly imports it and keeps the rest (`nodeList`,
  `needsNoExpiry`, `memberId`, `ids`, bootstrap's results, start states, `EtcdEnv`, the ghost state).
  `etcd_robust`'s statement file is untouched (it reaches the module through `TopLevelDefs`).
- **k8s**: the content of `Proof/.../k8s/dist/TopLevelDefs.lean` (`Workload`, `Deployment`, `storeKind`,
  `compactorKind`, `compactorMachines`, `nodeCountZ`, `nodeCount`, `orchCount`, `deploymentLit`,
  `serverProg`, `orchProg`, `nodeProg`, `machines`) is now in `Spec/.../k8s/dist/TopLevelRobustness.lean`
  above the statements; the old file is deleted; its importers `DeploymentDefs` and `Start` import the
  statement file (`LocalDummy` imported etcd-dist's `TopLevelDefs`, not k8s's: unchanged). The statement
  file imports etcd-dist's Proof `TopLevelDefs` (defs tier, allowed) still, only for the no-crash
  statement's `BootFacts`/`EtcdEnv`/`ServerStart`/`ClientStart`; `k8s_robust.spec` itself needs only
  `Deployment.lean`'s names.
- `etc/exit-check.py` also scans a Spec `Deployment.lean` holding `initialize'` (otherwise etcd-dist's
  programs dropped out of it): still 108 program packages, ok.
- Checked: full build `20261201-235538-220107` green; `etc/tcb-report.py --check` and the collections
  `k8s-dist`, `etcd-dist`, `etcd-dist-lease`, `k8s` `--check` match their baselines (trusted definitions only
  moved); `etc/tier-check.py --check` ok, no new violation.

## KC-6 (2026-12-02): Upamanyu's review applied, the quota bound, ObBootFacts surveyed

Per Upamanyu's review (#50, coordinator-E's post after 00:07Z). Merged lean `a10161c0e4` (Perennial pin
unchanged, `d76fe0fd5`).

- **Empty directories, kvraft's path form.** `k8s_robust.spec`'s third condition is now, for each member `i`
  with member `m`:
  `∀ p ∈ [go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd", go!"/tmp/etcd-grove-wal/" ++ m.name ++ go!".etcd"],
     p ∈ (fsOf (σs i)).fs.roots.map (·.1) ∧ ∀ c, (fsOf (σs i)).lookup (joinPath p [c]) = none`
  (no `∃ j`, no `treeDur.entry`). `fsOf` is kvraft's and hraft's definition, the same one line
  (`abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world`), restated in the statement file:
  kvraft's (`KvRaft/`) and hraft's (`Dsverify/`) are in parts the main tree cannot import (each of the two
  has its own copy too). Sharing one would mean moving it to a base module (e.g. `GooseLang/Ext/Fs/`) and
  editing kvraft's and hraft's landed defs files: a follow-up, if wanted. `CrashDraft.CrashConds` rewired.
- **The 2 GiB quota bound** (Go `dist.WellFormed`, `examples/k8s/dist/deploy.go`): a new check after the
  compactor's, `Rounds < 2^20 ∧ Clients·Ops + Rounds·8400 < 2^19 − 2^16` (`quotaWrites`,
  `quotaRoundWrites`, `quotaReserve`), error "backend quota"; the derivation in the Go comment: quota
  `storage.DefaultQuotaBytes` = 2^31 (the cluster sets no `QuotaBackendBytes`), at most one 4 KiB bbolt
  page per write (the largest write, a store object, is under 160 bytes in bbolt), 2^16 pages reserved for
  the fixed part, the store's ≤ 1 write per unary operation (watchers write nothing), the compactor's per
  round `Writes` (400) + one `compact_rev_key` Txn per compaction of each of `Servers + 1` compactors at
  most every 20 ms during `apiserverAttempt` (40 s): 8400. Lean: `Deployment.QuotaOk` in `WellFormed`
  (`DeploymentDefs.lean`), `quotaOk_of` and the proof's new branch (`WellFormed.lean`). `TestWellFormed`
  checks the constants and refuses a deployment over the bound; `go test -short` passes; the test sizes
  (FullSizes 4·200 + 20·8400 = 168800) are well formed. Full build `20261202-010444-501630` green; `etc/goose.py
  --project k8s-dist --check` up to date.
  **Caveat for the `backendUnderQuota` proof:** the compaction count per round is a real-time bound (one
  compaction per 20 ms interval), not a count the model bounds: in Perennial's semantics a compactor's
  timer can fire any number of times during a round. The obligation's proof will need either a model of
  compaction freeing space (each compaction purges the previous `compact_rev_key` revisions) or a different
  argument; the Go bound is a true limit of the real deployment, not yet one the model can use.
- **`ObBootFacts`: surveyed, not started** (context budget). `boot` is constructible: entry `k` with
  term 1, type 1 and data `ccBootWire ps[k] ctxs[k]`. Then: `wire` by construction; `boot` (`BootLog`) from
  `ccDecodeV1_bootWire` (needs `ctxs.length = ps.length` and each context under 2^64 bytes); `lowNodup`/`lowNz`
  from the cluster's `WellFormed` (item 3) through `BootGoD.perm`; `cc` from `ccIdOf`/`ccDecodeV1` of
  `ccBootWire` and `id ∈ ps`. The two hard ones: `data` (`ccBootWire id ctx` within `2^27 − 64` bytes: a
  length bound on `bootGo.ctxs`, the `json.Marshal` model of a member, plus `cc1EncRaw`'s length) and `urls`
  (`bootURLsOk`: the boot members `membership.ccMemberOf` decodes from the contexts, their peer URLs valid
  UTF-8 and disjoint: a JSON round trip of a member, never proved before: putgetK's `BootLogFacts` carries
  `urls` and `data` as premises).

## KC-7 (2026-12-02): one shared `fsOf`; `ObBootFacts` proved

- **`fsOf`, one definition** (approved by coordinator-E, #50 01:09Z): `GooseLang/Ext/Fs/FsOf.lean` (a base
  module beside the file extension), `Perennial.fsOf [GooseExts] [ElemExt Fs.fsExt] (σ : state) : Fs.OsState :=
  extLocal Fs.fsExt σ.world`: the same body, generic over the list of extensions (the four copies fixed it by
  a local instance; at each use the instance in scope is the one the copy had, and `fsOf` is an `abbrev`, so
  the elaborated statements unfold to the same terms). In namespace `Perennial`, which every user is inside,
  so each statement's text stays `fsOf (σ …)`. The four local copies deleted (kvraft's and kvraft-udp's
  `TopLevelDefs`, hraft's `TopLevelCrashDefs`, k8s's statement file), each importing the module instead; no
  statement file of kvraft, kvraft-udp or hraft changed (`git diff` empty on their `Spec` files), and k8s's
  only by the import line and the deleted definition. None of the four is a `copy-part.py` copy
  (`etc/copy-part.py --check`: 0 differ).
- **`ObBootFacts` proved** (`CrashDraft.obBootFacts`), from `etcd_dist.bootFacts_of_wf` (new defs module
  `Proof/.../examples/etcd/dist/BootFactsWf.lean`): every well-formed etcd-dist deployment has `BootFacts`
  at `bootOf (bootGo.members (distURLs d) d.token)` (entry per peer: term 1, type 1, data
  `ccBootWire m.id (memberJSON m)`). Split as `bootCore_of_members` (`BootCore` of any member list from facts of
  the list alone) and the deployment's facts. The two parts the survey called hard were short with what
  exists: `data` from a length bound on `memberJSON (memberD d mm)` (≤ 1000 bytes: `decU64` ≤ 21 digits,
  name ≤ 200, peer ≤ 21 by `addrOk_length_le`, `jsonQuote_plain`) and `ccBootWire_length` (≤ ctx + 24);
  `urls` from the encoding/json model's round trip already proved for #34 (`bootGo.ccMemberOf_memberJSON`,
  at `memberPlain`: names `nameOk`, peer URLs `http://` + an `addrOk` address), so the boot members are the
  members, their URLs ASCII (`utf8Valid_of_ascii`), and pairwise disjoint because the ids are distinct
  (`members_ids_nodup`) and an id is a function of the one URL and the token (`memberD_id`). No axiom, no
  `sorry`; nothing left of `ObBootFacts`.

## KC-8 (2026-12-02): `authRecordsFit` and `leasePeersOk` re-expressed for k8s

Upamanyu's review (#50, coordinator-E's post 2026-12-02 00:07Z): re-express each workload field in its axiom,
indexed by the workload, prove it, with a fresh `axiom` review per changed axiom.

**Survey.**
- `authRecordsFit` (`Proof/.../etcdserver/InvBoot.lean:240`, `opaque … : Prop`): a premise of `auth.NewAuthStore`'s
  axiom and of the proved `NewServer.spec*`, threaded as `(Haf : authRecordsFit)` through ~90 single-process
  example specs and statements (putget3, auth, restart*, k8s etcd3/compactor/all, …). In the closures of
  `etcd_robust`/`k8s_robust*` (collections `etcd-dist`, `k8s-dist`) `auth.NewAuthStore`'s axiom is **not**
  reached: the axiom there is the interim `etcd_dist.NewServer_dist.wp_proof`
  (`Spec/.../etcd/dist/NewServerDist.lean`, `"%Haufit" ∷ ⌜authRecordsFit⌝`), taken through `MainLogger`,
  `MainDeploymentLogger`, `MainDeployment` (proved, premise `authRecordsFit →`) from `EtcdEnv.authRecords`
  (`server/AdequacyMember.lean`), and through `StartMemberDist`/`StartOneSlice` by putget's and putgetk's
  closed theorems (their own `(Haf : authRecordsFit)`). `NewServer.specG_dist on cmp` is per auth mode `on`;
  `MainLogger` calls it at `on = d.cfg.auth` (`cases hau : d.cfg.auth`). In the dist view every auth admin
  request is an interim axiom requiring `Γ.auth = true` (`Auth_UserAdd_dist`, `Auth_RoleAdd_dist`,
  `Auth_RoleGrantPermission_dist`, `Auth_UserGrantRole_dist`, `Auth_AuthEnable_dist`): no program of the closure
  sends an admin request to an auth-off cluster.
- `leasePeersOk` (`Proof/.../etcdserver/LeaseRead.lean:152`): a premise of `EtcdServer.leaseTimeToLive`'s axiom,
  threaded through the single-process lease examples (lease, leaseN, leaseexpiry, leasecatchup, authlease, all;
  `cluster3.StartMember` as `lm ≠ .none → leasePeersOk`). In the `etcd-dist`/`k8s-dist` closures **no axiom
  takes it** (`leaseTimeToLive.wp_proof` is not in either collection; the cross-machine lease reads are the
  interim `Lease_TimeToLiveOn_dist`/`Client_LeaseTimeToLive_dist`, which do not take it). Its only user there is
  `EtcdEnv.leasePeers`, which no proof reads (`AdequacyMember` passes `authRecords`, `underQuota`, `repliesFit`,
  `disk`); `PremiseWitness.etcdEnv_iff`/`etcdEnv_of` restate it.

**Proposal (minimal).**
1. `authRecordsFit`: index the interim axiom's premise by its auth mode, the opaque `Prop` unchanged (its
   meaning, "the run's auth records fit bbolt's value bound", is needed only where admin requests can reach
   the store, i.e. an auth-on cluster in the dist view). `NewServerDist.lean`:
   before `"%Haufit" ∷ ⌜authRecordsFit⌝ ∗`, after `"%Haufit" ∷ ⌜on = true → authRecordsFit⌝ ∗`.
   The proved specs `MainLogger`, `MainDeploymentLogger`, `MainDeployment`: premise `authRecordsFit →` becomes
   `(d.cfg.auth = true → authRecordsFit) →`. `EtcdEnv` (`TopLevelDefs.lean`): `authRecords : authRecordsFit`
   becomes `authRecords : d.cfg.auth = true → authRecordsFit`. putget/putgetk keep their statements
   (`StartMemberDist` passes `fun _ => Haf`). `auth.NewAuthStore`'s axiom and every single-process statement:
   unchanged. k8s: `d.cluster.cfg.auth = false` is a conjunct of k8s's `WellFormed` (`DeploymentDefs.lean:109`),
   so the field holds vacuously. Why it is sound (for the review): an auth-off member's store gets admin
   writes only from admin requests; in the dist view those exist only at `Γ.auth = true`, and in a real run of
   an auth-off deployment's programs none sends one (etcd-dist's workloads send auth requests only with
   `cfg.auth`; k8s's programs never call the Auth API), so the store stays at `authBoot`/`∅`/`∅`.
2. `leasePeersOk`: no axiom of the two closures takes it, so no axiom changes: the field `leasePeers` is
   dropped from `EtcdEnv` (`etcdEnv_iff`/`etcdEnv_of` lose their fifth conjunct). The single-process lease
   examples and `leaseTimeToLive`'s axiom are unchanged. When the cross-machine lease reads are translated
   (#24 S2), the premise comes back with the axiom that needs it, indexed by the deployment then.

Changed axiom for review: `etcd_dist.NewServer_dist.wp_proof` (its spec `NewServer.specG_dist`, the one line
above). Statement files (`etcd_robust`, `k8s_robust_nocrash`, putget, putgetk): text unchanged; `EtcdEnv`'s
meaning weaker (two fields), so the theorems over it are stronger.

**Done** (commit `490bb6b50e`; build `20261202-014733-648626` of the 6 leaves of the change, green; `etc/tier-check.py
--check` ok). Changed axiom, verbatim (`Spec/.../etcd/dist/NewServerDist.lean`, `NewServer.specG_dist`, the axiom
`etcd_dist.NewServer_dist.wp_proof`): before `"%Haufit" ∷ ⌜authRecordsFit⌝ ∗`; after
`"%Haufit" ∷ ⌜on = true → authRecordsFit⌝ ∗` (plus a two-line comment). No other axiom changed. k8s:
`CrashDraft.obEnv_authRecords` (from `WellFormed`'s `d.cluster.cfg.auth = false`) and `obEnv_of` (`ObEnv` from
`backendUnderQuota`, `grpcRepliesFit`, `diskOk`); `leasePeersOk` no longer a field. TCB: `etc/tcb-report.py --check`
matches (356/0/86: the axiom's name unchanged, the opaques still reached elsewhere); collections `etcd-dist-lease`,
`k8s` match; `etcd-dist` and `k8s-dist` differ by one line each, `opaque leasePeersOk` gone (baselines NOT updated,
pending the review). Follow-up after review: the docstrings of etcd-dist's and k8s's statement files still list
`leasePeersOk` among `EtcdEnv`'s fields (left untouched: statement files).

## KC-9 (2026-12-02): `go!` literals, AR-4's C2, `grpcRepliesFit` re-expressed for k8s, quota options

**1. `go!` literals** (the landed convention, rabia's): `k8s_robust.spec`'s two environment lines are now
`(crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →` and
`(etcdVerifyEnv = go!"" ∨ etcdVerifyEnv = go!"off") →` (same values; `CrashDraft.CrashConds` the same).

**2. AR-4's caveat C2** (`/shared/tmp/ar4/verdict.md`): added to the `Haufit` comment in
`Spec/.../etcd/dist/NewServerDist.lean` (comment only): the premise returns, unconditional or indexed by the
workload, if an Auth entry of `etcdSvc` is written for `Γ.auth = false` or a mode-off proposal form admits
admin kinds.

**3. `grpcRepliesFit`.**

*Survey.* Declared `Proof/google_golang_org/grpc/InvGrpcServer.lean:604` (`opaque … : Prop`; every reply a gRPC
server marshals encodes within `grpcReplyMax` = 2^48, counting a shared submessage or slice once per
reference; the doc's counterexample is a **nested** transaction whose reply repeats the keys per leaf). In the
`etcd-dist`/`k8s-dist` closures exactly one axiom takes it: `etcd_dist.Serve_dist.wp_proof`
(`Spec/.../etcd/dist/ServeDist.lean`, in the pure conjunct of the pre). Its users there: the proved
`MainLogger`/`MainDeploymentLogger`/`MainDeployment` specs (premise `grpcRepliesFit →`, both Serve_dist calls in
`MainLogger`), `EtcdEnv.repliesFit` (`TopLevelDefs.lean`) through `server/AdequacyMember.lean`,
`PremiseWitness.etcdEnv_iff`/`etcdEnv_of`, `CrashDraft.obEnv_of`; and putget's/putgetk's `Member` proofs
(their statements' own `Hrf`). Outside: `grpc.start'` (`grpcServeTok`'s disjunct `⌜grpcRepliesFit⌝ ∨
grpcRepliesBounded Svc`) and ~40 single-process example specs: unchanged.

*Why the premise is needed only with auth on.* The members' replies go to requests that reach them through
`Serve_dist`'s table `etcdSvc Γ mid`. With `Γ.auth = false` a client's KV requests use `etcdKvSvc`, whose Txn
entry (`etcdTxnSpecV`) requires `TxnModel.plain`: no nested transaction; every other request goes through the
auth-off `*_dist` axioms (`Watch_dist`, `RequestProgress_dist`, `Lease_*_dist`, `view.Client_Lease*_dist`;
`etcdSvcRest` has no law). Each such reply holds at most a bounded number of references to the store's
contents: a range, a deletion's previous values, a watch batch, a lease's keys each copy a key-value at most
once (keys-only ranges share the index's key slices, once per range), and a flat transaction has at most
`MaxTxnOps` = 128 operations (`examples/etcd/dist/server/server.go:124`, refused by `checkTxnRequest` above it).
The store is in bbolt, under its quota (`apply.backendUnderQuota`, the conjunct beside; 2 GiB default, the
dist server sets none), so a reply encodes within about 2^44 to 2^46 bytes < 2^48 (corrected after AR-5's C2: the store
the quota bounds can grow to about 32 GiB through unchecked tombstones, bbolt's file growth and uncommitted batched
writes; a transaction then copies at most 128 · 32 GiB = 2^42, and a Watch reply batches up to 1000 revisions with
`prevKv`, about 1000 · 2 · 32 GiB; the first version's 128 · (2 · 2^31 + 34 per key-value) < 2^41 left both out). With
auth on, `Txn_CommitOn_dist` admits nested transactions (F7 S11): the doc's counterexample, so the premise
stays there.

*Before/after* (the only axiom changed: `etcd_dist.Serve_dist.wp_proof`, through `Serve_dist.spec`):
- before: `⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧ …⌝`
- after: `⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ (Γ.auth = true → grpcRepliesFit) ∧ srvLevels (GF := GF) ∧ …⌝`

Proved specs: `MainLogger`, `MainDeploymentLogger`, `MainDeployment`: `grpcRepliesFit →` becomes
`(d.cfg.auth = true → grpcRepliesFit) →`. `EtcdEnv.repliesFit : d.cfg.auth = true → grpcRepliesFit`
(`etcdEnv_iff`/`etcdEnv_of` follow). putget/putgetk keep their statements (`fun _ => Hrf`). k8s: vacuous by
`WellFormed`'s `d.cluster.cfg.auth = false` (`CrashDraft.obEnv_repliesFit`; `obEnv_of` loses `hr`).

**4. `backendUnderQuota`: options (write-up only).**

*Survey.* `apply.backendUnderQuota` (`Proof/.../etcdserver/apply/Contracts.lean:770`, opaque: every `Available` of
the run's quotas answers true) is a premise of `storage.NewBackendQuota`'s axiom
(`Spec/go_etcd_io/etcd/server/v3/storage/NewBackendQuota.lean`); in the `etcd-dist`/`k8s-dist` closures it enters
through the interim axioms `NewServer_dist` (`%Hbuq`) and `Serve_dist` (the pure conjunct), from `EtcdEnv.underQuota`.
The workload's writes (`examples/k8s/dist/deploy.go:69-97`, KC-6): the store's at most `Clients·Ops`, and per round
the writer's 400 plus the compactors' `compact_rev_key` Txns. Those come from k8s's own compactor
(`k8s.io/apiserver@v0.37.2/pkg/storage/etcd3/compact.go`): `runCompactLoop` waits `c.clock.After(interval)`, then
`Compact` commits a Txn `If(Version(compact_rev_key) = t).Then(Put(compact_rev_key, rev))` (a write on every
success, whatever else happened) and, from the second success, `client.Compact(rev)` (logical: etcd's physical
compaction runs later, in its scheduler, and bbolt reuses the freed pages only after it). The servers' compactors
take a clock (`NewCompactor(cli, interval, clock.RealClock{}, nil)`, `examples/k8s/compactor/export.go:45`); the
shared one does not (`StartCompactorPerEndpoint` builds its own `RealClock`). In Perennial's semantics `After`
fires after any number of steps, so the model bounds the compaction Txns of a round by nothing but `Robust`'s step
bound (`etcdSteps` = 2^48, so ≥ 2^38 writes: useless against 2^19).

*Options.*
- **(A) Model the NOSPACE path; drop the premise** (D19h's option A). `Available` may answer false; the quota
  appliers refuse with `ErrNoSpace`, the alarm turns the member's writes into errors from then on. No `WellFormed`
  bound and no timing: the theorem then covers a full quota too. Needs: the quota appliers' and the alarm's specs
  (the capped applier, `raftRequest`'s NOSPACE refusals; the alarm is a raft entry, so the KV model gets a
  "writes refused" state), and every k8s program to stay safe on an error reply: the compactor already logs and
  continues; the store's operations report errors, which the checker must accept as definite failures (to be
  checked: `examples/k8s/dist/store.go`'s error handling; etcd-dist's workloads likewise). Cost: large (a new apply
  path through `NewServer`'s proof, the view specs' error outcome at NOSPACE, a fresh axiom review of
  `NewBackendQuota`), weeks; no new axiom name if `NewBackendQuota`'s axiom only loses the premise.
- **(B) A ghost space account tied to compaction** (proof side). Re-express the premise by the backend's live
  data (`backendUnderQuota` true while the uncompacted revisions fit) and prove that the compactor's Puts are
  reclaimed: each success compacts at the previous success's revision. Fails without fairness: the logical
  `Compact` returns before the physical compaction, which runs in etcd's scheduler; in the model that goroutine
  may never run while the timers keep firing, so no account the model maintains bounds the size. Not viable
  without a scheduler-fairness assumption (a new kind of trust).
- **(C) Bound the compactors' firings in the workload** (last resort: Upamanyu). The harness gives the servers'
  compactors a clock whose `After` fires at most `K` times per round (a counting `clock.Clock`, `K` = 2000 from
  the derivation, then never), and replaces the shared `StartCompactorPerEndpoint` by an equivalent per-endpoint
  sharing over `NewCompactor` with the same clock (its sharing logic is a map of endpoint to compactor). Then the
  compaction Txns per round are a count the model sees, `backendUnderQuota` can be re-expressed as "the
  cluster's revision stays below `quotaWrites`" (the KV model's revision: one per committed write) and proved
  from the deployment's `QuotaOk` plus a ghost count of the workload's writes. Cost: a Go change of the workload
  (and its tests: `compactor_test.go`'s timing checks keep `RealClock` underneath), a re-expression of
  `NewBackendQuota`'s premise by the revision (axiom review), days of proof; the cost to meaning: the shared
  compactor's real code path (`StartCompactorPerEndpoint`) leaves the workload.
- (Not an option: a `WellFormed` bound alone. The compaction Txns' number is not a function of the deployment in
  the model, whatever bound `WellFormed` states; nor `Robust`'s step bound, see above.)

*Recommendation:* **(A)**. It is the only route that needs neither timing nor a workload change, and it makes the
theorem true of a real deployment that does fill the quota (where today it is silent). Before committing to it,
a one-day probe: whether the k8s store's and etcd-dist's checkers accept a NOSPACE error reply (if a checker
panics on it, (A) needs that workload change too, and (C) becomes the cheaper one to put to Upamanyu).
First look (k8s): `examples/k8s/dist/store.go` panics only on a compacted error at no old revision (l. 145) and
on a non-linearizable history (l. 171); other errors are recorded as operations' outcomes, so a NOSPACE refusal
looks acceptable there (to be confirmed against the porcupine model's error outcomes).

**Done** (commit `ce5d5358fa`; build `20261202-023346-775551` of the 8 leaves, green; `etc/tier-check.py --check` ok).
TCB: `etc/tcb-report.py --check` matches (356/0/86: `Serve_dist`'s name unchanged, `grpcRepliesFit` still reached
through the auth-on paths). Collections `k8s` and `etcd-dist-lease` match; `etcd-dist` and `k8s-dist` differ
only by KC-8's line (`opaque leasePeersOk` gone), nothing new from KC-9. Baselines NOT updated. Axiom review of
the changed `etcd_dist.Serve_dist.wp_proof` pending.

## KC-10 (2026-12-02): AR-5's caveats; the (A) probe

**1. AR-5's caveats** (`/shared/tmp/ar5/verdict.md`, `Serve_dist`'s KC-9 change SOUND WITH CAVEATS): comment only,
in `Spec/.../etcd/dist/ServeDist.lean` below the KC-9 comment: C1 (the three constants of `serverConfig`,
`MaxTxnOps` = 128, `MaxRequestBytes` = 1.5 MiB, the default 2 GiB quota; the premise returns unguarded if any
becomes a deployment parameter), C2 (the bound is about 2^44 to 2^46: the store can reach about 32 GiB through
unchecked tombstones, bbolt's file growth and uncommitted batched writes, and a Watch reply batches up to 1000
revisions with `prevKv`), C3 (`grpcCliPI` opaque, `etcdSvcRest` with no law). § KC-9's arithmetic corrected in
place. Module built: build `20261202-113021-922771` (`Spec...etcd.dist.ServeDist`, green).

**2. The (A) probe** (the user, 2026-12-02: probe option (A) for about a day, then decide; `backendUnderQuota`
stays meanwhile). (A) = model etcd's NOSPACE path and drop the premise.

*a. etcd* (fork at `examples/go.mod`'s pin `fc5c79be47b2`, `server/v3`):
- **Where the quota is checked.** Twice. (1) In the gRPC layer, before proposing: `v3rpc/quota.go:38-52`
  (`quotaAlarmer.check`, for `Put`, `Txn`, `LeaseGrant`). If `Available` is false, it proposes the NOSPACE
  alarm (`s.Alarm`, synchronously, through raft) and returns `ErrGRPCNoSpace` (`codes.ResourceExhausted`,
  `api/v3/v3rpc/rpctypes/error.go:34`). Nothing is proposed: the write is not applied. (2) In apply:
  `apply/quota.go:36-61` (`quotaApplierV3`). **It applies the write first and then returns `ErrNoSpace` if
  `Available` was false (l. 38-41)**: a committed, applied write whose reply is an error. The answer depends on
  the applying member's own `Backend().Size()`, so members can disagree about the reply but not about the state.
- **`Available`** (`storage/quota.go:126-134`): true for cost 0 (reads, DeleteRange, read-only Txns), else
  `Size()+cost < quota`. `Cost` panics on other request types (l. 145): unreachable, since its callers pass
  only the three types.
- **The alarm.** If apply returns `ErrNoSpace` and no NOSPACE alarm is set, `applyEntryNormal`
  (`etcdserver/server.go:2019-2041`) logs and, in `GoAttach`, proposes the alarm (`raftRequest`), then triggers the
  waiter. If the server is stopping, `GoAttach` does not run: the waiter is not triggered and the client sees its
  context end. Not a panic. Applying the alarm (`apply/backend.go:109-136`, `v3alarm/alarms.go:62-73`) stores it
  in the backend's alarm bucket (`MustPutAlarm`), so it survives a restart and is carried in snapshots.
  `uberApplier.Alarm` then runs `restoreAlarms` (`apply/uber_applier.go:70-80`, `214-221`), which wraps the
  chain in `applierV3Capped`. Every member does this, at the alarm's log index.
- **After the alarm** (`apply/capped.go:33-46`): every `Put`, every `Txn` with cost > 0 (the larger of its two
  branches, whichever branch would run), and every `LeaseGrant` fail with `ErrNoSpace`, applying nothing.
  Reads, DeleteRange, Compact, LeaseRevoke and LeaseKeepAlive still work. This lasts until a Maintenance
  `Alarm DEACTIVATE`. No program of the deployment sends one (`etcdSvcRest` has no law; the k8s workload and
  etcd-dist do not call Maintenance), so in the model it lasts for the rest of the run, across restarts.
- **Panics or exits on the NOSPACE path:** none (grep of `server/v3` for `NOSPACE`/`ErrNoSpace`, and the code
  above). `MustPutAlarm`'s backend write is fatal only on a backend error, which is not this path. A full disk
  (ENOSPC) is a different matter, covered by `diskOk`.
- **What clients see:** `etcdserver: mvcc: database space exceeded` (ResourceExhausted) on Put, Txn with a Put,
  and LeaseGrant. After the alarm, nothing was applied. On the first over-quota apply, the write may have been
  applied. The client does not retry it (`client/v3/retry.go:54-90` retries only `Unavailable`). Compact and
  Lease revoke and keepalive are unaffected.

*b. k8s* (`examples/k8s/dist`, apiserver fork `ef23adaea1b3`):
- **apiserver.** `storage/etcd3/errors.go:31-75` translates only `ErrCompacted` and `ErrFutureRev`. A NOSPACE
  error reaches the caller unwrapped, as a plain error. The driver's `errOut` (`examples/k8s/etcd3/k8setcd3.go:1660-1692`)
  maps it to `EOther`, "the call may or may not have taken effect". The checker's `step` (l. 1277-1290) makes a
  failed write **pending** (it may linearize later or never) and treats a failed read as doing nothing. That is
  exactly what the `quotaApplierV3` case (applied, but replied with an error) needs. A model that read the error
  as a definite failure would be refuted by it.
- **Store orchestrator** (`dist/store.go`). It panics only on a compacted error at no old revision (l. 145) and on
  a non-linearizable history (l. 171). NOSPACE sets no `Compacted`. If the seeds fail (`SeedShared`), the run
  ends unchecked (`ended("the seeds failed")`): a safe end.
- **Compactor.** k8s's `compact.go:206-207` logs a failed `Compact` and keeps its old version and revision
  (l. 227-228). After the alarm its `compact_rev_key` Txn (it has a Put) always fails. `CompactRevision` stays
  where it was, so `CheckLog`'s monotonicity checks (`compactor/export.go:87-117`) hold. The writer skips failed
  Puts (`WriterAt`). k8s does not use leases (the store's objects have no TTL).
- **Proof side:** the view specs already admit this. `etcdPutSpecV`, `etcdTxnSpecV`, `etcdDeleteSpecV` and
  `etcdCompactSpecV` (`Proof/go_etcd_io/etcd/client/v3/KVService.lean:2470-2560`) give "the error outcome at
  every description" (`□ ∀ d, Ψe d`), with the update fired at most once (`kvOpAu1`). `Lease_Grant_dist` gives
  `err ≠ nil` with nothing promised. So a NOSPACE reply, whether the write was applied or not, is already an
  outcome every proved client (k8s's store, compactor and writer, and etcd-dist's checkers) handles. **No k8s or
  etcd-dist client spec or proof changes under (A).**

*c. Experiment* (throwaway copy `/shared/tmp/kc10/tree`: `examples/`, `third_party/`, `models/` copied. In
`examples/etcd/dist/server/server.go`'s `serverConfig`, `QuotaBackendBytes: kc10Quota()` (a constant set
per batch), and an observer goroutine that writes each member's `Backend().Size()` and NOSPACE alarm count
every 500 ms to `/shared/tmp/kc10/obs/<member>.log`. In `examples/k8s/dist/store.go`, counters of write and
read `EOther` outcomes appended to the result line. The committed workload is untouched). Commands:
`/shared/tmp/kc10/runs.sh` with `Q=<quota> N=<runs> [TAG=..] [SHORTFLAG= DIST_ROUNDS=1]`, under
`systemd-run --scope -q -p MemoryMax=32G`. It runs `GOWORK=off DIST_RUN=1 go test -count=1 -short -run 'TestDist$' -v`
in the copy's `examples/k8s/dist` (netns mode, member kills). Logs: `/shared/tmp/kc10/q<Q>[tag]-run<i>.log`,
observer logs in `obs-q<Q>...`.

Results. Every run exited 0, with **0 panics** in any log.

| quota (bytes) | mode | runs | outcome |
|---|---|---|---|
| 1 MiB | short | 1 | store checked, compactor checked. The backend stays at 20-24 KiB, so no NOSPACE. |
| 22000 | short | 5 + 3 | NOSPACE alarm raised in all 8, on every member, within about 3 s. In 4 runs the seeds failed: the store ended unchecked (a safe end) and the compactor was checked. In 4 runs the store was checked by the model. With counters, runs `c2`/`c3` had 51 and 48 writes ok, then 8 and 12 writes `EOther` after the alarm. The compactor was checked (10 of 10 logs) in all 8. |
| 40000, 80000, 160000 | short | 3 each | no NOSPACE (backend ≤ 68 KiB). All checked. |
| 200000, 1000000 | full sizes, `DIST_ROUNDS=1` | 1 each | no NOSPACE (backend ≤ 32 KiB: the workload is small). All checked. |
| 28000 | full sizes, `DIST_ROUNDS=1` | 3 | run 1: 1 write `EOther`, no alarm seen by the 500 ms observer. All checked. Run 2: alarm on all members mid-run, **454 writes ok, then 71 writes `EOther`**, 34 reads `EOther`. Store checked (model, 40 compacted errors accepted), compactor checked (100 of 100 logs, 20 rounds). Run 3: 119 member kills and 72 partitions, alarm on all members from about 3 s in; compactor checked (100 of 100 logs, 20 rounds); store **ended unchecked: porcupine timed out** (`CheckTimeout` 5 min; a safe end, Unknown). Probably the pending `EOther` writes widening porcupine's search, though the heavy faults may be enough on their own. |

Every round ran in netns mode with member kills (1 to 119 per round) and, where drawn, partitions. One cost
showed up: a run with many NOSPACE-pending writes can push porcupine to its timeout. That is an unchecked end,
never a panic, so it weakens the test but not the theorem. So in the model, a full quota, the alarm, the
capped applier, and the k8s store, compactor and checkers coexist without a panic, through member crashes.
The workload's backend never passes about 68 KiB. The default 2 GiB quota is about 30000 times above it, which
is why `QuotaOk`'s bound is loose in practice.

*d. Lean work for (A).* All of it is on the server side. Client specs and proofs do not change (b).
- **Trust boundary, weaker.** `storage.NewBackendQuota.spec` drops `apply.backendUnderQuota`, and `apply.isQuota`'s
  `Available` returns any `Bool` (`Contracts.lean:777-790`). The axiom says less, so its review is short.
  `backendUnderQuota` (opaque) is deleted. So are its premises in `NewServer_dist` (`%Hbuq`) and `Serve_dist`
  (the pure conjunct), `EtcdEnv.underQuota` (`TopLevelDefs.lean`), `PremiseWitness`, `CrashDraft.obEnv_of`, and
  the putget/putgetk adequacy files. Those are mechanical deletions, about 15 files. The interim axioms
  `NewServer_dist`/`Serve_dist` keep their names and lose a premise. Their axiom review then rests on the
  in-process proof doing without it.
- **Already modelled** (specs proved over any quota answer): the quota applier's "applied, then `ErrNoSpace`"
  (`quotaApplierV3__{Put,Txn,LeaseGrant}`), the capped applier (`applierV3Capped__*`, `newApplierV3Capped`),
  `restoreAlarms` over any alarm-store answer, `applierV3backend.Alarm`/`uberApplier.Alarm`, and the chain
  `apply.alarmChain on noSpace corrupt` (`apply/Chain.lean:99`).
- **New proof work:**
  1. **The chain is no longer constant.** The KV ghost state fixes the chain at start,
     `γk.ch0 = apply.alarmChain on false false` (`InvRequest.lean:250`, `:1024`). `ch0` appears in 79 files and
     `alarmChain` in about 30. Under (A) the chain at log index i is `alarmChain on (a NOSPACE alarm entry
     before i) false`. The KV model's replay of the log (`KVModelDefs`, `KVLemmas`, `KVApplyOn`,
     `KVOutcomeOn`, `ApplyCmpArm*`, `RestOn`, the snapshot walks `SnapApply*`, `ImageOn`) must carry it, and an
     alarm admin entry must be a log step that switches it. This is the bulk of the work.
  2. **`applyEntryNormal`'s NOSPACE branch.** It is dead today (`NoSpaceDead.lean`, `NoSpaceDeadOn.lean`,
     `NoSpaceDeadAdminOn.lean`, 716 lines). It must be proved instead: `GoAttach`, then `raftRequest` of an
     Alarm ACTIVATE, then `w.Trigger`, plus the stopping case where nothing is triggered.
  3. **`quotaAlarmer.check`'s alarm branch** (`v3rpc`, `InvQuota.lean`): `s.MemberID()`, `s.Alarm(ctx, req)` (an
     admin request through raft; it needs its own spec at auth off and on), then `ErrGRPCNoSpace`. The post's
     "returns nil" becomes "nil, or `ErrGRPCNoSpace` with nothing proposed".
  4. **The alarm store's persistence.** Restart (`restoreAlarms` at `NewServer`, `NewServerR`, the alarm
     bucket recovered from the backend) and snapshot install (`alarmStore.Recover`) must give the chain that
     matches the log. The invariants in `InvApplier`, `InvStart`, `InvBuild`, `AppliedOn` and `SnapApplyWalk`
     mention the alarm store today.
  5. **The dist view specs:** no change for KV. The view's error outcome is already unconstrained, and an
     update fires at most once (zero times when capped). Lease: `Lease_Grant_dist`'s error arm is already
     unconstrained. The lessor's ghost state must allow a lease granted under an error reply. Timeouts already
     force this, so the lease proofs should need no change (to confirm).
  6. **AR-5's bound** (`Serve_dist`'s auth-off `grpcRepliesFit` guard) survives. In Go the quota still bounds
     the store. The quota applier's "applied then refused" writes are bounded by the proposals in flight when
     the serving members' gRPC checks start refusing (at most etcd's apply-commit gap of 5000 entries ×
     1.5 MiB ≈ 7.5 GiB, within C2's slack). So the bound stays about 2^46. The guard's comment would cite the
     Go quota check instead of the premise.
- **Estimate:** 3 to 5 agent-weeks. Item 1 is about 60% of it, and touches the server's most-imported
  invariants: a long rebuild cone and a review of the KV model. Items 2-4 are about a week together. The
  deletions and the axiom review are 1-2 days.

*Verdict: (A) is clean, and costly.* No blocker was found:
- etcd never panics or exits on the NOSPACE path.
- The k8s workload and its checkers accept NOSPACE replies, including writes that were applied but answered
  with an error. This is shown by code reading and by the experiment: 0 panics and every check passing,
  including runs where writes failed with NOSPACE mid-run after the alarm.
- The client-side specs already admit the outcome.

What (A) needs is server proof work: the time-varying apply chain, and the three NOSPACE branches that are
dead today. **Recommendation:** take (A) if the user wants the theorem to cover a full quota. It needs no
workload change and no timing assumption. Its cost is concentrated in one place (item 1), which can be done
before the k8s crash theorem closes, or after it, since `backendUnderQuota` stays a named axiom until then.
If the multi-week server rework is not worth it now, keep the premise as a named axiom (the current plan).
(B) stays non-viable, and (C) is not needed: the probe found no reason to change the workload.
No etcd or k8s bug found; one documentation-level observation, not filed: etcd's quota applier answers
`ErrNoSpace` for a write it has applied (`apply/quota.go:38-41`). That is by design (the client cannot tell),
and etcd documents NOSPACE only as "the request failed", so a client that reads the error as "not applied" is
wrong. The k8s driver's checker reads it correctly as indefinite. Candidate `nonissues/` entry if wanted.

## KM-1 (2026-12-02): onto the new `lean` (Lean v4.36.0, Perennial 9e7bd1791)

Merged `lean` 80692d6314 into this branch (the v4.36 bump, 7b13b4df2b, and 89 commits after it). The
worktree moved to the new environment (`.lake/packages` a real directory of links into
/shared/lake-packages-9e7bd1791, `--packages=/shared/tmp/manifest-9e7b.json`, build seeded from
/shared/etcd-grove-inf9e7).

- Conflict: `Dsverify/.../hraftnet/TopLevelCrashDefs.lean`, which KC-7 edited to use the shared `fsOf`,
  was moved by `lean` into the part `Hraft/` (hraft-plain step A); took the deletion. `Hraft/`'s
  `Machines.lean` keeps its own `fsOf` (in the `hraftnet` namespace): the KC-7 unification does not reach
  the part; left as `lean` has it.
- The bump deleted the class `log.NewModel` (`log.wp_New` is proved now): **`k8s_robust.spec` drops its
  `[log.NewModel]` binder** (the approved bump change, as `lean` did for `k8s_robust_nocrash.spec`), and
  so do `CrashDraft.lean`'s `K8sBootC`/`K8sBootCBad` (one `_` fewer in `k8s_safe_of_boot`'s `intro`). No
  other renames reached this branch's files (its `fips140` premise already had the plain form `lean`
  adopted).
- `notes/status-history.md`: the driver had swapped two of `lean`'s lines; rebuilt as `lean`'s text whole
  plus this branch's seven lines.
- Full build: exit 0, 63872 jobs, build 20261202-132355-1374678. `etc/tcb-report.py --check`: matches
  (370 axioms, 0 sorries, 89 opaques). Collections: only etcd-dist and k8s-dist differ, by `opaque
  leasePeersOk` gone (KC-8, expected; baselines not updated). `etc/tier-check.py --check`: ok.

## KC-11 (2026-12-02): retiring `storage.diskOk` — survey and estimate

Upamanyu's review (#50, coordinator-E 2026-12-02 00:07Z): prove `storage.OpenBackend` and
`snap.Snapshotter.DBFilePath` with their bodies to retire `diskOk`, one named axiom until then. This
session surveyed the route and did the small follow-up; neither axiom is proved yet, so both stay, unchanged.

**What retiring means.** `diskOk = dbOpensOk ∧ snapOpensOk`, `snapOpensOk = (∀ ss, snap.dirReadOk ss) ∧
(∀ src dst, backend.renameOk src dst) ∧ dbCloseOk`. `dbCloseOk` is already `def … := True` (S3e: once
`DB.Close_kv` was a theorem with no error case, nothing produced `¬ dbCloseOk`; the specs that name it kept their
text, their premise trivial and their error case `False`). Mirror it: once each axiom is a theorem, turn the
opaque into `def … : Prop := True` (`InvOpen.lean`'s `dbOpensOk`, `snap/Defs.lean`'s `dirReadOk`; the only axioms
that name them are these two, checked by grep). `renameOk` is used by no axiom (`os.Rename` is proved, S5); it
can be made `True` the same way at no cost (`backend/` defines it). Then `storage.diskOk` is provable (`⟨trivial,
…⟩`): `ObEnv`'s `diskOk` obligation is discharged, and the ruling's fallback named axiom (not on this
branch: `grep` finds no `axiom` over `diskOk`) is never needed.

**`DBFilePath`** (`server/etcdserver/api/snap/db.go`, etcd fork `18ab647b0`). Untranslated because
`Code/go_etcd_io/etcd/server/v3/etcdserver/api/snap.toml` translates only `New`, three `Message` methods, the
package variables and `init.0` (its `imports` lack `fmt`, `path/filepath`, `fileutil`, `os`): a configuration
choice, no translator gap is known (`dbFilePath` is `filepath.Join(s.dir, fmt.Sprintf("%016x.snap.db", id))`).
Body: `fileutil.ReadDir(s.dir)`, `dbFilePath`, `fileutil.Exist(fn)`, else a `Warn` and `ErrNoDBSnapshot`. Its
spec's pre `backend.fileAt (snapDBPath sd id) D` is `onFs (∃ i, nameAtF … ∗ fileHoldsM i D)`: `nameAtF` holds
`osPathS R sd dq j`, a share of `callKey R sd` and `osNames j (.only [b]) 1 h` with `h.cur !! b = some (.file i)`,
exactly `ReadDir.spec`'s and `os.Stat.wp_fileAnySW`'s resources, and `onFs` brings `FsNoErrAll`. What is missing:
1. **A `ReadDir` with no error** (riskiest). `ReadDir.spec` keeps an error arm; under `dirReadOk := True` the
   spec's error arm becomes `False`, so the proof must refute it. `os.Open` has `os.Open.wp_dirSNE` (NsSNE.lean,
   `FsNoErrOn (· = p)`); `Readdirnames` has no NE variant, and the extension's `wp_osDirReadNextGenS'`
   (`GooseLang/Ext/Fs/TreeSharedRead.lean`) exposes only an `ENOENT → WGone` hook, not the step, so the
   `NoIoErr` argument (`IoCovers` covers `"DirReadNext"`, Premises.lean) needs a step-level variant, as
   `wp_osOpenDirGenSQ` has for `open` (then `wp_osDirReadNextSNE`, `os.File.Readdirnames.wp_dirSNE`, and
   `fileutil.ReadDir.wp_specNE` from `ReadDir.wp_core` with `ErrO`/`ErrR := False`). Untrusted proof work only.
2. `Sprintf("%016x.snap.db", id) = snapDBName id`: local, from Perennial's `fmt.wp_Sprintf_render` as
   `fmt.Sprintf_walName_of` does (`encode` by `decide`, `hexPad 16 = WalFs.hex16` by `fmt.hexPad16_uint`).
3. `filepath.Join` (spec exists), `fileutil.Exist` over `os.Stat.wp_fileAnySW` (its error arm carries
   `¬ FsNoErrAt (child sd b)`, refuted by `FsNoErrAll`), the `Warn` branch dead.
4. Retranslation: `snap.toml` adds `Snapshotter.DBFilePath`, `Snapshotter.dbFilePath` and the imports;
   `etc/goose.py --project etcd`, `--check`. Then the proof file replaces the axiom (`Link.lean` unchanged: it
   already passes `snap.Snapshotter.DBFilePath.wp_proof`; its callees become hypotheses, `etc/gen-link.py`).
Estimate: about 1 session (item 1 half of it).

**`OpenBackend`** (`server/storage/backend.go`). `storage.toml` translates `OpenSnapshotBackend`, `syncDir`
and others but leaves `OpenBackend` names only by choice ("its goroutine may panic: bbolt's `Open` failing"),
not for a translator gap (goroutines, unbuffered channels, `select` and `time.After` are translated and specified
elsewhere: `Spec/k8s_io/utils/clock/RealClock__After.lean`). The axiom's own doc says what discharges it: since
S3e `backend.New`'s panic arm needs `¬ dbOpenOk = ¬ True`, so the goroutine provably does not panic. Work:
translate `OpenBackend` and `newBackend` (storage's) with bodies (imports `time`, `features`); prove `newBackend`
(`DefaultBackendConfig`, `BackendPath`, the logger's `Info`s, the feature gate's `Enabled`, the mmap size under
`openMmapOk`, `backend.New`), and `OpenBackend` (the channel carrying `New`'s post from the goroutine, which pays
`New`'s `threadTok` with its fork token; the `select` with the timer, both arms; the deferred `Info`). The spec is
generic in the backend mode `md` (G1 (β): `.plain` and `.crash`, as `backend.New.spec`), so one proof covers
both. Estimate: about 1 session, more if `New`'s mode-generic post does not transfer through a channel cleanly.

**Order.** `DBFilePath` first (its item 1 is the only new model-level lemma), then `OpenBackend`; after each, the
opaque becomes `True` and `etc/tcb-report.py --check --update` drops one `axiom` line (and one `opaque` line).
Total about 2 sessions; then `diskOk` is a theorem (two `axiom` and three `opaque` lines fewer).

**Done here.** The follow-up: `Hraft/Proof/.../hraftnet/Machines.lean` imports the shared
`GooseLang/Ext/Fs/FsOf.lean` and drops its own `fsOf` (unused there: the hraft statement writes `extLocal Fs.fsExt
(σ k).world` inline, so its text is unchanged; `Hraft/Spec/` untouched). No Lean proof of either axiom started.

## KC-12 (2026-12-02): `snap.Snapshotter.DBFilePath` proved with its body

KC-11's plan for `DBFilePath`, carried out; its trust-boundary axiom is deleted. Commits on
`k8s-crash-scope/2026-12-01`: `8a04779d10` (the read), `726498f97b` (the translation), `a4963b7f2f`
(the proof), and this note.

**1. A directory read with no error** (the riskiest piece; untrusted, all in this repository: no
Perennial change). `NoIoErr` makes a covered call's errno 0 only when the step *has* a success, and a
`DirReadNext` from `.reading u s r` has one only if every untouched name the directory has was seen
(`u b ∧ present b → s b`), which nothing recorded. `PhOkS`'s reading phase now carries it
(`Ghost.lean`; kept by `phOkS_note`: a touched name leaves `u`, an untouched one keeps its presence, a
`mkdir` of the directory empties it; `slots_touched` new). Then `dirReadNext_noErr`
(`GooseLang/Ext/Fs/NoErrSpecsDirRead.lean`): a failing covered read fails only with `ENOENT`; with the
directory's path held (`osPathS`) it is reachable, so `wp_osDirReadNextPathSNE` has no error arm.
`wp_dirReadS`/`wp_osDirReadNextGenS'` take a hook (`Pe`, `hpe`) on a failing step's errno, from the
semantics' step (`wp_fs_stepMX`); their three callers pass `True`. On top: `os.File.Readdirnames.wp_dirSNE`
(`Proof/os/ReaddirnamesNE.lean`, takes `FsNoErrIno` and the path), `os.Open(File).wp_dirSNEOff`
(`NsSNE.lean`: the offset 0 too, which `Readdirnames` takes; `wp_dirSNE` now its corollary), and
`fileutil.ReadDir.wp_specNE` (`ReadDirNE.lean`, `ReadDir.wp_core` with both error predicates `False`).

**2. Translation.** `snap.toml`: `Snapshotter.DBFilePath`, `Snapshotter.dbFilePath`, imports `fmt`,
`path/filepath`, fileutil, `os`; `etc/goose.py --project etcd`; `etc/gen-init.py` (snap's initializer
imports the new packages' inits; rafthttp's `InitLinked` gains the fs instance variables; the PkgTables'
init orders). `etc/goose.py --check` not rerun (the output is the script's own).

**3. Proof** (`Proof/.../snap/Snapshotter__DBFilePath.lean`): at `theFs` (none: `fileAt` is `False`),
`FsNoErrAll` gives `FsNoErrOn (· = sd)` and `FsNoErrAt` of the file; the file's `nameAtF` names `sd` and
`snapDBName id` (`baseOf`/`parentOf` of `child`); `ReadDir.wp_specNE`; `Sprintf_render_of` with
`encode_snapDBName` (`hexPad16_uint`, `hex16_hexPad`); `Join` = `child` (`WalFs.join_child`, `sd` clean
and absolute by `osPathS_cleanAbs_keep`); `Exist` over `os.Stat.wp_fileAnySW` (error arm refuted). The
error arm of the spec is never taken. Callees: `sort.Strings`, `filepath.Ext`, `filepath.Join`,
`fmt.Sprintf`, `fileutil.Exist` (term, any instances); `etc/link-lean-first-server.txt` (and
`filepath_Ext`, `filepathlite_Ext` added), `etc/gen-link.py`'s server extra import of `fileutil.Exist`.

**Forms decided.** The spec's pre gains `isPkgInit snap` (first; SpecPlan's spec has it): the body
needs `fileutil`'s, `fmt`'s, `filepath`'s initialization and nothing in the old pre gave it. Its one
caller, `OpenSnapshotBackend`, discharges it (`iPkgInit` from `storage`'s). Ledger entry 2026-12-02. The
post is unchanged.

**Hard stop: `snap.dirReadOk` NOT made `True`.** KC-11 said only `DBFilePath`'s and `OpenBackend`'s
axioms name it; `snap.Snapshotter.ReleaseSnapDBs.wp_proof` (an axiom) does too: its post is
`⌜err = nil ∨ ¬ dirReadOk ss⌝`. With `dirReadOk := True` that axiom would claim `ReleaseSnapDBs` never
fails, a change of an axiom other than the deleted one. So `dirReadOk` stays opaque (and so does
`storage.diskOk`'s conjunct). To retire it: prove `ReleaseSnapDBs` with its body (its `ReadDir` is
`wp_specNE` now; its removals under `NoIoErr`), or have the axiom's owner approve the stronger statement.

**TCB.** See the report: one `axiom` line fewer (`snap.Snapshotter.DBFilePath.wp_proof`); no opaque gone.

## KC-13 (2026-12-02): KC-12 finished; `ReleaseSnapDBs` blocked by the snapshot directory's invariant

**KC-12 finished.** `etc/gen-specs-pkginit.py` (with `PERENNIAL_DIR` set: without it the script reads
another Perennial and rewrites ~400 modules) regenerated `SpecPlan.Spec.PkgInit...snap` (the imports of
`fmt`, `os`, `path/filepath`, fileutil); `--check` clean; full build green (build
`20261202-151107-1991412`). `etc/goose.py --check` clean (rc 0). `etc/tcb-report.py --check` showed only
`axiom snap.Snapshotter.DBFilePath.wp_proof` gone: removed from `etc/tcb-baseline.txt` and from the collections
`server`, `snapshot`, `putget-dist`, `etcd-all-single-process`, `etcd-dist`, `k8s-all-single-process`, `k8s-dist`
(the line deleted by hand, so KC-8's pending `opaque leasePeersOk` diffs in etcd-dist and k8s-dist stay as they were).

**Hard stop: `snap.Snapshotter.ReleaseSnapDBs` cannot be proved against its current spec.** The body
(`snapshotter.go:45-72`) removes every listed `<hex>.snap.db` below the index. A removal is a file-system
step on the claim of the name (`osNames j (.only [b])`). For a canonical index `j`, `snapDirBody` holds that
claim only when `j ∈ M` (`snapFileAt`) or `j ∈ F` (`fileFreeDur`); for `j ∈ E ∖ M` it holds none. Yet Go can
find such a name present and remove it:
1. a taken file (`snapDir_take`: the claim goes to the sealed `storage.snapHeld`, and the taker's `□ Rm j`
   into the invariant), still at its name before `OpenSnapshotBackend`'s rename: the proof has `Rm j` from
   its own premise, and nothing in the invariant refutes it (the axiom's docstring argues it from outside
   the logic: "no caller holds `Rm j` for a held `j`", `R'` sealed; a generic `Rm` cannot express it);
2. a pending file removed by an earlier release and brought back by a crash (`Rm j` covers it, no claim);
3. a saved index whose file a release removed, written again by Go's `SaveDBFrom` (the axiom models a
   saved index as kept and steps nothing).
So the body's `os.Remove` of such a name has no resource to step on. Proving it needs the invariant to keep
a claim on every canonical name (an `E ∖ M` name: present or absent, any contents), with the taker
returning the source name's claim after its rename: a change of `snapDirBody`, hence of what the
`SaveDBFrom`, `ReleaseSnapDBs` and `storage.Release` axioms (which take `snapDirInvH` whole) and
`snapDir_take`/the crash law mean. That is an interface change for the axioms' owner; not started.
`snap.dirReadOk` therefore stays opaque, and `storage.diskOk` with it. Not a refutation: case 1 is the
reviewed meta-argument (`notes/axiom-review/releasesnapdbs.md`); cases 2 and 3 are only where a body proof
gets stuck, worth a look by the axiom's reviewer.

**`OpenBackend`** not started (KC-11's estimate, about a session; and with `dirReadOk` opaque, `ObEnv`'s
`diskOk` would stay unprovable after it, only `dbOpensOk`/`renameOk` becoming `True`).

## KC-14 (2026-12-02): `OpenBackend` translated; its proof blocked by two premises its spec lacks

Upamanyu's route (#50): prove `storage.OpenBackend` with its body and delete its axiom. **Done:** the
translation (`storage.toml` adds `OpenBackend`, `newBackend`, imports `time` and `features`;
`etc/goose.py --project etcd`; `etc/gen-init.py`: storage's `Init`/`InitLinked` and the PkgTables;
`etc/gen-specs-pkginit.py` with `PERENNIAL_DIR` set: SpecPlan's storage PkgInit only; `etcdserver/apply/Base.lean`
imports `features.PkgInit`, whose instance storage's now needs). All three generators' `--check` and
`etc/goose.py --check` clean; full build green (build `20261202-153055-2204151`). The axiom stays,
unchanged; `dbOpensOk` and `backend.renameOk` stay opaque. **Not provable against the axiom's text**, for
two reasons KC-11's survey missed (both are environment facts the axiom folds into `dbOpensOk` or asserts
from the Go code; neither is a soundness finding: the reviews `notes/axiom-review/openbackend*.md` argue
them from outside the logic):

1. **`MemoryMlock`.** `newBackend` sets `bcfg.Mlock = cfg.MemoryMlock`; `backend.New.spec` (proved over
   bbolt's proved `Open`, which does not model `mlock`) needs `cfg.Mlock' = false`. `openPre` does not
   constrain `cfg.MemoryMlock'` (`openbackend-crash.md:80`: "`dbOpensOk` covers it"; InvOpen's header).
   With `dbOpensOk := True` nothing covers it, and with it opaque nothing in the logic can use it. So the
   body proof needs a new conjunct (`cfg.MemoryMlock' = false`, e.g. in `openPre`'s pure part or
   `openMmapOk`), discharged by `bootstrapBackend` from its `bootOk`'s configuration and, through it, by
   whatever states the server's configuration at the top: a change of `openPre`'s meaning (a statement
   change), or an `mlock` model in bbolt's `Open` (Perennial-side/extension work).
2. **`dbOpts` in plain mode.** `openOutM .plain` is `⌜noFsync = false⌝ -∗ backend.dbOpts γ.db`
   (`boltSyncs`: the `DB`'s `NoSync`/`NoGrowSync` persistently `false`), "the one thing the post holds that
   `New`'s proved post does not" (the spec's own header). `newOutM .plain` is `True`, and bbolt's
   `Open.spec` (plain) gives no `boltSyncs`. Proving it is untrusted work but a chain of stronger posts:
   bbolt's `Open.spec` success arm gains `⌜o.noSync = false ∧ o.noGrowSync = false⌝ -∗ boltSyncs γ`
   (`Open.wp_proofG`, `Proof/go_etcd_io/bbolt/Open.lean`, ~800 lines: the fields are stored from the
   options, `dbFixed`/`bMode` keep them as `↦□`), `backend.newBackend`'s and `New`'s posts gain
   `⌜cfg.UnsafeNoFsync' = false⌝ -∗ dbOpts γ.db` (`backend/newBackend.lean:234` already keeps `NoSync =
   NoGrowSync = UnsafeNoFsync` in `optsAtS`), and `newOutM .plain` (or the post beside it) carries it.
   About a session; no trust change, but bbolt's `Open.spec` is another package's API.

**What is left once (1) is decided:** (2), then storage's `newBackend` (`DefaultBackendConfig`,
`BackendPath`, the two `Info`s, the feature gate, the mmap size under `openMmapOk`, `New`, its panic arm
refuted by `dbOpenOk = True`) and `OpenBackend` (the channel carrying `New`'s post, the goroutine paying
`New`'s `threadTok` with its fork token, the `select` with `time.After`, the deferred `Info`), then the
axiom deleted, `dbOpensOk`/`renameOk := True`, the Link (`etc/gen-link.py --server`), and the baseline's
`axiom storage.OpenBackend.wp_proof` and two `opaque` lines removed by hand.

## KC-15 (2026-12-02): `OpenBackend`'s premises and the `dbOpts` chain (work in progress, uncommitted)

Decided by etcd-grove-03 (#50): `MemoryMlock` off as a premise discharged from the workloads' fixed configuration;
the stronger-post chain bbolt `Open` → `newBackend` → `New` for `dbOpts`. The agent stopped at its context budget
before a build, so **nothing of the Lean work is committed**: the whole diff is `/shared/tmp/kc15-wip.patch` (apply
with `git apply` on `41a934edf5`), each file lean-checked (`--fast`) with 0 errors where marked below.

**Done in the patch (forms decided):**
1. `storage.openMmapOk cfg` gains `∧ cfg.MemoryMlock' = false` (so `openPre` and `bootCfgOk` carry it without new
   conjuncts in `NewServer*`'s `%Hmmap`); `openMmapOk_of_quota_zero` and `etcdstart.bootCfgOk_of` take
   `cfg.MemoryMlock' = false`, every caller (`newServerMode`, `StartMemberAuth`, `MainLogger`, `auth/startServer`,
   `auth3/startMember`) passes `rfl` from its configuration literal. No top-level statement's text changes. Not checked.
2. `openPre`'s pure part gains `cfg.DataDir'.length < 2 ^ 60`: `OpenBackend`'s body calls `cfg.BackendPath()`, whose
   spec takes it (found here; KC-14 missed it). Both callers had it (`bootstrapBackend`'s `hdd`, `SnapApplyWalk`'s
   `hdd`). Not checked. Ledger entry 2026-12-02 (in the patch) records (1)-(3).
3. bbolt: `optsAtNoErrS l dq o sy` (`Spec/go_etcd_io/bbolt/Options.lean`: when `sy`, `NoSync`/`NoGrowSync` off;
   `optsAtNoErr_S`, `optsAtNoErrS_drop`); `Open.spec` takes `(sy : Bool)` after `D`, pre/post `optsAtNoErrS … sy`,
   success arm `… ∗ boltCloser γ ∗ (⌜sy = true⌝ -∗ boltSyncs γ)` (`OptsM` has no sync fields, so the brief's
   `o.noSync` became the index). `Open.wp_proofG` takes `Sy` with `hWsy`/`hWsyg`, `open_boltSyncs` (from
   `isBoltCoreP`'s `dblAt`), `open_ret` proves the wand. Checked: `Open.lean` 0 errors.
4. backend: `optsAtS_boltS` (BboltOptions); `newOutM` takes `noFsync`, plain arm `⌜noFsync = false⌝ -∗ dbOpts γ.db`
   (InvNew imports DbOpts); `New.spec`/`newBackend.spec` pass `cfg.UnsafeNoFsync'`; `newBackend.wp_core`'s `Y` is
   `DBNames → IProp GF`; `kvGlue_Open` takes `optsAtS … u u` and gives `⌜u = false⌝ -∗ dbOpts γ`. Checked:
   BboltOptions, InvNew, newBackend, New, NewPlain 0 errors. `openOutM` (InvOpen) now equals `newOutM` at
   `noFsync` by cases on the mode.

**Left:** check the unchecked callers (above; `etc/importers.py --uses openMmapOk_of_quota_zero`, `bootCfgOk_of`,
`openPre`), then the targeted build; storage's `newBackend` spec and proof (`DefaultBackendConfig` has no spec yet:
write one, or read its body; `BackendPath` with the new length premise; `zap.Duration`/`Int'`/`Logger.Info` under
`zapLoggerOk`; `FeatureGate.Enabled` from `isFeatureGate`; `New.spec` at `cfg.Mlock' = false` from `openMmapOk`, the
mmap bound from `openMmapOk`'s first conjunct, its panic arm refuted by `dbOpenOk`); `OpenBackend`'s proof (Perennial's
`Handshake` idiom on the unbuffered `beOpened`, `P v` = `newBackend`'s post at `v`, `Q` = `True`; the goroutine by
`wp_fork_tok_body`, its token paying `New`'s `threadTok`; the `select` as `Lock.LockWithTimeout`'s proof, the
`time.After` clause by `bag_recv_au`; `time.Now`/`Since`, `zap.String`/`Duration`, the deferred `Info`); then the
axiom deleted, `dbOpensOk := True`, `backend.renameOk := True`, `etc/gen-link.py --server` (with the manifest),
full build, `etc/goose.py --check`, TCB `--check` and the baseline/collection lines removed by hand.


## KC-16 (2026-12-02): pieces 1-2 built; piece 3 drafted (stopped at the context budget)

**Pieces 1-2** (KC-15's patch: `openMmapOk`'s `MemoryMlock' = false`, `openPre`'s data-directory bound, bbolt
`Open.spec`'s sync flag, the `dbOpts` chain through `newOutM`/`New`/`newBackend`; ledger 2026-12-02): full build
`20261202-182336-2484707`, green (63878 jobs); committed with this note.

**Piece 3, drafted, not checked** (`/shared/tmp/kc16-wip.patch`, apply on the pieces-1-2 commit):
- `Spec/.../storage/backend/DefaultBackendConfig.lean` + proof (`backendInit`'s three defaults; post: the defaults,
  `Logger' = lg`, `Path' = []`, `Hooks' = nil`, `Mlock`/`UnsafeNoFsync`/`NonBlockingDefrag` false, `Timeout' = 0`,
  converging with `SpecPlan`'s).
- `Spec/.../storage/newBackend.lean`: `OpenBackend.spec`'s pre plus `threadTok`, its post plus `threadTok`, no panic
  arm. `Proof/.../storage/newBackend.lean`: skeleton (pre destructured, package inits; `sorry` after `wp_auto`).
- `/shared/tmp/kc16/OpenBackend.proof.lean`: the replacement of `Proof/.../storage/OpenBackend.lean`'s axiom,
  skeleton (callees: `BackendPath`, `time.Now`/`Since`/`After`, `zap.String`/`Duration`, `Logger.Info`,
  `newBackend`; `wp_with_defer` then `sorry`). Plan: `chan.wp_make1 (V := GoInterface)`, `start_handshake` with
  `P v` = `∃ b γ, ⌜v = interface.mkOk … #b⌝ ∗` the spec's post, `Q = True`; `ipersist` the `cfg`/`hooks` cells;
  `wp_fork_tok_body` (the token pays `newBackend`'s); `wp_handshake_send`; `chan.wp_select_blocking` with
  `handshake_receive_au` / `bag_recv_au` (`time.After.spec_pkgInit`), then `wp_handshake_receive`; the deferred `Info`.
- Link lists edited (in the patch): `etc/link-lean-first-backend.txt` (`backend_DefaultBackendConfig:`),
  `etc/link-lean-first-server.txt` (`backend_DefaultBackendConfig: @`, `backend_New: @`, `storage_newBackend`,
  `storage_OpenBackend` with its callees in the proof's hypothesis order). Links not regenerated.

**Left:** finish the two proofs (`etc/lean-check.py --packages=/shared/tmp/manifest-9e7b.json`); then piece 4 as
KC-15's "Left" (axiom deleted, `dbOpensOk := True` in `InvOpen.lean`, `backend.renameOk := True` in
`InvSnapshot.lean`, `gen-link.py --backend` and `--server`, full build, `goose.py --check`, TCB `--check`: exactly
`axiom storage.OpenBackend.wp_proof`, `opaque storage.dbOpensOk`, `opaque backend.renameOk` gone from
`etc/tcb-baseline.txt` and the collections `server`, `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`,
`etcd-all-single-process`, `k8s-all-single-process`).

## KC-17 (2026-12-02): `storage.OpenBackend` proved; its axiom and two opaques retired

**Piece 3** (KC-16's draft finished): `backend.DefaultBackendConfig` (spec and proof as drafted, checked);
storage's `newBackend` (`Proof/.../storage/newBackend.lean`): the configuration's `if`s and logs stepped
generically (a `repeat (any_goals ...)` over `wp_if_destruct`, `zap.Duration`/`Int`, the field slice literal and
`Logger.Info`), the feature gate split on `openPre`'s disjunct (nil, or `isFeatureGate`'s `Enabled` of a server
feature), then `backend.New` in each of the 27 branches per gate case: the batch limit is `openLimit`, `Mlock` is
`MemoryMlock` (false, `openMmapOk`), the mmap size the default or a positive non-default quota's `q + q/10`
(`newBackend_mmap_le`: `sdiv` of a nonnegative word is `/`, then `openMmapOk`'s `2^46`), and `New`'s panic arm is
refuted by `dbOpenOk = True`; `openOutM`/`newOutM` unfolded to the same `match`. `maxHeartbeats 8000000` (the two
gate cases' branches in one declaration; ~2 min to check). `OpenBackend`
(`Proof/.../storage/OpenBackend.lean`, the axiom's replacement): `chan.wp_make1`, `start_handshake` with
`P v` = the spec's post at `v`'s backend and `Q = True`, the goroutine by `wp_fork_tok_body` (its token pays
`newBackend`'s and is given back), `wp_handshake_send`; the `select` as `Lock.LockWithTimeout`'s (`time.After`'s
bag clause, `handshake_receive_au` for the channel), the timeout path's log then `wp_handshake_receive`; the
deferred log on both paths. Link lists as drafted; `gen-link.py --backend`/`--server` regenerated.

**Piece 4**: `storage.dbOpensOk := True` (`InvOpen.lean`) and `backend.renameOk := True` (`InvSnapshot.lean`), docs
updated; TCB: `axiom storage.OpenBackend.wp_proof`, `opaque storage.dbOpensOk`, `opaque backend.renameOk` removed
from `etc/tcb-baseline.txt` and the collections `server`, `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`,
`etcd-all-single-process`, `k8s-all-single-process` (KC-8's `leasePeersOk` diffs left as they were).

Verified: full build `20261202-191754-2777854` green (63886 jobs, piece 3 and 4 together); `etc/goose.py --check`
clean; `etc/tcb-report.py --check` matched after the removals (368 axioms, 0 sorries, 87 opaques). **Left (coordinator's
decision):** the seven collections' `--check` now also report `NEW: axiom backend.newBoltLoggerZap.wp_proof` (an
existing axiom of the global baseline, already in the `backend` and `mvccfull` collections, now reached through
`backend.New` where `OpenBackend`'s axiom hid it); not added (the brief allowed exact removals only). `etcd-dist` and
`k8s-dist` still show KC-8's `opaque leasePeersOk` gone, as before.
