# A premise about the environment holds only where the environment is there

Branch `p2-su-envis/2026-12-24` (worktree `/shared/etcd-grove-wt/p2-su-envis`), on `lean` f080e8b0796. **Proposed, not approved.** It can land alone.

| commit | content |
|---|---|
| `86c98381cbf` | proposal, not approved: a premise about the environment holds only where the environment is there (Fs.EnvIs) |
| `4d1359381d3` | notes: Fs.EnvIs in place of Fs.EnvAll (ledger, STATUS, decisions) |

## What is asked

Three definitions change one word, `Fs.EnvAll` to `Fs.EnvIs`:

| definition | file | says |
|---|---|---|
| `http.noProxyEnv` | `Proof/net/http/Boundary.lean` | no proxy variable is set |
| `etcd_dist.noProxyEnv` | `Proof/.../examples/etcd/dist/S5Interim.lean` | the same, and the start is over |
| `EtcdVerifyOff` | `Proof/go_etcd_io/etcd/client/pkg/v3/verify/Env.lean` | `ETCD_VERIFY` turns no check on |

`EnvIs` is new, beside `EnvAll` in `GooseLang/Ext/Fs/World.lean`. That file is part of the extension's logic side, not of its semantics (`Impl`).

Old:

    def EnvAll P : Prop := ∀ (S : ExtSemantics fsExt) (hX : @HasExt _ _ _ fsExt S fs_interp), P (fun k => fsEnv k)

New, used by the three:

    def EnvIs P : Prop := ∃ (S : ExtSemantics fsExt) (hX : @HasExt _ _ _ fsExt S fs_interp), P (fun k => fsEnv k)

`EnvIs P` implies `EnvAll P` (`EnvIs.all`). All registrations at `fs_interp` read the same environment (`fsEnv_indep`), so where one exists the two say the same.

## Why

`EnvAll P` is true of any `P` if the extension is not registered at the interpretation `fs_interp`.
The proof chooses the interpretation. The program and the statement of a theorem do not fix it.
So a proof may register the same extension, with the same trusted semantics, at another interpretation. Then "no proxy variable is set" holds for free, whatever the environment.
Eleven axioms take one of the three facts as a premise. In such a proof the premise was no premise.

## Evidence

In the tree: `Proof/net/http/EnvAllFree.lean`. Lean's three standard axioms only (checked with `#print axioms`).
- `interp2`: `fs_interp` with an unused ghost type `Bool` in place of `Unit`. Its laws are proved.
- `interp2_has`: the extension is registered there, with the trusted semantics.
- `noProxyEnv_free2`: there the old premise holds of every environment.
- `wp_getenv2`: there `Getenv` still runs. So a program that reads its environment is not excluded.
- `not_noProxyEnv2`: the new premise is false there.

**No proof of a whole program was written.** It would have to redo the initializers' proofs at `interp2`. We see no obstacle, but we did not try.
The review of `grpcCliPI_first` found this (`/shared/tmp/ps2/p2-su-review-preface/REPORT.md`, F1).

## Which axioms rely on it

From the closure of each axiom's statement (`etc/tcb-report.py`'s `dh` lines), not from a search of the text:

| axiom | through |
|---|---|
| `http.ClientGet_implOk`, `leasehttp.ClientDo.implOk`, `transport.NewTimeoutTransport.implOk`, `EtcdServer.monitorClusterVersions.implOk` | `http.noProxyEnv` |
| `bootstrap.wp_proofOne`, `.wp_proof_dist`, `.wp_proofRestart`, `.wp_proofUnserved`, `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto`, `EtcdServer.monitorStorageVersion.implOk` | `http.noProxyEnv` and `EtcdVerifyOff` |

- `EtcdVerifyOff` **is** relied on: the four `bootstrap` axioms take it as a premise, and the other three through `backend.isBackend`. With `ETCD_VERIFY=all` the backend's lock checks panic. So it is repaired too.
- `etcd_dist.noProxyEnv`: no axiom's statement reaches it. It is repaired because it goes to and from `http.noProxyEnv` by unfolding, and would no longer prove it otherwise.
- In all eleven the facts are in the precondition, or in the precondition of a triple the axiom gives, or in a returned `isBackend` of an axiom that takes `EtcdVerifyOff`. So each axiom claims the same or less.

### Other facts of the same shape

We listed every constant in the statement closure of every axiom (Perennial's too, 32 groups) whose body binds a registration, a semantics or an interpretation
(`scan.lean`, `scan.py`, `scan.log`). Most are structure types, or say `∃`, or are `False` where the extension is missing (`backend.onFs`, `idIssueFragD`, `clockTieX`, `httpProtoAtG`): safe.
Two more are "for every registration":
- `lease.xS3` (the clock's step condition), in four axioms. It occurs only as the hypothesis of an implication inside an invariant that the axioms take. If it holds for free, the caller must prove more, not less. Left.
- `Perennial.machineClockLbAny`, in 69 axioms, through `time`'s package fact: "`startNano + 1` is the time of a reading `mono`, and the clock has read at least `mono`".
  The second half can be free. But the first half fixes `mono` by the value the initializer really stored, and that is a real reading (readings of at most 1 ns are not told apart), so the fact stays true. We did not read all 69 texts for one that gives a clock bound from it.
  Left: it is Perennial's, and because the fact stays true, no axiom is weakened by it. An `∃` there would be cleaner; that is a change to propose to Perennial.

## Users

Four proofs make one of the facts, and each has the extension in scope: `envAll_of` becomes `envIs_of` in `dist/client/proxyEnvSet`, `dist/server/proxyEnvSet`,
`dist/putget/AdequacyMember` and `etcdVerifyOff_of_env`. All others pass the facts on, or read them with `.get`, and did not change.

## Results

Full build: passes (85,849 jobs), no `sorry`, no new axiom. Base: a full run of `lean` f080e8b0796 with the same scripts.

**Rows.** On `lean` 0 rows are open. Here 11 are, all by meaning: the eleven axioms above, and no other. No axiom is added or lost (316 before and after).

| axiom | baseline | now |
|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 193657149625632810 | 17011659736889519641 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 12843284939884407678 | 3925851892992362313 |
| `EtcdServer.monitorClusterVersions.implOk` | 6337268026997700240 | 15805678621980281617 |
| `EtcdServer.monitorStorageVersion.implOk` | 474350377116055540 | 8195050813593611803 |
| `bootstrap.wp_proofOne` | 6815657082660583030 | 522395616107279213 |
| `bootstrap.wp_proofRestart` | 10609099238804917318 | 948448400394284417 |
| `bootstrap.wp_proofUnserved` | 13224778851197382811 | 4153841365385052456 |
| `bootstrap.wp_proof_dist` | 5055480188505615090 | 997187067127820645 |
| `http.ClientGet_implOk` | 5814865844614668936 | 5058295824391224745 |
| `leasehttp.ClientDo.implOk` | 13607510879857225727 | 3758860569519853670 |
| `transport.NewTimeoutTransport.implOk` | 11137816158578094010 | 16897210441625916923 |

**Collections.** All match on `lean`. Here the only differences are these axioms' values. No baseline was updated.

**Closures** of `etcd_robust`, `etcd_robust_nocrash` (53,912 constants each) and `k8s_robust` (61,277): identical, constant by constant. None of the three definitions is in them. No top-level statement changes text, gains a hypothesis or loses instances.

**Gates.** Fails only for the eleven rows: the trust-base check, and 13 collections that hold those axioms (78 match). They pass once the baseline takes the new values, on approval. Everything else passes, also `pin`, `model-param` and `api`, which are `ok` here.

## Not checked

- No proof of a whole program that uses the hole.
- That each axiom claims less was read off the eleven texts, not proved in Lean.
- The judgement of the other predicates under "Other facts of the same shape" is by reading; the list itself was computed.

## What could go wrong

- A later proof that has no extension in scope can no longer make the fact. That is the point.
- `EnvAll` stays, with a warning, because `EnvIs` is read through it. No axiom reaches it now.
