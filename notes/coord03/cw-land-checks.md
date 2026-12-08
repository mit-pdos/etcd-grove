# cluster-writers: land checks for the 35 axiom-fingerprint moves

Branch `cluster-writers/2026-12-08`, worktree `/shared/etcd-grove-cw`, head **1866eecfbc** (on lean aef24f7ff9, still
lean's head at 2026-12-08 ~21:00; no merge). Supporting data: `/shared/tmp/coord-03/cw-land-checks-data/`.

## Summary

| check | result |
|---|---|
| 1a. definitions the 31 init-only axioms reach that changed | **wider than the `isPkgInit` chain**: the chain (`version.isPkgInit_inst`, now reaching `models_lab.jsoncodec.isPkgInit_inst`) **plus** the Goose-generated `Assumptions` classes (4 constants) and 52 newly translated `.impl`s that those classes now name. All of these are typeclass hypotheses of the axioms (see 1a) |
| 1b. `isPkgInit` only in preconditions (31) | pass for every `isPkgInit` that changed. One axiom, `New_user_dist`, has `isPkgInit` of *other* packages in its post (through `isNewClient`); its `isPkgInit` reach is unchanged (1c) |
| 1c. init-returning axioms | `etcd_dist.authd.New_user_dist.wp_proof` only (post `isNewClient`), and its `isPkgInit` content did not change |
| 2. the 4 bootstrap moves | pass: only `bootOkK`/`bootOkRK` changed (post only), `"#Hisc" ∷ clusterApplyRest` became `"%Hclnn" ∷ ⌜bc.cl' ≠ null⌝`, which weakens the post. The chain and `Assumptions` changes are the same as in 1a (pre and binders) |
| 3. `[HasExt reflectExt]` | pass: no `TopLevelRobustness`/`TopLevelDefs` file changed. All 7 top-level statements that reach the changed theorems are over `etcdNetExts`, which registers `reflectExt` (`etcdNetExts_hasReflect`) |
| 4. `etc/gates.sh` | **FAILED**, in 3 checks: tcb (exactly the 35 approved fingerprints), collections (15 collections, every changed line one of the 35), and **axiom-tok** (4 stale entry keys of the bootstrap axioms: *not* a fingerprint, so not covered by E's approval; see 4) |

## 1. The 31 init-only moves

**How.** `etc/tcb-report.py --check` names the reached constants whose hash changed (`fp_explainer` → `fp_diff`,
`dh_reach` over the `dh` lines). It does so only when `.lake/tcb.prev.json` holds a run whose fingerprint equals the
baseline's. The worktree had no prev file. `/shared/etcd-grove-ob1`'s tcb.json is from ff3f6bd65d (Dec 3), not
aef24f7ff9. I checked the existing runs' deep fingerprints against `etc/tcb-baseline.txt` for the 35 axioms:
`/shared/etcd-grove-tw/.lake/tcb.prev.json` (tw contains aef24f7ff9) matches **35/35**, while ba0's matches 29/35 and
tw's tcb.json 31/35. A deep fingerprint hashes the axiom's type together with every reached constant's hash, so equal
fingerprints mean the same reached constants with the same hashes. That makes this file equivalent to a lean
aef24f7ff9 run for these axioms, and I used it instead of building lean afresh (a copy is
`cw-land-checks-data/tcb.prev-baseline-fps.json`). With it in place,
`etc/tcb-report.py --check --reuse` names the changes (`check-reuse.txt`). `fpdiff.py` computes the same diff untruncated,
per axiom, with the script's own functions (`fpdiff.json`), and its output matches the script's.

### 1a. What changed in what the 31 reach

The union over the 31 axioms. Nothing reached before is gone.

* **changed (5):**
  * `go_etcd_io.etcd.server.v3.etcdserver.version.isPkgInit_inst`, the `isPkgInit` chain. Its source is unchanged
    (`Proof/.../api/membership/PkgInit.lean`: `define_is_pkg_init (errorsNewVars versionErrMsgs)`). Its hash changed
    because the package now imports `models.lab/jsoncodec` (`Code/.../version.lean` `info'.pkgImportedPkgs`). In the dh
    graph, its direct references gained exactly `models_lab.jsoncodec.isPkgInit_inst` and
    `pkg_id.models_lab.jsoncodec`. `jsoncodec.isPkgInit_inst` itself is unchanged (hash 1462774131707661230 in both runs)
    and was already reached by these axioms.
  * `version.Assumptions`, `version.DowngradeInfo.TypeAssumptions`, `api.membership.RaftCluster.TypeAssumptions`,
    `storage.schema.membershipBackend.TypeAssumptions`. These are **not** in the expected chain. They are the
    Goose-generated `Prop` classes of the translated packages (`Code/.../version.lean:2304` `class Assumptions`:
    `FuncUnfold`/`MethodUnfold` facts tying each name to its body, plus `import_*_Assumption`). They grew because the
    branch translates `SetVersion`, `UpdateAttributes`, `SetDowngradeInfo`, the two schema savers and `DowngradeInfo`'s
    JSON model with their bodies (`version.toml`, `membership.toml`, `schema.toml`, `etc/goose.py`). They also gained
    `import_jsoncodec_Assumption`.
* **now reached (52):** exactly the bodies those classes now name. These are `RaftCluster.{SetVersion,
  UpdateAttributes,SetDowngradeInfo}.impl`, `membershipBackend.{MustSaveClusterVersionToBackend,
  MustSaveDowngradeToBackend}.impl`, `DowngradeInfo.JSONModel{Marshal,MarshalPtr,Unmarshal}.impl`, and version's
  `jenc*`/`jdec*`/`jsonSetErr`/`jsonDepthErr`, each with its `.impl`. The full list is in `fpdiff.json`. Every one is
  a translation (`Code/`), trusted with the translator.

The classes reach the axioms only as **instance binders**. Each spec's section has `variable [package_sem :
go_etcd_io.etcd.server.v3.etcdserver.Assumptions]`, `[... api.v3rpc.Assumptions]`, and so on. For example, the path
`KV_GetOn_dist.spec → v3rpc.Assumptions → version.Assumptions` and the path
`leaseTimeToLive.spec → etcdserver.Assumptions → membership.Assumptions → RaftCluster.TypeAssumptions`; the same
holds for `isNewClient`. A stronger hypothesis class makes each axiom weaker, not stronger. By group:

* **13 axioms reach only `version.isPkgInit_inst`:** `EtcdServer.{monitorClusterVersions,monitorStorageVersion,
  rangeStream}`, `NewRaftLoggerZap`, `etcd_dist.{NewPeerHandler_dist,Serve_dist}`, `lease.Lease.expired`,
  `leasehttp.RenewHTTP`, `membership.RaftCluster.String`, `storage.NewBackendQuota`,
  `txn.{WarnOfExpensiveRequest,WarnOfFailedRequest}`, `v3rpc.logUnaryRequestStats`.
* **17 axioms reach only the 4 `Assumptions` classes and the 52 new bodies:** `etcd_dist.{Watch_dist,
  RequestProgress_dist}` and the 15 `etcd_dist.authd.*_dist`. They do **not** reach `version.isPkgInit_inst` at all.
* **1 axiom reaches both:** `EtcdServer.leaseTimeToLive`.

### 1b. Where `isPkgInit` occurs in the 31 types

The two scripts used are `prepost.py` and `classify.py`. `prepost.py` takes each axiom's spec (all 31 spec files
and axiom files are unchanged versus lean). It finds the spec's direct `isPkgInit` mentions and the constants the spec
names that reach any `isPkgInit` instance in the dh graph. `classify.py` places each of these textually: the binders,
pure premises and first `{{ … }}` count as pre; the second `{{ … }}` counts as post.

* `version.isPkgInit_inst` (the changed one) is reached by 18 of the 31 (`paths.py`). In every case it comes in
  through the spec's own `isPkgInit (PROP := IProp GF) pkg_id.<pkg>` conjunct in the **pre**. For leaseTimeToLive,
  rangeStream, NewPeerHandler_dist and Serve_dist it also comes in through `isServerReadM`, `srvPeerServeOk`,
  `memberUpL` and `memberUpOnL`, all of them in the **pre**. No post reaches it.
* **Any package:** every direct `isPkgInit` is in the pre (no occurrence in any post). Of the spec-level predicates
  that reach any `isPkgInit` instance, every one sits in the pre, with one exception: `New_user_dist`'s post
  `isNewClient` (1c).

| axiom | spec file | changed reached defs | reaches `version.isPkgInit_inst` via | `isPkgInit` in pre (packages) | in post |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean` | isPkgInit_inst + Assumptions x4 (+52 new `.impl`s) | spec pre (also `isServerReadM`, pre) | `go_etcd_io.etcd.server.v3.etcdserver` | none |
| `EtcdServer.monitorClusterVersions.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorClusterVersions.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver` | none |
| `EtcdServer.monitorStorageVersion.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorStorageVersion.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver` | none |
| `EtcdServer.rangeStream.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__rangeStream.lean` | isPkgInit_inst | spec pre (also `isServerReadM`, pre) | `go_etcd_io.etcd.server.v3.etcdserver` | none |
| `NewRaftLoggerZap.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewRaftLoggerZap.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver` | none |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewPeerHandlerDist.lean` | isPkgInit_inst | spec pre (also `isServerReadM`, `srvPeerServeOk`, pre) | `go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp` | none |
| `etcd_dist.RequestProgress_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/WatchDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3`, `go_etcd_io.etcd.api.v3.etcdserverpb`, `context` | none |
| `etcd_dist.Serve_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean` | isPkgInit_inst | spec pre (also `isServerReadM`, `memberUpL`, `memberUpOnL`, pre) | `github_com.mit_pdos.etcd_grove.examples.lib.etcdstart` | none |
| `etcd_dist.Watch_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/WatchDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3`, `go_etcd_io.etcd.api.v3.etcdserverpb`, `context` | none |
| `etcd_dist.authd.Auth_AuthEnable_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthAuthEnableDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Auth_RoleAdd_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthRoleAddDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthRoleGrantPermissionDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Auth_UserAdd_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthUserAddDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthUserGrantRoleDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.KV_DeleteOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/KVDeleteOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.KV_GetOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/KVGetOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.KV_PutOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/KVPutOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Lease_GrantOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/LeaseGrantOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Lease_LeasesOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/LeaseLeasesOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Lease_RevokeOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/LeaseRevokeOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/LeaseTimeToLiveOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.New_user_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewUserDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3`, `go_etcd_io.etcd.api.v3.etcdserverpb` | `isNewClient` (other packages; see below) |
| `etcd_dist.authd.Txn_CommitOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TxnCommitOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3` | none |
| `etcd_dist.authd.WatchOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/WatchOnDist.lean` | Assumptions x4 (+52 new `.impl`s) | not reached | `go_etcd_io.etcd.client.v3`, `go_etcd_io.etcd.api.v3.etcdserverpb`, `context` | none |
| `lease.Lease.expired.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/lease/Lease__expired.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.lease` | none |
| `leasehttp.RenewHTTP.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewHTTP.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.lease.leasehttp` | none |
| `membership.RaftCluster.String.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__String.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver.api.membership` | none |
| `storage.NewBackendQuota.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/storage/NewBackendQuota.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.storage` | none |
| `txn.WarnOfExpensiveRequest.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOfExpensiveRequest.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver.txn` | none |
| `txn.WarnOfFailedRequest.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOfFailedRequest.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver.txn` | none |
| `v3rpc.logUnaryRequestStats.wp_proof` | `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/logUnaryRequestStats.lean` | isPkgInit_inst | spec pre | `go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc` | none (post `True`) |

Limit of the check: the dh graph covers only this repository's constants. A Perennial-defined predicate in a post that
mentions `isPkgInit` inside would not be seen. The Perennial pin did not move, so none of those changed.

### 1c. Init-returning axioms

* **`etcd_dist.authd.New_user_dist.wp_proof`** (`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewUserDist.lean`).
  Its post on success has `isNewClient cl eps V`, which reaches many `isPkgInit` instances: the gRPC, protobuf and
  client packages', bbolt's, `encoding/base64`'s, and others. It does **not** reach `version.isPkgInit_inst`. The
  only changed constants it reaches are the 4 `Assumptions` classes and the 52 new bodies, which come in through
  `isNewClient → v3rpc.Assumptions` (an instance argument). So the `isPkgInit` it returns is unchanged.
* No other axiom of the 31 returns `isPkgInit`.

## 2. The 4 bootstrap moves (`bootstrap.wp_proof{One,Restart,Unserved,_dist}`)

* Their spec files (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrap{One,Restart,Unserved,Dist}.lean`) and axiom
  files (`Proof/…/bootstrap{One,Restart,Unserved,Dist}.lean`) are **unchanged** versus lean.
* Changed constants reached (`fpdiff.json`): `bootOkK` (One, Unserved, _dist) or `bootOkRK` (Restart). Besides these,
  the same 5 as in 1a, which enter through the pre's `isPkgInit pkg_id.go_etcd_io.etcd.server.v3.etcdserver` and
  through the instance binders. There are 52 newly reached bodies (the same set as 1a's). The constants no longer
  reached are 78 for One and Unserved, 73 for _dist and 32 for Restart: `clusterApplyRest` and what only it reached
  (`apply.isClusterRest`, `restSetVersion`, `restUpdateAttrs`, `cPre`, `cPost`, `srvClusterRW`, `srvRestOwn`, ...).
* `bootOk`/`bootOkR` occur **only in the post**:
  * One: the post's `bootOk …`, at specOne's lines 30-31.
  * Unserved and Dist: `⌜err ≠ nil⌝ ∨ ⌜err = nil⌝ ∗ bootOk …`.
  * Restart: `bootstrapRestartContract`, in the posts of its two triples (`InvRestart.lean:1163`, `:1219`). Nothing
    else in the contract names it (`bpath.py`: the specs reach `bootOkK`/`bootOkRK` only through `bootOk` or
    `bootstrapRestartContract`).
* **The diff.** These are the only hunks in either definition:
  * `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean` (`bootOkK`): old line 479
    `"#Hisc" ∷ clusterApplyRest bc.cl' ∗` became new line 481 `"%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗` (hunk `@@ -476,7 +476,9 @@`, plus
    two comment lines).
  * `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRestart.lean` (`bootOkRK`): old line 865 became new line 867, the
    same change (hunk `@@ -862,7 +862,9 @@`).
* **It weakens the post.** The conjunct is a top-level `∗` under `bootOkK`'s outer `∃`, not under a wand. At lean,
  `clusterApplyRest c` is `⌜c ≠ null⌝ ∗ □ ∀ … -∗ apply.isClusterRest …` (`SnapRO.lean:290`, at aef24f7ff9), so the new
  conjunct is its first conjunct alone, and `clusterApplyRest c ⊢ ⌜c ≠ null⌝`. The posts are positive occurrences, so
  each axiom asserts less.
* The same branch also changes `clusterApplyRest`/`clusterApplyOk`'s definitions (their wands gain premises). Neither
  is reached by the 4 axioms any longer. The laws `bootClusterRows.spec`/`bootClusterRowsR.spec` are weakened the
  same way (`clusterApplyRest c` became `⌜c ≠ null⌝`); they are not fingerprinted axioms.

## 3. `[HasExt reflectExt]`

* The branch adds it to:
  * `Results.lean`: `server_new_auth_on`, `wp_NewServer{G,GAt,GAtA,R,RAt}`;
  * `NewServerOneLinked.lean`: `wp_NewServerOne`, `wp_NewServerSoloFresh`, `wp_NewServerSoloStopped`;
  * the etcdstart `Link.lean`: its 11 `wp_newServer*`/`wp_BuildServer*` theorems, which the brief did not list;
  * the new `Link.lean` theorems `encoding.json.wp_MarshalDowngradeInfoPtr`, `wp_MustSaveDowngradeToBackend`,
    `wp_clusterRestLaw`.

  `server_new_auth_on` and the `wp_NewServer*` theorems are Results theorems, so their own statements do gain the
  premise.
* **No `TopLevelRobustness.lean` or `TopLevelDefs.lean` changed** versus lean (`git diff --stat aef24f7ff9 HEAD`
  over all of them is empty).
* The `TopLevelRobustness` modules importing the changed modules (`etc/importers.py`) are these 6:

  | module | statement(s) |
  |---|---|
  | `etcd/all` | `etcd_restart_robust_single_process` |
  | `etcd/dist` | `etcd_robust`, `etcd_robust_nocrash` |
  | `etcd/dist/kvremote` | `etcd_kv_safe_nocrash` |
  | `etcd/dist/putget` | `putget_safe` |
  | `k8s/all` | `k8s_robust_single_process` |
  | `k8s/dist` | `k8s_robust_nocrash` |

  Each Spec file sets `attribute [local instance] etcdNetExts …`. `etcdNetExts := ⟨[idIssueExt, Fs.fsExt, Net.netExt,
  reflectExt, clockExt]⟩` with `etcdNetExts_hasReflect : HasExt reflectExt` (`Proof/…/lib/etcdstart/NetExts.lean:46`,
  `:119`; unchanged). The `etcd/all` and `k8s/all` docstrings still say `[idIssueExt, fsExt, netExt]`, which is stale
  text but the same definition. The full build passes, so every proof found the instance. `etcd_wal_safe` (WalTester)
  imports none of the changed modules.
* So no top-level statement gains a premise.

## 4. Gates

Command (log: `/shared/tmp/coord-03/cw-gates.log`):

```
cd /shared/etcd-grove-cw && TMPDIR=/shared/tmp PERENNIAL_DIR=/shared/perennial-8386854bd \
  LAKE_OPTS=--packages=/shared/tmp/manifest-8386.json LAKE_PACKAGES=/shared/tmp/manifest-8386.json \
  flock /shared/tmp/etcd-grove-full-build.lock systemd-run --scope -p MemoryMax=100G --quiet etc/gates.sh
```

* **A full build first?** No. `gates.sh` runs `lake build` itself (step 1, through `LAKE_PACKAGES`), with no flock or
  memory cap of its own, so wrap it as above. The worktree was already built: the build step took 20s
  (75039 jobs). Its tcb check needs the build to be current.
* **Is `--update` part of it?** No. It runs `tcb-report.py --check` and `--reuse --collection etc/tcb-collections/*.txt
  --check`, never `--update`.
* **Result: `gates: FAILED`** (checks after the build: 545s). Everything passed except:
  1. **tcb: FAILED.** I re-ran `etc/tcb-report.py --check --reuse` on the gates' tcb.json: the changed axioms are
     **exactly the 35** (`g-tcb.txt`). This is the approved move.
  2. **collections: 67 match, 15 differ.** The 15 are apply, cache-client, client, etcd-all-single-process, etcd-dist,
     grpc, k8s-all-single-process, k8s-dist, lease-served, mvccfull, putget-dist, server, slice, snapshot, v3rpc. Every
     failure line is a `CHANGED meaning` of one of the 35, with nothing else (`g-coll.txt`). This is the approved move.
     The earlier `fp-cw-collections.txt` showed only 12 collections, but the full run fails these 15.
  3. **axiom-tok: FAILED, 4 stale entry keys.** This one is **not a fingerprint and not covered by E's approval**:

     ```
     Entry keys that match no finding (the axiom or the walk changed; review the entry):
         bootstrap.wp_proofOne  3:Pre:produced2/consumed1
         bootstrap.wp_proofRestart  3:Pre:produced2/consumed1
         bootstrap.wp_proofUnserved  3:Pre:produced2/consumed1
         bootstrap.wp_proof_dist  3:Pre:produced2/consumed1
     ```

     The `Pre` finding (`apply.cPre`) was reached only through `clusterApplyRest`. `apply.cPre` is in the 4 axioms'
     "no longer reached" sets, so the finding disappeared with the weakening in 2. No new finding or rule-8 axiom
     appeared, and the `7:Tok:IPropGF` keys still match. The fix is to drop the key `3:Pre:produced2/consumed1` from the
     4 `entry` lines of `etc/axiom-tok-allow.txt` (lines 228 One, 239 _dist, 251 Restart, 259 Unserved), with a
     comment that the trusted rows went with `clusterApplyRest`. **I have not made this edit.** It needs whoever owns
     the gate config (or E) to OK it. The "TOKEN MINT CANDIDATES" lines (`goose_adequacy_start`,
     `grpc.Server.Serve.wp_proof`) are listed with their entries and are not failures.
* Everything else passed: links, gen-raft-tla, copy-part, errorf-wrap, goose (86), gen-init, models (model-param,
  heapfree, pbschema, …), issues, bounds 379/379, mode 210/210, ufwrite, api, import-all, tier, premisefix, k8s7e.
  The `merge-status: … left as a conflict` lines are the selftest's synthetic cases (`merge-status selftest: ok`).

### The `--update` commands (not run)

```
cd /shared/etcd-grove-cw
export TMPDIR=/shared/tmp PERENNIAL_DIR=/shared/perennial-8386854bd LAKE_OPTS=--packages=/shared/tmp/manifest-8386.json
etc/tcb-report.py --check --update
etc/tcb-report.py --reuse --check --update --collection etc/tcb-collections/{apply,cache-client,client,etcd-all-single-process,etcd-dist,grpc,k8s-all-single-process,k8s-dist,lease-served,mvccfull,putget-dist,server,slice,snapshot,v3rpc}.txt
```

The first command rewrites `etc/tcb-baseline.txt`, which needs the build to be current: it is. The second rewrites
the 15 collections' `axiom` lines from the same `.lake/tcb.json`. After these, and the axiom-tok edit above, the gates
should pass. Note: the gates run rewrote `.lake/tcb.json` and `.lake/tcb.prev.json` in the worktree. The prev file
with the baseline fingerprints is kept in `cw-land-checks-data/`.
