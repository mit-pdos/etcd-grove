**Request for a decision: one log line of etcd's feature gate, changed in our fork.** Not approved; nothing is committed to the fork.

## 1. The change
```diff
--- a/pkg/featuregate/feature_gate.go
+++ b/pkg/featuregate/feature_gate.go
@@ -243,7 +243,7 @@ func (f *featureGate) SetFromMap(m map[string]bool) error {
 	f.known.Store(known)
 	f.enabled.Store(enabled)
 
-	f.lg.Info(fmt.Sprintf("feature gates: %v", f.enabled))
+	f.lg.Info(fmt.Sprintf("feature gates: %s", f.String()))
 	return nil
 }
```
It is on the fork's pinned commit `886590a69970`. `f.String()` is etcd's own method: `key=value` of each feature set, sorted, joined by commas.

## 2. Why
- **The proof cannot get past this line.** `f.enabled` is an `atomic.Value`, a struct that holds a map. Perennial's model of `fmt` is stuck on it: first at `reflect.Value.Field`, then at `internal/fmtsort.Sort`. We know this from reading the model; it is not shown in Lean.
- **etcd's `main` always runs it** in our deployments, because the member's command line always has `--feature-gates`.
- So `featuregate.sprintfEnabled.law`, a field of `etcdmain.MainLaws`, is true of Go but false in the model. A theorem that takes it says nothing.
- The old line also copies an `atomic.Value` after a `Store`, which the documentation of `sync/atomic` forbids (`nonissues/etcd-featuregate-setfrommap-copies-atomic-value.md`). We found no wrong behaviour from it.

## 3. What changes when etcd runs
Only the text of this log line:

| Features set | Now | With the change |
|---|---|---|
| `A=true`, `B=false` | `feature gates: {map[A:true B:false]}` | `feature gates: A=true,B=false` |
| none | `feature gates: {map[]}` | `feature gates: ` |

- **Locks:** `SetFromMap` holds `f.lock` here. `String` does not take it; it only loads `f.enabled`. So there is no deadlock. Every other `Store` to a gate in use holds the lock, so `String` reads the map just stored.
- **Readers of the text:** no other file in the etcd repository contains `feature gates:`.
- **Tests:** etcd's tests of `pkg/featuregate` pass with the change, also with `-race`; so do those of `server/embed` and `server/etcdmain`. etcd's integration and e2e tests were not run.

## 4. What changes in the proofs
Branch `p2-su-gatelog/2026-12-25`, one local commit on `4f24219e816`. The translation is of a patched local copy; one expression of `SetFromMap` changes and no other generated file does.

- `SetFromMap` and `Set` are proved and linked with no hypothesis.
- `featuregate.sprintfEnabled.law` is deleted, with its file. `etcdmain.MainLaws` goes from nine fields to eight.
- **Two specs gain a premise.** `strings.Join`, which `String` calls, panics if the length overflows. So `SetFromMap.spec` takes
  ```lean
  featuregate.setOk K M →
    (go!",".intercalate (featuregate.gateLines (featuregate.setGates K E M))).length < 2 ^ 61
  ```
  and `Set.spec` takes the same for the map that its string spells. `2^61` is the bound that `String.spec` already had.
- **It goes no further up.** The proof of `config.parse` discharges it: the features set are among the server's 12, whose names have at most 100 bytes (`etcdmain.gatesKnown_fit`). `config.parse`'s spec is unchanged. The theorems above it change only by losing the law.
- `SetFromMap.specErr` and `Set.specErr`, the specs of the error case, are deleted: they are instances of the full specs, and only `Link.lean` named them.

**Axioms: none gained, none lost.** `#print axioms`-style lists before and after are identical for `Set`, `config.parse`, `startEtcdOrProxyV2`, `etcdmain.Main`, `Stage1.etcdMain_run`, `Stage1.etcdMain_linked`, `distMainBranch_of`, `etcd_safe_of` and `k8s_robust_of` (`axioms-base.log`, `axioms-new.log`).

**Build.** The full build fails in the same six modules as the base, and no others: `crash/m1/Results`, `kvremote/TopLevelRobustness`, `crash/skel/ThmAImageBootLinked`, `crash/robust/CompThmALinked`, `crash/robust/SlotRealize` and `k8s/dist/crash/Results`. `etc/gates.sh` was not run, because it needs a complete build.

**What this does not give.** `MainLaws` still cannot be proved as the tree is. Seven Go functions have no body in the model (`notes/real-startup-plan.md`, "The hypotheses left").

## 5. The alternative: teach Perennial to print it
Keep etcd's line and model the two missing functions. This changes trusted code in Perennial. The estimates are from `/shared/tmp/ps2/p2-su-perennial/reflect-gap.md`; nothing was tried.

| Piece | Kind |
|---|---|
| Struct fields in the reflection extension | trusted semantics |
| `reflect.Value.Field` | trusted Go model |
| Length and entries of a map in `reflectcore`; `Value.Len` of a map, `MapRange` | trusted stubs and Go model |
| `fmtsort.Sort` as Go's own text, in place of today's stub | proof; removes a trusted model |
| `printValue` of structs, interfaces and maps | proof |

In all about 270 trusted lines, 2,600 to 3,100 proved lines and 250 lines of Go tests, with a maintainer's review of the semantics. It would serve every `%v` of a struct or a map, so it is worth having for itself. etcd's start does not need to wait for it.

## 6. Recommendation and what approval would start
Take the one-line change. If it is approved:
1. commit it to the fork, on a new branch from `886590a69970`;
2. move the pin in `etc/goose.py` and the other places that name the revision (the examples' `go.mod` and `go.sum`, `etc/featuregate-allow.txt`). Until then `etc/goose.py --check` fails on the branch, because the pinned source still has the old line;
3. regenerate, and drop "proposal, not approved" from the notes.

The comment on `featureGate` in `examples/etcd/dist/server/server.go` mentions the old `%v` line. It was left alone, and would be updated then.
