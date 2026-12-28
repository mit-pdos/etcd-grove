# Audit fixes F3-F12 and B1: axioms with a missing premise

**This file has two parts.** "Outcome" says what became of each row, as of 2026-12-23. Everything from "The audit" on is the audit as it was
written before any fix, at lean `62b9d9ca9a9`: its "today", "current", "ready", "blocked", its diffs' `-` lines, its fingerprints and its
appendix describe that lean, not the present one. The findings F3 to F12 and B1 are those of [translated-bodies](../translated-bodies.md),
which holds the present state of every row.

## Outcome

Of the 25 axioms below, 4 became theorems, 17 took a premise or instances, and 4 are unchanged. The rulings are coordinator-E's, in #91.

| Landed | Merge on `lean` | Rows approved |
|---|---|---|
| Branch 1, `p2-axthm/2026-12-23` (`c32084eb3f9`) | `51f87c68255` | #91 8006103716 |
| Branch 2, `p2-axinst/2026-12-23` (`78f2c8622a0`) | `9754fb16b36` | #91 8006427516 |
| Branch 3, `p2-axgrpc/2026-12-23` (`ba7ae592bbf`), which contains branch 2 | `9754fb16b36` | #91 8006993819 |

The "Outcome" column of the table under "Reach" says it per axiom. In short:

- **Proved** (branch 1): `rand.Int63n`, `binary.WriteUint8`, `fmt.ErrorfStrs`, zerolog's `Event.Bool`.
- **Corrected** (branches 2 and 3): every axiom of group 2, by the premise or the instances proposed there.
- **Corrected in part**: `io.MultiReader` still allows a component that is a `*multiReader`; `http.ReadAll_ok` and `http.ReadAll_any_okP` still
  have no bound on the body's length. No caller has either fact.
- **Left as they were** (#91 8004250852): `http.URLStringAny_ok` and `http.ReadAll_resp_okP`, each with a caller that cannot supply the premise;
  `cache.wp_Errorf_setArgs` and `appslisters.wp_Errorf_labelArgs`, which wait for maps in Perennial's `fmt` model
  (`notes/perennial-changes.md`). No closed theorem rests on the last two.
- **The question about exported results** (the box in group 2) was answered in #91 8004250852: gaining an instance that every top-level theorem
  supplies needs no further sign-off. `Serve`'s new `isPkgInit grpc` also changes QuePaxa's results over the class `hyp.GrpcSpecs`, approved with
  the rows. No `TopLevelRobustness` statement changed.

**Still open, and not rows of this audit:**

- **`reflect.Zero` and `reflect.Value.Set`** need premises, and they and `reflect.New`, `MakeSlice`, `Append`, `Copy` do not name the reflection
  extension. The fix is written (`p2-reflfix-v2/2026-12-23`) and coordinator-E approved its six rows (#91 8005270462). It has not landed: it waits for
  Upamanyu's review.
- **`EtcdServer.monitorStorageVersion.implOk`** is false as stated (#91 7970390786). The fix (`p2-dgver/2026-12-22`) strengthens two startup
  hypotheses of `k8s_robust_single_process`, so it waits for Upamanyu's answer there (asked again in #91 8005000596).

## The audit, as written before the fixes

At lean `62b9d9ca9a9` (Perennial `bb63cbb4a`). Nothing in the tree was edited for it. Trials are beside this file (`T1Easy` to `T8Stuck.lean.txt`, kept
as text so that no build reads them); each compiled at that lean with no error. "std" = `propext`, `Classical.choice`, `Quot.sound` only.

**(Lean)** = checked by the kernel in a trial. **(read)** = from the source or a script over it. The exact current texts are in the appendix.

### Result

| Group | Axioms |
|---|---|
| **1. Becomes a theorem** (proved in a trial) | `rand.Int63n`, `binary.WriteUint8`, `fmt.ErrorfStrs`, `http.URLStringAny_ok`, `http.ReadAll_resp_okP`; also zerolog's `Event.Bool` |
| **2. Needs only a premise** | `Server.Serve`, `ClientConn.Invoke`, `NewStream`, Net's `http.Serve`, `ServeMux.ServeHTTP`, `ReadResponse`, `WithValue.wp_core`, `io.Pipe`, `CloseWithError`, `MultiReader`, `ReadAll_ok`, `ReadAll_any_okP`, `wp_WithTimeout_weak`, the four `bootstrap` |
| **3. Neither** | `wp_Errorf_setArgs`, `wp_Errorf_labelArgs` |

- **No closed theorem's text changes** under any row (read: TCB report at this lean).
- **Exported result texts that WOULD change: `Invoke` and `NewStream`.** See the box in group 2.
- **No axiom was found false for a program a closed theorem runs.** The two of group 3 claim a return where the model
  is stuck (partly Lean, partly read); no closed theorem rests on them.
- **Two proved rows are not ready to land**: `URLStringAny_ok` and `ReadAll_resp_okP` each have a caller that cannot supply the new premise.

Every proposal claims **less** than today, unless a row says otherwise.

### Decisions wanted then

1. Land `Int63n`, `WriteUint8`, `ErrorfStrs` as theorems? (Recommended: every caller has the premise, but for one spec of `apimodel`.)
2. `Invoke`, `NewStream`: accept clock instances in the client's exported results? (box below)
3. `URLStringAny_ok`: strengthen the axiom `reqURL_okP` so `checkPostResponse` can use it?
4. `ReadAll_resp_okP`: add a length bound to raft's protocol, or only add `isPkgInit io` and keep the axiom?
5. `setArgs`, `labelArgs`: keep until Perennial's `fmt` models maps, or drop with the k8s results on them?

## Group 1: becomes a theorem

### F10 `rand.Int63n.wp_proof`: ready, one spec to change
```diff
 abbrev rand.Int63n.spec : Prop :=
   ∀ n : w64,
-  {{ (⌜0 < sint.Z n⌝ : IProp GF) }}
+  {{ isPkgInit (PROP := IProp GF) pkg_id.math.rand ∗ ⌜0 < sint.Z n⌝ }}
```
- **Proof (Lean)**: `T1Easy`, `axprem.Int63n.wp_proof`, by Perennial's `wp_Int63n`. Axioms: std.
- **Callers**: `isPkgInit` of `v3rpc`, `k8s.authz` and `apimodel` each gives `math/rand`'s (Lean, `T5Callers`). `v3rpc.GetProgressReportInterval`
  and the `arb*` functions of authz have their package's in their precondition (read).
- **One lacks it**: `apimodel.Server.chance.spec` has only `isServer s γ cfg`. Add `isPkgInit apimodel` there. It travels one level: its callers
  (`watch`, `list`, `create`, `update`, `remove`, `get`) all have it in their specs (read).
- **Trust row**: gone.

### F6 `binary.WriteUint8.wp_proof`: ready
```diff
 abbrev binary.WriteUint8.spec : Prop :=
-  ∀ (t : go.GoType) [t ↓u go.uint8] (wi : GoInterfaceOk) (v : w8) (P : IProp GF)
+  ∀ (wi : GoInterfaceOk) (v : w8) (P : IProp GF)
 ...
-          (Val #(interface.mkOk t #v)))
+          (Val #(interface.mkOk go.uint8 #v)))
```
- `isPkgInit encoding.binary` is already in the precondition.
- **Proof (Lean)**: `T1Easy`, `axprem.WriteUint8.wp_proof`. Axioms: std. It does not need the axiom's `[math.Assumptions]`.
- **Caller**: only `rafthttp/msgAppV2Encoder__encode.lean:73`, at `go.uint8` (read); rafthttp's init gives `encoding/binary`'s (Lean).
- **Trust row**: gone.

### F9 `fmt.ErrorfStrs.wp_proof`: ready
```diff
-  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoInterface) (dq : DFrac),
-    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} args ∗
-        [∗list] a ∈ args, fmt.strArgOk a }}
+  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoInterface) (dq dqb : DFrac)
+    (B : GoInterface → Option Perennial.fmt.Lent) (ds : List Perennial.fmt.Directive),
+    Perennial.fmt.fmtDirectives format = some ds → strArgsAt B ds args →
+    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} args ∗ Perennial.fmt.bytesOwn dqb B args }}
 ...
-        ([∗list] a ∈ args, fmt.strArgOk a) ∗ errOk err ∗
+        Perennial.fmt.bytesOwn dqb B args ∗ errOk err ∗
```
- `strArgsAt` (in `T2ErrorfStrs`) admits, per directive: nil, an `ArgWf` value, a lent slice (one fraction for all), or an `fs.FileMode` under
  `%v %s %x %X %q` without `#`. Needs `[io.fs.Assumptions]`.
- **Less** (read, no `_less` theorem): fewer formats, `FileMode` under fewer verbs.
- **Proof (Lean)**: `axprem.ErrorfStrs.wp_proof`. Axioms: std.
- **Callers**: `fileutil`'s `CheckDirPermission`, `RemoveMatchFile`; etcdserver's `SnapDirRemoveMatch`, `bootstrapSnapDirClean`; the `WellFormed` of the etcd and
  k8s deployments. All use literal formats and own their slices (read). `fileutil`'s four formats parse, and each package's init gives `fmt`'s (Lean).
  The callers' proofs were not redone.
- **Trust row**: gone.

### F3 `http.URLStringAny_ok`: proved, NOT ready
```diff
 def URLStringAny_spec : Prop :=
   ∀ (p : Loc) (dq : DFrac) (u : _root_.Perennial.net.url.URL),
-    ⊢ {{ (p ↦{dq} u : IProp GF) }}
+    u.Scheme' ≠ [] → u.Opaque' = [] → u.User' = null → u.OmitHost' = false → u.Fragment' = [] →
+    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} u }}
```
- **Proof (Lean)**: `T4URL`, `axprem.URLStringAny.proof`; `URLStringAny_less`: today's text gives it. Axioms: std.
- The note's shorter fix (only `User' = null`) is **not proved**: `URL.String.spec` does not cover the opaque, empty-scheme, `OmitHost` and fragment branches.
- **Callers that have it** (read): `setPeerURLsHeader`, `StringSlice.wp_proofP`, `StringSlicePlain`, `URLsMap.String` (`urlRootPlain`, which implies all five);
  `CheckDuplicateURL.spec` takes any URL, but its caller `VerifyBootstrap` has `urlRootPlain`.
- **Travels one level** (read): `types.URLs.StringSlice.spec` takes any URL. `NewServer` can supply it (`etcdURLsFit`); `newMember.specOne` needs it too,
  and its caller `NewMemberOne` has `urlRootPlain`.
- **BLOCKED**: `rafthttp/checkPostResponse.lean` renders the URL that `http.reqURL_ok` returns, about which nothing is known. Either the axiom `reqURL_okP`
  says it is plain (**that axiom would then claim more**), or that one call keeps today's axiom.
- **Trust row**: gone only once that is settled; the first choice changes `reqURL_okP`'s row.
- **Settled (2026-12-28, `zp3-ax-url/2026-12-28`)**: `reqRest` states the request's URL (`urlRenders`), so `reqURL_okP` is a theorem and
  `checkPostResponse` has the premise; `URLStringAny_ok` is gone, its callers take `URL.String.spec`.

### F8 `http.ReadAll_resp_okP`: proved, NOT ready
```diff
   ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64),
-    ⊢ {{ respReaderP Q H rd R γk st [] }}
+    rd ≠ GoInterface.nil → (∀ w, (H.proto R.host).resp R γk st w ⊢ ⌜w.length < 2 ^ 60⌝) →
+    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ respReaderP Q H rd R γk st [] }}
```
- **Proof (Lean)**: `T1Easy`, `axprem.ReadAll_resp_ok`. Axioms: std and `http.respRead_implOk`, already a trust row. The trial states it at `httpPredsLit`, not at every `Q`.
- **Callers**: `getClusterFromRemotePeers`, `pipeline.post`, `streamReader.dial`, `bootstrap.peerGetQ`. `isPkgInit io` available (Lean); `rd ≠ nil` from `respAt` (read).
- **BLOCKED on the length** (read): raft's protocol (`raftRespOk`, `rafthttp/Stream.lean:633`) bounds answers only at `/members/hashkv`. The callers use
  `/raft`, the stream paths and `/members`. A clause for those must also be met by the handlers.
- **It also touches `bootstrap`**: `bootstrap.wp_proof_dist` and `wp_proofUnserved` take this statement, for every network, as a hypothesis (`peerGetQ`). A weaker
  hypothesis makes **those two axioms claim more**, and changes their rows.
- **Cheaper choice**: add only `isPkgInit io` and `rd ≠ nil`, keep the axiom (group 2). `peerGetQ` still has to follow.

### Looks provable
- **zerolog `Event.Bool`: yes, proved (Lean)**: `T6Zerolog`, the same triple with `[strconv.Assumptions]` and the `DecodeRuneInString` spec as a hypothesis,
  as `Event.Str` already takes it. Axioms: std. Trust row gone. Closed: `rabia_robust`, text unchanged.
- **zerolog `Int`, `Uint32`** (read): same shape; Perennial has no `strconv.AppendInt`/`AppendUint` spec. **`Float64`**: needs `AppendFloat`. **`Msg`**: longer
  (the pool, the writer, the error path). None tried.
- **`grpc.WithKeepaliveParams`: not from `isPkgInit grpc` as it stands** (read). The body loads `internal.KeepaliveMinPingTime`, a fact grpc's initializer
  proof drops, and under 10 s calls `logger.Warningf`, which has no spec.
  (2026-12-28: proved. `internalInit` keeps the fact, and `Warningf` is a no-op in grpc's translated model.)

## Group 2: needs only a premise

Each trial statement compiles. "less" = a theorem that today's text gives the new one, axioms std.

> **Exported texts that would change: `Invoke` and `NewStream`.** With the instances on the axiom, the specs stay as they are, but every
> linked theorem over them must bind the instances until one already does. By a script over the sources (read), of the theorems resting on `Invoke` 130 lack
> some of them, and on `NewStream` 20. Among them, exported results of `client/v3/Results.lean`, which now bind only `HasExt reflectExt` and would gain the
> three clock instances:
> - `client_get_end_to_end`, `client_put_end_to_end`, `client_delete_end_to_end`, `client_range_end_to_end`, `client_txn_end_to_end`
> - `client_get_after_put`, `client_put_any`, `client_delete_any`, `client_range_any`, `client_txn_any`, `client_txn_anyW`
> - `watchClient_Watch` (`NewStream`; it binds none today)
>
> and `recipes_kv_of_km`, `recipes_client_of_km`, and the `Downgrade`, `MoveLeader`, `Status` client results. This **weakens** them formally. Closed theorems fix the
> extensions, so theirs do not change. By the no-weakening rule, whether these count as top-level is for Upamanyu.

### F4 grpc: `Server.Serve`, `ClientConn.Invoke`, `ClientConn.NewStream`
```diff
-axiom grpc.ClientConn.Invoke.wp_proof [errors.Assumptions] [grpc.Assumptions] : grpc.ClientConn.Invoke.spec
+axiom grpc.ClientConn.Invoke.wp_proof [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
+    [errors.Assumptions] [grpc.Assumptions] : grpc.ClientConn.Invoke.spec
```
The same four binders on `NewStream.wp_proof` and `Server.Serve.wp_proof`; and for `Serve`, in its spec:
```diff
-  {{ grpcServeTok (GF := GF) gs lis a Svc }}
+  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcServeTok (GF := GF) gs lis a Svc }}
```
- **less (Lean)**: `T3Premise`, `Serve_less`, `Invoke_less`, `NewStream_less`.
- **`Serve`'s callers**: `etcdstart`'s `Serve`/`ServeAt` (its init gives grpc's: Lean); `cluster3.StartMember`, `grpcdriver.Server`, QuePaxa's `ServeGrpc` derive grpc's init
  (read). Instances missing on four linked theorems: `etcdstart` and `cluster3` `grpc.Server.wp_Serve`, `grpcdriver.wp_Server` (clock), QuePaxa's `grpcSpecs_linked` (reflect);
  each one's users have them (read).
- **`Invoke`/`NewStream`**: the first caller with all four is several levels up (the box). A cheaper order: bind them on the client's `Link` section once.
- **Text**: `Serve`'s spec is a field of QuePaxa's class `hyp.GrpcSpecs`, so results taking the class read differently, one of them the exported `Server.Run`.

### F4 Net: `http.Serve`, `ServeMux.ServeHTTP`, `ReadResponse.wp_proof_resp`
The same four binders on each axiom; specs unchanged.
- **less (Lean)**: `T7Net`. `Serve` and `ServeHTTP` already have `isPkgInit net.http`; `ReadResponse` has `httpEnv`.
- **Callers** (read): `httpdriver`'s Link: `wp_Server` has only reflect, `wp_Client` and `wp_session` none. One level: `CmdBootLinked` and `BootLinked` bind all four.

### F5 `context.WithValue.wp_core`
```diff
-axiom context.WithValue.wp_core [context.Assumptions] :
+axiom context.WithValue.wp_core [HasExt reflectExt] [context.Assumptions] :
```
- Compiles under the instance (Lean, `T3Premise`). Not provable from Perennial's `wp_WithValue`: the transfers of `ctxTraceIs` and of the parent's `Value` do not follow (read).
- **Callers** (read): nine linked theorems lack it: `context.wp_WithValue` in five Links (server, read, apply, txn, client) and `traceutil.wp_EnsureTrace` in four. All others
  resting on it have it. `WithValue.wp_proof` binds it too.

### F7 `io.Pipe`, `PipeWriter.CloseWithError`, `MultiReader`
```diff
+  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ ...today's precondition... }}
```
and for `MultiReader`, before the triple:
```diff
+  (∀ ri : GoInterfaceOk, rc = GoInterface.ok ri → ri.ty ≠ go.GoType.PointerType Perennial.io.multiReader.ty) →
```
- **less (Lean)**: `Pipe_less`, `CloseWithError_less`, `MultiReader_less`. Not provable: `io.pipeW` and `backend.readerStreams` are opaque (read).
- **Callers**: `newSnapshotReaderCloser` (Pipe, CloseWithError), `createSnapBody` (MultiReader); their packages' init gives `io`'s (Lean).
- **`MultiReader`'s type premise is NOT in scope** (read): `createSnapBody` gets the reader from `snap.Message.fields.spec`, which does not give its type. That
  type would go into `snap.msgRO`, `Message.fields.spec` and the post of the axiom `snap.NewMessage.implOk` (**which would claim more**). I recommend adding only `isPkgInit io` now.

### F8 `http.ReadAll_ok`, `http.ReadAll_any_okP`
```diff
+  isPkgInit (PROP := IProp GF) pkg_id.io ∗ ...today's precondition...
```
- **less (Lean)**: `ReadAll_less` (which also has `B.length < 2 ^ 60`), `ReadAll_any_less`.
- **Callers**: `pipelineHandler.ServeHTTP`, `hashKVHandler.ServeHTTP` and `snapshotSender.post` have `io`'s init (Lean through their packages).
- **The length for `ReadAll_ok` is not in scope** (read): nothing bounds a request's body `R.body`. So take `isPkgInit io` alone; what the model does on a body of `2 ^ 60` bytes or more stays unanswered.
- Not provable (read): `prefixReaderOk` gives up its state after an error, and `respReadAny` is opaque.

### F11 `v3rpc.wp_WithTimeout_weak`
```diff
-axiom v3rpc.wp_WithTimeout_weak [context.Assumptions] (parent : GoInterfaceOk) ...
+axiom v3rpc.wp_WithTimeout_weak [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [context.Assumptions] (parent : GoInterfaceOk) ...
```
- Compiles under the instances (Lean). **Callers** (read): `EtcdServer.getPeerHashKVs`, `LeaseRenew` and `wp_WithTimeout_parent` must bind them in their proofs; both
  linked theorems already do, as does every other linked theorem resting on it.

### B1 the four `bootstrap` axioms
```diff
+    [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
```
on `wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`; the three clock ones on `wp_proof_dist` (its section has reflect).
- All four texts compile; less for `wp_proofOne` (Lean); the others are the same step (read).
- **Callers** (read): the `*Lit` theorems of `BootstrapLitLinked.lean` bind them; above, `etcdstart/BootOneLinked`'s
  `premises_holds` binds none and must too; then the `Adequacy` files, which fix the extensions.
- This names the extensions only. 27 functions `bootstrap` reaches are opaque, so nothing here makes it provable.

## Group 3: neither

### F12 `cache.wp_Errorf_setArgs`, `appslisters.wp_Errorf_labelArgs`
**The audit's "stuck" verdict still holds at this pin.** `Errorf` runs the model printer (`printmodel.go`), not the newly translated `printValue`.
- **(Lean, `T8Stuck`)** `visitKind` of an argument whose kind is neither string nor integer reaches `notModelled()`; that reaches `Panic "not modelled"`; and `map[string]string` is such a kind. Axioms: std.
- **(read)** `Errorf` under `%v`, the callers' verb, takes a map without formatting methods to `visitKind`; no rule steps that `Panic`. `printValue` on a map is stuck too, through
  `internal/fmtsort.Sort`. Only `%T` and `%p` run. I did not prove the whole `Errorf` call stuck.
- **Why no premise helps**: the callers pass maps under `%v` (`storeIndex.addIndexers`, `GetPodDaemonSets`, `GetHistoryDaemonSets`), so restricting to `%T`/`%p` leaves them without a spec.
- **What would fix it**: maps in Perennial's `fmt` model, its own change. No diff proposed.

## Reach

Read off the TCB report and its JSON at this lean. "Rests" counts linked theorems; "R/L" of them in `Results`, `*Linked`, `Adequacy*` or `TopLevelRobustness` files.
"Row" = line and fingerprint in `etc/tcb-baseline.txt` today. New fingerprints were not computed.

The **eight** = `etcd_safe`, `etcd_safe_nocrash`, `etcd_kv_safe_nocrash`, `etcd_restart_robust_single_process`, `k8s_robust`, `k8s_safe_nocrash`, `k8s_robust_single_process`, `putget_safe`.
(`etcd_safe` and `k8s_robust` are in `Results.lean` files.)

| Axiom | Rests | R/L | Closed theorems resting on it | Row today | Row after | Outcome |
|---|---|---|---|---|---|---|
| `rand.Int63n` | 133 | 71 | the eight less `etcd_restart_robust_single_process`; `k8s_authz_robust` | 286, 553358378012113509 | gone | **proved**, branch 1 |
| `binary.WriteUint8` | 140 | 99 | the eight | 96, 11372365715591859142 | gone | **proved**, branch 1, at `go.uint8` |
| `fmt.ErrorfStrs` | 42 | 23 | the eight less the two single-process and `putget_safe`; `etcd_wal_safe` | 130, 6407367232287488403 | gone | **proved**, branch 1 |
| `URLStringAny_ok` | 185 | 103 | the eight | 161, 9011380388339361788 | gone if unblocked | **left**: `checkPostResponse` cannot supply the premise |
| `ReadAll_resp_okP` | 157 | 99 | the eight | 154, 12122850642384671945 | gone if unblocked, else changed | **left**: no bound on the answer's length at the callers |
| `ReadAll_ok` | 76 | 65 | the eight less `putget_safe` | 153, 18092042108982818835 | changed | **corrected**, branch 2: `isPkgInit io`; length open |
| `ReadAll_any_okP` | 121 | 89 | the eight | 152, 16867656804290867841 | changed | **corrected**, branch 2: `isPkgInit io`; length open |
| `Server.Serve` | 88 | 73 | the eight less `etcd_restart_robust_single_process`; `grpcdriver_robust`, `quepaxa_robust` | 137, 5797216949804366771 | changed | **corrected**, branch 3: instances, `isPkgInit grpc` |
| `ClientConn.Invoke` | 289 | 128 | as `Serve` | 135, 5223664327862034717 | changed | **corrected**, branch 3: instances |
| `ClientConn.NewStream` | 84 | 52 | the eight less `etcd_kv_safe_nocrash`, `etcd_restart_robust_single_process`, `putget_safe`; `grpcdriver_robust` | 136, 13808651386002871754 | changed | **corrected**, branch 3: instances |
| Net `http.Serve` | 2 | 1 | `httpdriver_robust` | 57, 15311149778450527654 | changed | **corrected**, branch 2: instances |
| Net `ServeMux.ServeHTTP` | 2 | 1 | `httpdriver_robust` | 58, 16359413533955108135 | changed | **corrected**, branch 2: instances |
| Net `ReadResponse` | 3 | 1 | `httpdriver_robust` | 56, 2581745441826472920 | changed | **corrected**, branch 2: instances |
| `WithValue.wp_core` | 218 | 144 | the eight | 109, 8582682164233571869 | changed | **corrected**, branch 2: instances |
| `io.Pipe` | 113 | 91 | the eight | 175, 8757192280989588453 | changed | **corrected**, branch 2: `isPkgInit io` |
| `CloseWithError` | 113 | 91 | the eight | 176, 14349094412867941202 | changed | **corrected**, branch 2: `isPkgInit io` |
| `MultiReader` | 122 | 89 | the eight | 174, 2059285610789810168 | changed | **corrected**, branch 2: `isPkgInit io`; component's type open |
| `wp_WithTimeout_weak` | 24 | 21 | the eight less the two single-process | 324, 17067667311133941895 | changed | **corrected**, branch 2: instances |
| `bootstrap` dist | 10 | all | `etcd_kv_safe_nocrash`, `k8s_safe_nocrash` | 100, 5466745586799676228 | changed | **corrected**, branch 2: instances |
| `bootstrap` One | 3 | all | `etcd_restart_robust_single_process`, `putget_safe` | 97, 16789763666109578491 | changed | **corrected**, branch 2: instances |
| `bootstrap` Restart | 2 | all | `etcd_restart_robust_single_process` | 98, 15231739508326089483 | changed | **corrected**, branch 2: instances |
| `bootstrap` Unserved | 2 | all | `etcd_restart_robust_single_process` | 99, 5453849980329277521 | changed | **corrected**, branch 2: instances |
| `wp_Errorf_setArgs` | 3 | 0 | none | 106, 1289193606912384819 | same | **left**: needs maps in Perennial's `fmt` |
| `wp_Errorf_labelArgs` | 2 | 0 | none | 85, 17547201888613142947 | same | **left**: the same |
| zerolog `Event.Bool` | - | - | `rabia_robust` | 13008120385960747153 at `d02ec01eb7a` | gone | **proved**, branch 1, statement unchanged |

**Text would change, beside the box above** (all in Link files unless said):
- where a spec itself is edited, the linked theorem of that spec: `rand.wp_Int63n` (authz, v3rpc, apimodel), `binary.wp_WriteUint8`, `fmt.wp_ErrorfStrs`, `io.wp_Pipe`,
  `io.PipeWriter.wp_CloseWithError`, `io.wp_MultiReader`, `grpc.Server.wp_Serve` (etcdstart, cluster3), and `apimodel.Server.wp_chance`;
- where instances are added, the linked theorems named under each row;
- in QuePaxa, exported: `grpcSpecs_linked` and the results taking `hyp.GrpcSpecs` (`Replica/Results`, `Proposer/Results`), through `Serve`'s spec.

## Appendix: exact current texts

Copied by script from the tree at `62b9d9ca9a9`, unedited.

### F10 Int63n

`Proof/math/rand/Int63n.lean:23`
```lean
axiom rand.Int63n.wp_proof [_root_.Perennial.math.rand.Assumptions] : rand.Int63n.spec (GF := GF) (hG := hG)
```

`Spec/math/rand/Int63n.lean:25`
```lean
abbrev rand.Int63n.spec : Prop :=
  ∀ n : w64,
  {{ (⌜0 < sint.Z n⌝ : IProp GF) }}
    (App (Val (@! _root_.Perennial.math.rand.Int63n)) (Val #n))
  {{ (x : w64), RET #x; ⌜0 ≤ sint.Z x ∧ sint.Z x < sint.Z n⌝ }}
```

### F6 WriteUint8

`Proof/encoding/binary/WriteUint8.lean:26`
```lean
axiom binary.WriteUint8.wp_proof [_root_.Perennial.encoding.binary.Assumptions]
    [_root_.Perennial.math.Assumptions] : binary.WriteUint8.spec (GF := GF) (hG := hG)
```

`Spec/encoding/binary/WriteUint8.lean:31`
```lean
abbrev binary.WriteUint8.spec : Prop :=
  ∀ (t : go.GoType) [t ↓u go.uint8] (wi : GoInterfaceOk) (v : w8) (P : IProp GF)
    (Q : w64 → GoInterface → IProp GF),
    ⊢ (□ ∀ sl : GoSlice, {{ sl ↦* [v] ∗ P }}
        (App (Val #(methods wi.ty go!"Write" wi.v)) (Val #sl))
        {{ (n : w64) (err : GoInterface), RET (PairV #n #err); Q n err }}) -∗
      {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ P }}
        (App (App (App (Val (@! _root_.Perennial.encoding.binary.Write))
          (Val #(GoInterface.ok wi))) (Val #bigEndianOrder))
          (Val #(interface.mkOk t #v)))
      {{ (err : GoInterface), RET #err; ∃ n, Q n err }}
```

### F9 ErrorfStrs

`Proof/fmt/ErrorfStrs.lean:39`
```lean
axiom fmt.ErrorfStrs.wp_proof [_root_.Perennial.fmt.Assumptions] :
    fmt.ErrorfStrs.spec (GF := GF) (hG := hG)
```

`Spec/fmt/ErrorfStrs.lean:44`
```lean
def fmt.strArgOk : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => iprop(⌜fmt.ArgWf ii ∨ (ii.ty = _root_.Perennial.io.fs.FileMode.ty ∧ ∃ m : w32, ii.v = #m)⌝ ∨
      ∃ (sl : GoSlice) (q : DFrac) (vs : List GoString),
        ⌜ii.ty = go.GoType.SliceType go.string ∧ ii.v = #sl⌝ ∗ sl ↦*{q} vs)
```

`Spec/fmt/ErrorfStrs.lean:59`
```lean
abbrev fmt.ErrorfStrs.spec : Prop :=
  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoInterface) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} args ∗
        [∗list] a ∈ args, fmt.strArgOk a }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); args_sl ↦*{dq} args ∗
        ([∗list] a ∈ args, fmt.strArgOk a) ∗ errOk err ∗
        ⌜err.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty ∨
          err.ty = go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty ∨
          err.ty = go.GoType.PointerType _root_.Perennial.fmt.wrapErrors.ty⌝ }}
```

### F3 URLStringAny

`Proof/net/http/AxiomsCore.lean:817`
```lean
axiom URLStringAny_ok [_root_.Perennial.net.url.Assumptions] : URLStringAny_spec (GF := GF)
```

`Proof/net/http/Boundary.lean:2223`
```lean
def URLStringAny_spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (u : _root_.Perennial.net.url.URL),
    ⊢ {{ (p ↦{dq} u : IProp GF) }}
        (App (Val (p @!! go.GoType.PointerType _root_.Perennial.net.url.URL.ty @!! go!"String"))
          (Val #()))
      {{ (s : GoString), RET #s; p ↦{dq} u ∗ ⌜urlRootPlain u → s = go!"http://" ++ u.Host'⌝ }}
```

### F8 ReadAll (three)

`Proof/net/http/AxiomsCore.lean:717`
```lean
axiom ReadAll_resp_okP [_root_.Perennial.io.Assumptions] (H : HttpNet GF) :
    ReadAll_resp_specP (httpPredsLit : HttpPreds GF) H
```

`Proof/net/http/AxiomsCore.lean:490`
```lean
def ReadAll_resp_specP (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64),
    ⊢ {{ respReaderP Q H rd R γk st [] }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ respReaderP Q H rd R γk st bs ∗ errStrOk err ∗
            □ ∃ w, ⌜bs <+: w⌝ ∗ (H.proto R.host).resp R γk st w }}
```

`Proof/net/http/AxiomsCore.lean:688`
```lean
axiom ReadAll_ok [_root_.Perennial.io.Assumptions] : ReadAll_spec (GF := GF)
```

`Proof/net/http/Boundary.lean:1810`
```lean
def ReadAll_spec : Prop :=
  ∀ (rd : GoInterface) (Src Fail : List w8 → IProp GF) (B : List w8) (e : GoInterface),
    ⊢ {{ prefixReaderOk rd Src Fail B e ∗ Src [] ∗ ioEOF e }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          (⌜err ≠ GoInterface.nil⌝ ∗ ∃ ys, Fail ys) ∨ (⌜err = GoInterface.nil⌝ ∗ sl ↦* B ∗ Src B) }}
```

`Proof/net/http/AxiomsCore.lean:751`
```lean
axiom ReadAll_any_okP [_root_.Perennial.io.Assumptions] : ReadAll_any_specP (httpPredsLit : HttpPreds GF)
```

`Proof/net/http/AxiomsCore.lean:483`
```lean
def ReadAll_any_specP (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface),
    ⊢ {{ respReadAnyP Q rd }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ errStrOk err ∗ netErrP Q err }}
```

### F7 io

`Proof/io/Pipe.lean:51`
```lean
axiom io.Pipe.wp_proof [_root_.Perennial.io.Assumptions] : io.Pipe.spec (GF := GF) (hG := hG)
```

`Spec/io/Pipe.lean:54`
```lean
abbrev io.Pipe.spec : Prop :=
  ∀ (Φ : List w8 → Prop) (T : IProp GF) (R : GoInterface → Prop) (E : GoInterface → IProp GF),
  {{ □ (∀ e, globalAddr _root_.Perennial.io.EOF ↦□ e -∗ E e) ∗
      □ (∀ e, globalAddr _root_.Perennial.io.ErrClosedPipe ↦□ e -∗ E e) }}
    (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
  {{ (pr pw : Loc), RET (PairV #pr #pw);
      io.writerOkErr ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩
        (io.pipeW pw Φ E T) (io.pipeWriteErr R) ∗
      io.pipeW pw Φ E T false [] ∗
      (T -∗ backend.readerStreams
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) Φ E ∗
        io.rcCloseOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) ∗
        io.rcCloseWithErrOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) R) }}
```

`Proof/io/PipeWriter__CloseWithError.lean:35`
```lean
axiom io.PipeWriter.CloseWithError.wp_proof [_root_.Perennial.io.Assumptions] :
  io.PipeWriter.CloseWithError.spec (GF := GF) (hG := hG)
```

`Spec/io/PipeWriter__CloseWithError.lean:36`
```lean
abbrev io.PipeWriter.CloseWithError.spec : Prop :=
  ∀ (pw : Loc) (Φ : List w8 → Prop) (E : GoInterface → IProp GF) (T : IProp GF) (c : Bool)
    (bs : List w8) (err : GoInterface),
  {{ io.pipeW (GF := GF) pw Φ E T c bs ∗ ⌜err = GoInterface.nil → Φ bs⌝ ∗
      (⌜err = GoInterface.nil⌝ ∨ □ E err) }}
    (App (Val (pw @!! go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty @!!
      go!"CloseWithError")) (Val #err))
  {{ RET #GoInterface.nil; if c then T else True }}
```

`Proof/io/MultiReader.lean:24`
```lean
axiom io.MultiReader.wp_proof [_root_.Perennial.io.Assumptions] : io.MultiReader.spec (GF := GF) (hG := hG)
```

`Spec/io/MultiReader.lean:50`
```lean
abbrev io.MultiReader.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (b : Loc) (pre : List w8) (rc : GoInterface)
    (Φ : List w8 → Prop) (E : GoInterface → IProp GF),
  {{ sl ↦*{dq} [interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #b, rc] ∗
      bufferM.ownBuffer (GF := GF) b pre ∗ backend.readerStreams rc Φ E }}
    (App (Val (@! _root_.Perennial.io.MultiReader)) (Val #sl))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.multiReader.ty) #l);
      http.streamReads (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.multiReader.ty) #l)
        (fun x => x <+: pre ∨ pre <+: x) (fun x => ∃ t, x = pre ++ t ∧ Φ t) E }}
```

### F4 grpc

`Proof/google_golang_org/grpc/Server__Serve.lean:65`
```lean
axiom grpc.Server.Serve.wp_proof [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.Server.Serve.spec (GF := GF) (hG := hG)
```

`Spec/google_golang_org/grpc/Server__Serve.lean:43`
```lean
abbrev grpc.Server.Serve.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF),
  {{ grpcServeTok (GF := GF) gs lis a Svc }}
    (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis))
  {{ (err : GoInterface), RET #err; True }}
```

`Proof/google_golang_org/grpc/ClientConn__Invoke.lean:44`
```lean
axiom grpc.ClientConn.Invoke.wp_proof [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)
```

`Spec/google_golang_org/grpc/ClientConn__Invoke.lean:45`
```lean
abbrev grpc.ClientConn.Invoke.spec : Prop :=
  ∀ (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
    (Ok : IProp GF → Prop) (ctx : GoInterface) (method : GoString) (req reply : GoInterface)
    (opts : GoSlice) (vs : List GoInterface) (R : IProp GF) (Ψ : val → IProp GF),
  isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcConn conn addrs ics dopts Ok ∗
      opts ↦*□ vs ∗ ⌜Ok R⌝ ∗ R ∗
      (∀ (inv : GoFunc) (opts' : GoSlice), grpcInvokerOk conn addrs Ok inv -∗
        opts' ↦*□ (dopts ++ vs) -∗ chainWP R conn ics inv #ctx #method #req #reply #opts' Ψ) ⊢
    WP (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #ctx)) (Val #method)) (Val #req)) (Val #reply)) (Val #opts)) {{ v, R ∗ Ψ v }}
```

`Proof/google_golang_org/grpc/ClientConn__NewStream.lean:40`
```lean
axiom grpc.ClientConn.NewStream.wp_proof [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG)
```

`Spec/google_golang_org/grpc/ClientConn__NewStream.lean:56`
```lean
abbrev grpc.ClientConn.NewStream.spec : Prop :=
  ∀ (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (Ok : IProp GF → Prop)
    (d : GrpcConnOpts) (ctx : GoInterface) (desc : Loc) (method : GoString) (opts : GoSlice)
    (Ψ : val → IProp GF),
  isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcConn conn addrs ics [] Ok ∗
      grpcConnOpts conn d ∗
      (∀ str : GoFunc, grpcStreamerOk streamCallOptsOk conn addrs Ok str -∗
        match d.streamIc with
        | none => WP (streamerCall str #ctx #desc #conn #method #opts) {{ Ψ }}
        | some si => WP (streamIcCall si #ctx #desc #conn #method str #opts) {{ Ψ }}) ⊢
    WP (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"NewStream"))
      (Val #ctx)) (Val #desc)) (Val #method)) (Val #opts)) {{ Ψ }}
```

### F4 Net's three

`Net/Proof/net/http/Serve.lean:77`
```lean
axiom Serve.wp_proof [_root_.Perennial.net.http.Assumptions] [hπ : HttpProtoGS] : Serve.spec (GF := GF) (hG := hG)
```

`Net/Spec/net/http/Serve.lean:73`
```lean
abbrev Serve.spec : Prop :=
  ∀ (P : HProto GF) (la : GoString) (lis h : GoInterface) (l : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ httpSrvEnv (GF := GF) ∗
      protoLis (Gg := hG.goose_globalGS) la P ∗ handlerOk h P go!"/" ∗
      net.isListener (GF := GF) lis l ∗ netLisOn (extLocalGS netExt (L := hG.goose_localGS)) l la ∗
      lisInv (Gg := hG.goose_globalGS) (extLocalGS netExt (L := hG.goose_localGS)) l la }}
    (App (App (Val (@! net.http.Serve)) (Val #lis)) (Val #h))
  {{ (err : GoInterface), RET #err; True }}
```

`Net/Proof/net/http/ServeMux__ServeHTTP.lean:30`
```lean
axiom ServeMux.ServeHTTP.wp_proof [_root_.Perennial.net.http.Assumptions] : ServeMux.ServeHTTP.spec (GF := GF) (hG := hG)
```

`Net/Spec/net/http/ServeMux__ServeHTTP.lean:41`
```lean
abbrev ServeMux.ServeHTTP.spec : Prop :=
  ∀ (m : Loc) (L : List (GoString × GoInterface)) (P : HProto GF) (pfx : GoString)
    (w : GoInterface) (r : Loc) (R : HReq) (τ : GName) (rd : GoInterface)
    (I : RespSt → IProp GF) (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF),
    (∀ ph ∈ L, litPattern ph.1 ∧ pathClean ph.1) → muxNoRoute P L → (∀ x, S x ⊢ iprop(⌜x.length < 2 ^ 60⌝)) →
  iprop(⌜threadBound GF ≤ 2 ^ 30⌝ ∗ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗
      globalAddr net.http.use121 ↦□ false ∗
      muxAt (GF := GF) (hG := hG) m (L.map Prod.fst) ∗
      ([∗list] ph ∈ L, muxRoute (GF := GF) (hG := hG) m ph.1 ph.2 ∗ handlerOk ph.2 P ph.1) ∗
      servePre P pfx w r R τ rd I S E) ⊢
    WP (App (App (Val #(methods (go.GoType.PointerType net.http.ServeMux.ty) go!"ServeHTTP" #m))
      (Val #w)) (Val #r)) {{ v, serveDone P R τ I S v }}
```

`Net/Proof/net/http/ReadResponse.lean:539`
```lean
axiom ReadResponse.wp_proof_resp [_root_.Perennial.errors.Assumptions] [_root_.Perennial.net.http.Assumptions] : ReadResponse.spec_resp (GF := GF) (hG := hG)
```

`Net/Spec/net/http/ReadResponse.lean:84`
```lean
abbrev ReadResponse.spec_resp : Prop :=
  ∀ (b : Loc) (ri : GoInterfaceOk) (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (D : List w8) (Q : Resp → IProp GF) (eof : GoInterface),
  {{ httpEnv ∗ globalAddr io.EOF ↦□ eof ∗ EtcdGrove.io.readerStreamNE ri S E ∗
      EtcdGrove.bufio.ownReader b ri S E D ∗
      (□ ∀ r, S r -∗ ⌜r.length + 2 ^ 12 < 2 ^ 62⌝) ∗
      (□ ∀ r, S r -∗ ⌜r <+: D⌝ ∨ ∃ ρ : Resp, ⌜respOk ρ ∧
          (r <+: D ++ respWire ρ ∨ (ρ.close = false ∧ D ++ respWire ρ <+: r))⌝ ∗ □ Q ρ) ∗
      (□ ∀ (r r' : List w8) (err : GoInterface), E r err -∗ S r' -∗ ⌜r <+: r' → r' = r⌝) }}
    (App (App (Val (@! net.http.ReadResponse)) (Val #b)) (Val #(null : Loc)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜err ≠ interface.nil⌝ ∗ ∃ D', EtcdGrove.bufio.ownReader b ri S E D') ∨
      (⌜err = interface.nil⌝ ∗ ∃ (rv : net.http.Response) (st : w64) (reason : List w8)
          (hc : List HdrLine) (cl : Bool) (hm : Loc) (bi : GoInterfaceOk)
          (SB : List w8 → IProp GF) (EB : List w8 → GoInterface → IProp GF),
        resp ↦ rv ∗ ⌜rv.StatusCode' = st ∧ rv.Header' = hm ∧ rv.Body' = interface.ok bi ∧
          (bi.ty = go.GoType.PointerType net.http.body.ty ∨ bi.ty = net.http.noBody.ty)⌝ ∗
        hdrOwn hm (dropConn hc) ∗ io.readerOk bi (fun _ _ => True) SB EB ∗ SB [] ∗
        ⌜∀ x, SB x ⊢ iprop(⌜x.length < 2 ^ 60⌝)⌝ ∗
        (□ ∀ (x : List w8) (e : GoInterface), EB x e -∗ ⌜e = eof⌝ -∗
          ∃ ρ : Resp, ⌜ρ.st = st ∧ ρ.reason = reason ∧ ρ.hc = hc ∧ ρ.close = cl ∧
            (if cl then x <+: ρ.body else x = ρ.body)⌝ ∗ □ Q ρ) ∗
        (∀ (x : List w8) (e : GoInterface), SB x -∗ □ EB x e -∗ ⌜e = eof⌝ -∗
          EtcdGrove.bufio.ownReader b ri S E (D ++ respHeadWire st reason hc ++ x))) }}
```

### F5 WithValue

`Proof/context/WithValue.lean:34`
```lean
axiom context.WithValue.wp_core [_root_.Perennial.context.Assumptions] :
  ∀ (parent key : GoInterfaceOk) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      ⌜key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty ∨
        key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty ∨
        key.ty = go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ∨
        key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
          #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
        key.ty = go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty⌝ }}
    (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
      (Val #(GoInterface.ok key))) (Val #v))
  {{ (c : GoInterface), RET #c; ⌜c ≠ GoInterface.nil⌝ ∗
      □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
        ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
          ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
          mvcc.txnCtx c' { cd with Values := vs }) ∗
      □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
        ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
          ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
          context.isContext c' { cd with Values := vs }) ∗
      ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
        ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
        (∃ q : Loc, ⌜c' = interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q⌝ ∗
          _root_.Perennial.context.vctxField q ↦□ (interface.ok parent : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (interface.ok key : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
          mvcc.txnCtx c' { cd with Values := vs }) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
          context.isContext c' { cd with Values := vs }) ∗
        □ (∀ t : Loc, ⌜key.ty = go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty ∧ t ≠ null ∧
            v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.traceutil.Trace.ty) #t⌝ -∗
          traceutil.ctxTraceIs c' (some t)) ∗
        □ (∀ o : Option Loc, ⌜key.ty ≠ go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty⌝ -∗
          traceutil.ctxTraceIs parent o -∗ traceutil.ctxTraceIs c' o) ∗
        □ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜k = GoInterface.ok key ∨ ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
          ⌜k = GoInterface.ok key → R v⌝ -∗
          (⌜k ≠ GoInterface.ok key⌝ -∗
            {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
            {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
          {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) }}
```

### F11 WithTimeout_weak

`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/WithTimeoutWeak.lean:120`
```lean
axiom v3rpc.wp_WithTimeout_weak [_root_.Perennial.context.Assumptions] (parent : GoInterfaceOk) (pd : context.ContextDesc (IProp GF))
    (timeout : time.Duration) (bg : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
       (if bg then iprop(⌜parent = _root_.Perennial.context.backgroundCtxVal ∧ pd.Values = ∅⌝)
        else iprop(srvCtxWeak parent pd ∗ levelTok v3rpc.ctxErrLvl ∗ v3rpc.ctxCauseOk parent)) }}
      (App (App (Val (@! _root_.Perennial.context.WithTimeout)) (Val #(interface.ok parent)))
        (Val #(timeout)))
    {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc) (d : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        ⌜ctx'.ty = go.GoType.PointerType _root_.Perennial.context.timerCtx.ty ∨
          ctx'.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty⌝ ∗
        (if bg then iprop(True) else levelTok v3rpc.ctxErrLvl) ∗
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        v3rpc.ctxChildErr ctx'
          { pd with Deadline := some d, PDone := iprop(True), Done_gn := γ' } ∗
        ((∃ c : Loc, ⌜ctx' = interface.mk (go.GoType.PointerType _root_.Perennial.context.timerCtx.ty) #c⌝ ∗
            _root_.Perennial.context.ctxField (_root_.Perennial.context.tcc c) ↦□
              (interface.ok parent : GoInterface)) ∨
          (∃ c : Loc, ⌜ctx' = interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c⌝ ∗
            _root_.Perennial.context.ctxField c ↦□ (interface.ok parent : GoInterface))) ∗
        v3rpc.ctxCauseOk ctx' }}
```

### B1 bootstrap

`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapOne.lean:99`
```lean
axiom bootstrap.wp_proofOne [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specOneQ (GF := GF) (hG := hG)
```

`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRestart.lean:125`
```lean
axiom bootstrap.wp_proofRestart [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specRestartQ (GF := GF) (hG := hG)
```

`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapUnserved.lean:107`
```lean
axiom bootstrap.wp_proofUnserved [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specUnservedQ (GF := GF) (hG := hG)
```

`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:172`
```lean
axiom bootstrap.wp_proof_dist [π : Net.NetProtoGS] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specDistQ (GF := GF) (hG := hG)
```

### F12 maps

`Proof/k8s_io/client_go/tools/cache/ErrorfSet.lean:47`
```lean
axiom wp_Errorf_setArgs [_root_.Perennial.fmt.Assumptions] (format : GoString) (args_sl : GoSlice) (args : List GoInterface)
    (_hargs : ∀ a ∈ args, ∃ m : Loc,
      a = interface.mkOk (k8s_io.apimachinery.pkg.util.sets.Set'.ty go.string) #m) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        [∗list] a ∈ args, ∃ (m : Loc) (dq : DFrac) (st : GMap GoString sets.Elem),
          ⌜a = interface.mkOk (k8s_io.apimachinery.pkg.util.sets.Set'.ty go.string) #m⌝ ∗ m ↦${dq} st }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err);
        [∗list] a ∈ args, ∃ (m : Loc) (dq : DFrac) (st : GMap GoString sets.Elem),
          ⌜a = interface.mkOk (k8s_io.apimachinery.pkg.util.sets.Set'.ty go.string) #m⌝ ∗ m ↦${dq} st }}
```

`Proof/k8s_io/client_go/listers/apps/v1/ErrorfLabels.lean:44`
```lean
axiom wp_Errorf_labelArgs [_root_.Perennial.fmt.Assumptions] (format : GoString) (args_sl : GoSlice) (args : List GoInterface)
    (_hargs : ∀ a ∈ args, (∃ x : GoString, a = interface.mkOk go.string #x) ∨
      ∃ m : Loc, a = interface.mkOk (go.GoType.MapType go.string go.string) #m) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        [∗list] a ∈ args, ⌜∃ x : GoString, a = interface.mkOk go.string #x⌝ ∨
          ∃ (m : Loc) (dq : DFrac) (st : GMap GoString GoString),
            ⌜a = interface.mkOk (go.GoType.MapType go.string go.string) #m⌝ ∗ m ↦${dq} st }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err);
        [∗list] a ∈ args, ⌜∃ x : GoString, a = interface.mkOk go.string #x⌝ ∨
          ∃ (m : Loc) (dq : DFrac) (st : GMap GoString GoString),
            ⌜a = interface.mkOk (go.GoType.MapType go.string go.string) #m⌝ ∗ m ↦${dq} st }}
```
