**Request for a decision: etcd's `grpc.EnableTracing = false` at its start (replaces the shape of 8061829508).** Draft. The tree is not converted to this shape; the tree with the first shape is commit `5be8d6cf21f`.

**Please look first at two differences from what was approved.**
- **Four axioms gain a clause, not three.** The first request missed `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` (section 3).
- **Six QuePaxa axioms change meaning.** The first request had not scanned them (section 3).

No axiom's text changes, and no axiom, trusted code or premise of a top-level theorem is added.

## 1. What was wrong with the first list
The first list had `examples/lib/etcdstart`, which the deployed member's package `examples/etcd/dist/server` imports, so the member's own initializer made `grpc.EnableTracing` read-only before etcd's main could store to it. The store's rule therefore had a precondition that is false at the program we want to verify (`server_no_store`, proved).

**Repair.** `etcdstart` leaves the list. Four packages of client programs, which no member imports, take its place. Five client constructors in the two example libraries take the fact as a premise instead of reading it from `etcdstart`.

## 2. New text
`tracingOff` is `EnableTracing ↦□ false`: the variable is `false` and nobody writes it any more. "Old" is the base `1dd150d2332`. Items marked † are new relative to the first request or differ from it.

**2.1 New definitions** (`Proof/runtime/FixCell.lean`, `Proof/google_golang_org/grpc/TracingOff.lean`)
```lean
def tracingOff : IProp GF := iprop(globalAddr google_golang_org.grpc.EnableTracing ↦□ false)
def someInit (S : List GoString) : IProp GF :=
  iprop(∃ q : GoString, ⌜q ∈ S⌝ ∗ ownGoStateLb (GMap.singleton q true))
def fixInv S a v γI : IProp GF :=
  iprop(initInv iprop(a ↦ v) γI ∨ ((startOver ∨ someInit S) ∗ a ↦□ v ∗ ∃ x, ghost_var γI (DFrac.own 1) x))
def fixCell S a v : IProp GF := iprop(∃ γI, inv startCellN (fixInv S a v γI))
def grpcFixers : List GoString :=                                                  -- †
  [go!"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote",
   go!"github.com/mit-pdos/etcd-grove/examples/etcd/dist/putget",
   go!"github.com/mit-pdos/etcd-grove/examples/etcd/auth",
   go!"github.com/mit-pdos/etcd-grove/examples/etcd/leaseN",
   go!"github.com/mit-pdos/etcd-grove/examples/lib/grpcdriver",
   go!"go.etcd.io/etcd/etcdutl/v3/snapshot", go!"raxos/replica/src"]
```
`pkgInitOff S g` (existing) is the package table `g` with every package of `S` marked "not initialized".

**2.2 grpc's package fact** `grpcInit`, first clause
```lean
old: globalAddr google_golang_org.grpc.EnableTracing ↦□ false ∗ …
new: fixCell grpcFixers (globalAddr google_golang_org.grpc.EnableTracing) false ∗ …
```

**2.3 Predicates that gain the clause**
```lean
grpcConnCore   old: … connCtxOk ctx cancel ∗ isPkgInit grpc ∗ …
               new: … connCtxOk ctx cancel ∗ isPkgInit grpc ∗ tracingOff ∗ …
grpcSrvNew     old: iprop(∃ so sh lis …, …)                 new: iprop(tracingOff ∗ ∃ so sh lis …, …)
clientCfgOk    old: … ∗ zapLoggerOk cfg.Logger')            new: … ∗ zapLoggerOk cfg.Logger' ∗ tracingOff)
retryClientOk  old: … ∗ clientEpPool c)                     new: … ∗ clientEpPool c ∗ tracingOff)
clientCoreAt   old: … (∃ cfg, clientF c go!"cfg" ↦□ cfg))   new: … (∃ cfg, clientF c go!"cfg" ↦□ cfg) ∗ tracingOff)
v3rpc.grpcCfgOk  old: … ∗ □ mvcc.api.isMvcc … C.E.γ)        new: … ∗ □ mvcc.api.isMvcc … C.E.γ ∗ tracingOff)
```

**2.4 grpc's specs that gain the premise**: `grpc.NewClient.spec`, `Dial.spec`, `DialContext.spec`, `NewServer.spec`
```lean
old: {{ isPkgInit grpc ∗ …            new: {{ isPkgInit grpc ∗ tracingOff ∗ …
```
Our Go model of `NewServer` leaves out its read of the variable, so its proof does not use the premise. The premise is there for the real code.

**2.5 The five premises** † (`P` is the unchanged rest)
```lean
etcdstart.NewClient.spec         old: {{ isPkgInit etcdstart ∗ levelTok 0 ∗ zapLoggerOk lg }}
                                 new: {{ isPkgInit etcdstart ∗ tracingOff ∗ levelTok 0 ∗ zapLoggerOk lg }}
etcdstart.NewClients.spec        old: {{ isPkgInit etcdstart ∗ levelTok 0 ∗ (zapLoggerOk lg ∗ eps ↦*□ addrs) }}
                                 new: {{ isPkgInit etcdstart ∗ tracingOff ∗ levelTok 0 ∗ (zapLoggerOk lg ∗ eps ↦*□ addrs) }}
etcdstart.NewClients.specO       the same change as NewClients.spec
etcdstart.NewClients.maintSpec   old: {{ isPkgInit etcdstart ∗ levelTok 0 ∗ (zapLoggerOk lg ∗ eps ↦*□ [ep]) }}
                                 new: {{ isPkgInit etcdstart ∗ tracingOff ∗ levelTok 0 ∗ (zapLoggerOk lg ∗ eps ↦*□ [ep]) }}
cluster3.NewClient.spec          old: {{ isPkgInit cluster3 ∗ levelTok 0 ∗ zapLoggerOk lg }}
                                 new: {{ isPkgInit cluster3 ∗ tracingOff ∗ levelTok 0 ∗ zapLoggerOk lg }}
```

**2.6 Package facts**
```lean
kvremote, putget, auth, leaseN †:  define_is_pkg_init iprop(True)  →  define_is_pkg_init tracingOff
etcdstart †:                       stays iprop(True)
etcdutl/v3/snapshot:               define_is_pkg_init iprop(True)  →  define_is_pkg_init tracingOff
grpcdriver:                        define_is_pkg_init drvFacts     →  define_is_pkg_init iprop(drvFacts ∗ tracingOff)
raxos/replica/src:                 define_is_pkg_init srcState     →  define_is_pkg_init iprop(srcState ∗ tracingOff)
```

**2.7 The store and what is above it**
```lean
etcdmain.storeTracing.law
  old: {{ isPkgInit grpc ∗ ownInitLb g σ0 }} EnableTracing <- false {{ RET #(); ownInitLb g σ0 }}
  new: {{ isPkgInit grpc ∗ ownInitLb (pkgInitOff grpcFixers g) σ0 }} EnableTracing <- false {{ RET #(); ownInitLb (pkgInitOff grpcFixers g) σ0 }}
```
The law is proved, and the field `MainLaws.storeTracing` that assumed it is gone. These take the same table, `ownInitLb g σ0` → `ownInitLb (pkgInitOff grpcFixers g) σ0`:
- `etcdmain.startEtcdOrProxyV2.spec`, which the first request listed;
- † `etcdmain.Main.spec`, `Stage1.etcdMain.law` and `Stage1.etcdMain_run`, which pass the state to it;
- † `etcdmain.initMain.wp_of`, with `ownInitializing (pkgInitOff grpcFixers g)`.

**2.8 The member's two specs** † `server.MainDeployment.spec` and `server.MainDeploymentLogger.spec`. They change only when the Go choice between our start and etcd's main is joined. Until then they keep their text.
```lean
old:  ∀ … (lm : lease.Mode), …
      ⌜EtcdVerifyOff⌝ ∗ startOver ∗ memberAreasFresh (memberDataDir m.name) ∗ …
new:  ∀ … (lm : lease.Mode) (g : GoString → IProp GF) (σ0 : GMap GoString Bool), …
      ⌜EtcdVerifyOff⌝ ∗ ownInitLb (pkgInitOff grpcFixers g) σ0 ∗ memberAreasFresh (memberDataDir m.name) ∗ …
```
- The new precondition gives the old one by ending the start (`newPre_gives_old`, proved), so the branch that runs `MainLogger` keeps its proof.
- Their two callers, `member_boot_dist` (`AdequacyMember.lean`) and the crash proof (`robust/ThmA.lean`), hold the package state just before the call and give it up there today.
- **These may need more.** `etcdmain.Main.spec` also takes the operating system's invariants, the data directory and the resource `F` of its own start. Whether the member's present premises give them has not been worked out. It does not depend on this decision.

**2.9 Other statements** †
- `client.grpcCfgOk_of_startedM` and its `.law`: the update `|==>` becomes `|={⊤}=>`, because the clause comes out of an invariant.
- `grpcproxy.wp_NewServer`: gains `∗ tracingOff`, from `grpc.NewServer`.

**Not changed:** `etcd_robust.spec`, `etcd_robust_nocrash.spec`, `k8s_robust.spec`, `k8s_robust_nocrash.spec`, any Go file, `etcdstart.Serve`. A started server already holds `startOver`, in its rafthttp transport, and that gives `Serve` the clause.

## 3. The axioms
| What happens | Axioms |
|---|---|
| Gain `tracingOff` as a premise | `ClientConn.Invoke`, `ClientConn.NewStream`, `Server.Serve`, `ServerMetrics.InitializeMetrics` † |
| Get stronger: grpc's package fact is a premise and becomes weaker | the 21 in the table |
| Change on both sides † | six QuePaxa registry equations |

For the first three the package fact is also a premise. In all they assume more than before: `tracingOff` gives back what the fact lost.

**`InitializeMetrics` in full.** Its text is
```lean
{{ promSrvMetrics m ∗ grpcSrvNew gs ics sics svcs regs sregs }} InitializeMetrics m gs {{ RET #(); grpcSrvNew gs ics sics svcs regs sregs }}
```
`grpcSrvNew` now starts with `tracingOff ∗`, so the axiom reads `{{ promSrvMetrics m ∗ tracingOff ∗ S }} … {{ tracingOff ∗ S }}`, where `S` is the old `grpcSrvNew`. `tracingOff` is persistent, so this follows from the old axiom by framing: it claims nothing new. It does not mention grpc's package fact. Its Go function reads the registered services (`gs.GetServiceInfo()`) and does not read the variable (the Go check, run on it separately, reaches no read).

**One registry equation in full.** `pbProposerMessageT_reqReg : grpcReqModelOf GF ProposerMessage.ty = some pbProposerMessageT`. It says which model an opaque registry holds for a message type. The model's `send` field is
```lean
def pmSend l m := iprop(⌜pmIn m⌝ ∗ isPkgInit raxos.replica.src ∗ repPM l .discard m)
```
- **What changes:** `isPkgInit raxos.replica.src` now also says `tracingOff`, and the grpc fact inside it has the new first clause. So the equation names a different predicate.
- **Direction:** the new `isPkgInit` gives everything the old one gave, since `tracingOff` is the old clause. A sender must therefore show at least as much as before.
- **Why it stays consistent:** the registry is opaque, and the existing witnesses hold whatever the package facts say.
- The other five are `pbDecideRequestT_reqReg`, `pbDecisionsT_reqReg`, `pbRecorderResponseT_repReg`, `pbDecideResponseT_repReg` and `pbEmptyT_repReg`.

The direction and the framing above are by argument, not checked in Lean.

**Does one of the 21 read the variable, and so need the premise too? No.** The readers in grpc v1.84.0 are exactly `NewServer` (`server.go:733`), `handleStream` (`server.go:1547`) and `newAttemptLocked` (`stream.go:579`).
- **Go check**: from the axiom's Go function, with any arguments and the goroutines it starts, does the call graph reach a reader? Run on the member, k8s, etcd's main and QuePaxa. In each run the functions known to read are reported. This is the only check that sees the code behind an axiom.
- **Lean check**: does the axiom's statement reach the variable other than through grpc's package fact? No, for all 21. It sees only bodies that are in Lean.

| Axiom | Go function | Covered by |
|---|---|---|
| `context.WithCancelValCtx.wp_core` | `context.WithCancel` | Go, Lean |
| `txnRequestStringer.String.implOk` | `txnRequestStringer.String` | Go, Lean |
| `AlarmMember.String.implOk` | `AlarmMember.String` | Go, Lean |
| `RangeRequest.String.implOk` | `RangeRequest.String` | Go, Lean |
| `bootstrap.wp_proof_dist`, `.wp_proofOne`, `.wp_proofUnserved` | `etcdserver.bootstrap` | Go with one path cut, Lean, reading |
| `bootstrap.wp_proofRestart` | the same | Go with the same cut, Lean, reading |
| `storage.NewBackendQuota.wp_proof` | `storage.NewBackendQuota` | Go, Lean |
| `txn.WarnOfExpensiveRequest.implOk` | `txn.WarnOfExpensiveRequest` | Go, Lean |
| `txn.WarnOfFailedRequest.implOk` | `txn.WarnOfFailedRequest` | Go, Lean |
| `auth.authStore.AuthInfoFromTLS.implOk` | `authStore.AuthInfoFromTLS` | Go, Lean |
| `auth.redactToken.implOk` | `auth.redactToken` | Go, Lean |
| `auth.tokenSimple.genTokenPrefix.implOk` | `tokenSimple.genTokenPrefix` | Go, Lean |
| `auth.newTokenProviderJWT.implOk` | `auth.newTokenProviderJWT` | Go, Lean |
| `v3rpc.logUnaryRequestStats.implOk` | `v3rpc.logUnaryRequestStats` | Go, Lean |
| `grpc.WithKeepaliveParams.wp_proof` | `grpc.WithKeepaliveParams` | Go, Lean |
| `EtcdServer.monitorClusterVersions.implOk` | `EtcdServer.monitorClusterVersions` | Go, Lean |
| `EtcdServer.monitorStorageVersion.implOk` | `EtcdServer.monitorStorageVersion` | Go, Lean |
| `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto` | `EtcdServer.leaseTimeToLive` | Go, Lean |

**The cut path, for your own reading.** `bootstrap` does reach a read, through `v3discovery.JoinCluster`, when a new cluster is configured with discovery endpoints (`etcdserver/bootstrap.go:463`). The first three axioms have a premise that there are none (`bootCfgFresh`). The fourth has the member's WAL, and with a WAL `bootstrap` only warns that discovery is ignored (`bootstrap.go:493`). Both are by reading.

**QuePaxa.** Its theorem's modules have 65 axioms, and 9 state the package fact: `Invoke`, `Serve`, `genTokenPrefix` and the six equations. The Go check covers the Go functions of its other axioms, and none reaches a read.

Details and outputs: `notes/axiom-review/enable-tracing/README.md`.

## 4. The deployed member, both branches
`member_both` (`proto/T3.lean`, proved in scratch):
```lean
theorem member_both … (hfips : godebugFips140 = go!"" ∨ godebugFips140 = go!"off")
    (hbinlog : fsEnv go!"GRPC_BINARY_LOG_FILTER" = go!"") (hhost : netutil.GetDefaultHost.spec) (logger : Bool) :
    ownGoState ∅ ∗ regsFree etcdmain.regQs ⊢
      WP (bootThen (if logger then #() else EnableTracing <- false))
        {{ v, ⌜v = #()⌝ ∗ startOver ∗ tracingOff ∗ isPkgInit dist/server }}
```
`bootThen e` runs `etcdmain`'s initializer, then `dist/server`'s, then `e`. From an empty package state either branch ends with the start over and the variable read-only.
- **Hypotheses:** the FIPS debug setting is unset or `off`; the binary-log variable is empty; `GetDefaultHost`'s spec, which is not proved today and which every initializer theorem above `embed` takes.
- **Axioms:** Lean's three and those of the packages' initializers. No `sorry`.
- It also shows that the closures of `etcdmain` and `dist/server` contain none of the seven packages: otherwise the table would have no proof.

**Two limits.**
1. `dist/server` does not import `etcdmain` in this tree, so the two initializers run one after the other over a table made for both. In the real program there is one import closure.
2. The choice is a Lean `Bool`, not Go's random draw.

`etcdMain_run` is not proved at the member.

## 5. How each importer of `etcdstart` gets `tracingOff`
"Proved" means a scratch lemma on the real package facts with this list and these facts (`proto/Importers.lean`, 27 lemmas, only Lean's three axioms). It says the fact follows from what the program's spec already holds. That the program's own proofs then go through is **argued** in every row, because they are not converted.

| Program | From | Status |
|---|---|---|
| `dist/kvremote`, `dist/putget`, `auth`, `leaseN` | its own package fact | proved; the four generated initializers also build |
| `dist/client`, `dist/readproxy`, `dist/readlaunch` | imports `kvremote` | proved |
| `k8s/dist` | imports `dist/client`, so `kvremote` | proved |
| `dist/putgetk` | imports `putget` | proved |
| `auth3`, `authN`, `authlease` | imports `auth` | proved |
| `putget`, `putget3`, `putgetN`, `watch`, `cache`, `lease`, `leaseexpiry`, `compacted`, `compactwatch`, `txnlin`, `txnlinfaultsN`, `k8s/compactor`, `k8s/etcd3` | the start bundle its spec takes (`memberStartRes` has `startOver`) | proved |
| `partition`, `leasecatchup` | the cluster's start bundle (`cluster3.startRes`) | proved |
| `dist/server`: `MainLogger`'s branch, and `etcdstart.Serve` anywhere | the start is over | proved (`member_both`; for `Serve`, `tracingOff_of_isServerReqM` on `5be8d6cf21f`) |
| `restart`, `restart1`, `restartN`, `lib/authwork`, `lib/txnwork` | make no client through the five specs | read from the Go code |
| `etcd/all`, `k8s/all` | run the programs above, each with its own start bundle | argued |
| `crashreconf`, `dist/leasetiming`, `lib/walarea`, `axiomcx/*`, the test harness `examples/etcd/dist` | no proof in the tree | nothing to do |

`leaseN` is on the list because its function `check` takes neither a start bundle nor a server. `dist/backup` does not import `etcdstart`; it uses the fact of `snapshot`, as in the first shape. k8s's members run `dist/server`'s program, so they are the member's case.

**If a member's program ever imports one of the seven packages, the store loses its proof.** It does not become unsound.

## 6. Measured, and only expected
**Measured with the first shape** (build and gates on `fc0d81e30f1`; `5be8d6cf21f` differs from it only in notes):
- The full build passes.
- **Trust rows** against `1dd150d2332`: none appears or disappears. 31 axioms have a new fingerprint: 4 + 21 + 6, as in section 3. All 31 already differed from the recorded baseline at the base commit.
- **Gates:** the trust, pin and collection gates fail exactly as at the base. Three more failed. Two (`import-all`, `tier`) were caused by scratch files and pass without them. `api` failed because grpc's list of importable modules lacked `TracingOff`; `49ade4fa25a` adds it and the check passes. The whole gate script was not rerun after that.
- **Top-level statements:** the only definition the four robustness statements reach in a changed module is `grpcRepliesFit`, which itself is unchanged.

**Measured for this shape, in scratch only:** the lemmas of section 5, `member_both`, the four new initializers, and that the seven spec texts of 2.5 and 2.8 typecheck.

**Only expected for this shape:**
- the same 31 rows;
- a full build and gates;
- the proofs of the five specs and of their callers;
- that the count of changed statements stays as listed. The first request's count grew during conversion.

**Asked of you:** approve the list of 2.1, the facts of 2.6 and the premises of 2.5; the fourth axiom with the clause; and the changed meaning of the six QuePaxa equations.
