**Request for a decision: etcd's `grpc.EnableTracing = false` at its start.** Proposal; nothing in the tree is converted.

etcd's `main` starts with this store (`server/etcdmain/etcd.go:44`). grpc's package fact says the variable is `false` and read-only for good, so the store has no proof. Real grpc v1.84.0 reads the variable in `NewServer` (`server.go:733`), under `Serve` (`server.go:1547`) and in every call attempt (`stream.go:579`). Our axioms hide those reads, so the rule for the store must exclude a goroutine that is inside them.

**Idea.** Entering grpc needs the physical fact `tracingOff`: the variable is read-only and `false`. A process gets it in one of two ways:
- from `startOver`, once its start is over (etcd's own `main`);
- from the initializer of a package that etcd's `main` does not import. Four packages do this: `examples/lib/etcdstart`, `examples/lib/grpcdriver`, `etcdutl/v3/snapshot` and QuePaxa's `raxos/replica/src`. Every example that uses grpc imports one of them, so its `isPkgInit` already gives `tracingOff`, and its specs keep their text.

The store needs the package state, at a table saying that none of the four is initialized.

## Statements that change

**1. New definitions** (`cell` is `globalAddr google_golang_org.grpc.EnableTracing`)
```lean
def tracingOff : IProp GF := iprop(cell ↦□ false)
def grpcFixers : List GoString :=
  [go!"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart", go!"github.com/mit-pdos/etcd-grove/examples/lib/grpcdriver",
   go!"go.etcd.io/etcd/etcdutl/v3/snapshot", go!"raxos/replica/src"]
def someInit (S) : IProp GF := iprop(∃ q, ⌜q ∈ S⌝ ∗ ownGoStateLb (GMap.singleton q true))
def fixInv (S) (a) (v) (γI) : IProp GF :=
  iprop(initInv iprop(a ↦ v) γI ∨ ((startOver ∨ someInit S) ∗ a ↦□ v ∗ ∃ x, ghost_var γI (DFrac.own 1) x))
def fixCell (S) (a) (v) : IProp GF := iprop(∃ γI, inv startCellN (fixInv S a v γI))
```
`fixCell` is `startCell` (used for rafthttp's two timeouts) with `someInit S` as a second way to become read-only.

**2. grpc's package fact** `grpcInit` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`), first clause; the rest is unchanged
```lean
old: globalAddr google_golang_org.grpc.EnableTracing ↦□ false ∗
new: fixCell grpcFixers (globalAddr google_golang_org.grpc.EnableTracing) false ∗
```

**3. The three axioms: text unchanged, meaning changed.** Two predicates in their premises gain a clause, so each axiom assumes more there.
```lean
grpc.ClientConn.Invoke.spec:     isPkgInit grpc ∗ grpcConn conn addrs ics dopts Ok ∗ …
grpc.ClientConn.NewStream.spec:  isPkgInit grpc ∗ grpcConn conn addrs ics [] Ok ∗ grpcConnOpts conn d ∗ …
grpc.Server.Serve.spec:          {{ isPkgInit grpc ∗ grpcServeTok gs lis a Svc }} … {{ err, RET #err; True }}
```
- `grpcConnCore` (inside `grpcConn` and `grpcConnFresh`), last clause. Old: `connCtxOk ctx cancel ∗ isPkgInit grpc`. New: `connCtxOk ctx cancel ∗ isPkgInit grpc ∗ tracingOff`.
- `grpcSrvNew` (inside both arms of `grpcServeTok`). Old: `iprop(∃ so sh …, …)`. New: `iprop(tracingOff ∗ ∃ so sh …, …)`.

**4. Proved specs that gain the premise.** `grpc.NewClient.spec`, `grpc.Dial.spec`, `grpc.DialContext.spec`, `grpc.NewServer.spec`:
```lean
old: {{ isPkgInit grpc ∗ …            new: {{ isPkgInit grpc ∗ tracingOff ∗ …
```
Our Go model of `NewServer` omits the read of the variable, so its proof would not notice a missing premise. The premise is there for the real code.

**5. Carriers.** `clientCfgOk`, `retryClientOk`, `clientCoreAt` and `v3rpc.grpcCfgOk` each gain `∗ tracingOff`. This keeps the text of 14 clientv3 and server specs.

**6. Facts of the four packages**
```lean
etcdstart, snapshot:  define_is_pkg_init iprop(True)   →  define_is_pkg_init tracingOff
grpcdriver:           define_is_pkg_init drvFacts      →  define_is_pkg_init iprop(drvFacts ∗ tracingOff)
raxos/replica/src:    define_is_pkg_init srcState      →  define_is_pkg_init iprop(srcState ∗ tracingOff)
```

**7. The store's law** (branch p2-su-main, not landed)
```lean
old: {{ isPkgInit grpc ∗ ownInitLb g σ0 }} EnableTracing <- false {{ RET #(); ownInitLb g σ0 }}
new: {{ isPkgInit grpc ∗ ownInitLb (pkgInitOff grpcFixers g) σ0 }} EnableTracing <- false {{ RET #(); ownInitLb (pkgInitOff grpcFixers g) σ0 }}
```
`startEtcdOrProxyV2.spec` takes the same table. The program's own proof chooses the table, so no top-level statement gains a hypothesis.

**Count.** 0 axiom texts. 3 axioms change meaning. 15 existing definitions and specs change text: `grpcInit`, 6 predicates, 4 specs, 4 package facts. On p2-su-main, 2 more statements change.

## Why every caller meets the premise
- The 82 specs and 5 inline triples that an explicit `startOver` premise would have changed all hold `isPkgInit` of a package that is, or imports, `etcdstart` or `grpcdriver`. For the dist client and k8s this inheritance is checked in Lean; for the others it is read from the specs and the import lists.
- `examples/etcd/dist/backup` does not import `etcdstart`. Its proof holds `isPkgInit` of `snapshot`, hence the third package.
- QuePaxa's callers hold `isPkgInit` of `raxos/replica/src`, or of `quepaxanet`, which imports it.
- etcd's `main`, after its start, uses `startOver`.

## A goroutine already inside grpc
It entered with `tracingOff`, which came from `startOver` or from one of the four packages being initialized. The storer holds the package state, which contradicts `startOver`, and its table contradicts the other. So at the store no goroutine is, or ever was, inside grpc's reads. A goroutine started earlier may exist, but it cannot have entered. When the start ends the variable becomes read-only, `tracingOff` is available from then on, and no later store has a proof. A client cannot end the start and keep the package state, because ending it consumes that state.

## Checked in Lean
Scratch only, on the real translations, with no `sorry` and only Lean's three standard axioms:
- the store's triple for this variable, from its `fixCell`;
- `startOver` makes the variable read-only;
- a listed package's initializer makes it read-only right after it is marked initialized (both forms of the initializer rule);
- the dist client's and k8s's package facts give `etcdstart`'s;
- `embed`'s initializer can run at a table with `etcdstart`, `grpcdriver` and `raxos/replica/src` off.

`etcd_robust.spec`, `etcd_robust_nocrash.spec` and `k8s_robust.spec`, on the unconverted tree, reach no package fact and neither of the two grpc predicates. They should therefore not move.

## Alternatives
| Shape | Result |
|---|---|
| `startOver` as a premise throughout | Sound, but about 98 changed statements |
| In a grpc address fact (`grpcAddrAt`) | Wrong kind of fact: addresses are shared by all machines and survive crashes, the start is per process. A connection may also have no address |
| In thread tokens | The storer would need every token, but the unused ones belong to the semantics |
| Left by the boot in grpc's invariant | A caller that finds the start not over has nothing to refute that case |
| Invariant "the cell holds `false`", opened by both sides | **Unsound.** A store takes two steps, so it cannot keep the invariant open, and a concurrent load is undefined behaviour. In Go it is a data race even when the value is the same. The axioms' hidden reads would conceal it |
| Remove the store in our fork | 0 statements; the variable is already `false`. Needs approval of a Go change |

## Limits
- **Not measured, because nothing is converted:** trust rows, the statement closure after the change, `etc/polwalk.py`, the full build and the gates. The count of 15 is by analysis and could grow a little during conversion.
- **Other axioms.** In the etcd and k8s proofs, 24 of 250 axioms have grpc's package fact somewhere in their statement: the three above and 21 more. For those 21 the fact gets weaker, so the axiom gets stronger. By name none of them reads the variable; that needs a review. The list is in `ax2.log`. QuePaxa's axioms were not scanned.
- `snapshot` was not in the table checked in Lean, and etcd's `main` package has no initializer proof yet. That none of the four is among its imports is read from the 400 packages its translation reaches.
- If `main` ever imports one of the four, the store loses its proof. It does not become unsound.
- "No race" is in Perennial's sequentially consistent model, as for rafthttp's timeouts.
- That no other grpc function reads the variable comes from reading grpc's source.

**Asked of you:** approve the changed meaning of the three axioms and the new clause of `grpcInit`, or choose removal of the store in the fork.
