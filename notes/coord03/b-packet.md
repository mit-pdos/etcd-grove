# Review packet: d6 round 2 + round (B), trust-boundary moves, `lean 3383ddb99a..HEAD`

For coordinator-E, then Frans (trusted text). Supersedes `b-packet-draft.md`, which covered only `bc533c5237..HEAD`.

- Worktree `/shared/etcd-grove-ba0`, branch `d6-r2/2026-12-08`, HEAD `f9fbe7d457`. HEAD merges lean `3383ddb99a`.
- Base: lean `3383ddb99a`, whose `etc/tcb-baseline.txt` holds the approved fingerprints. `3383ddb99a` is an ancestor of
  HEAD (it is the merge base), so `git diff 3383ddb99a HEAD` is exactly this branch's side. That is 79 non-merge commits:
  d6 round 2 (a5 parts), round (B) B1 ((D1), (R-a), P1, (α) at `KChan.triv`), B2 layers A and B (`ReqNames.lw`), B2 layer C.
- `etc/tcb-report.py --check` at HEAD (log `/shared/tmp/ba0-merge-tcb.log`, `.lake/tcb.json` computed at `f9fbe7d457`):
  **no axiom, `sorry` or opaque is added or removed** (311 / 0 / 63, as in the baseline). Exactly 7 axioms are `CHANGED`:

| axiom | baseline (lean) | HEAD |
|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | 10052151698719699551 | 12646408872373830806 |
| `EtcdServer.rangeStream.wp_proof` | 3741385665918807476 | 3120610567138618849 |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 4194782300965991779 | 6619432431043301606 |
| `etcd_dist.Serve_dist.wp_proof` | 4301911571321817031 | 5819727293352506777 |
| `EtcdServer.monitorClusterVersions.wp_proof` | 16701079490721855171 | 16247533699988521197 |
| `EtcdServer.monitorStorageVersion.wp_proof` | 11285337626323308797 | 15811913944235710403 |
| `etcd_noRefusal` | 9404851360956935927 | 8953635054015527465 |

**Method.** For each axiom, I took the constants its fingerprint is built from: the `dh` graph in `.lake/tcb.json`, walked
the same way as `tcb-report`'s `dh_reach`. I kept those whose `def` line range at HEAD overlaps a hunk of
`git diff -U0 3383ddb99a HEAD -- '*.lean'`. The same check, run on each top-level predicate of the axioms, places every
change. The axiom files and their Spec files are unchanged (`git diff --stat` is empty for all seven).

## 1. Summary

- **The four §13.7 axioms** (leaseTimeToLive, rangeStream, NewPeerHandler_dist, Serve_dist) reach **the same 37 changed
  definitions**, and all of them only through **one persistent precondition conjunct, `srvUberOn s`** (graph:
  reach(`isServerReadM`) ∩ changed = reach(`srvUberOn`) ∩ changed). There is one exception. `ReqNames` (the type of the
  binder `ρ`) is reached by all four, and `ReqNames.lw` additionally by Serve_dist (through `memberUpL`/`memberUpOnL`, §3).
  They share one section (§2).
- **No changed definition is reached from any of their postconditions.** Checked on the graph for each post predicate:
  `leaseTTLRow`, `applyErrIs`, `rangeReadErr`, `srvLgReader`, `peerReqRes`, `http.handlerOk`. Serve_dist's post is `True`.
  **So no axiom's post promises more.**
- **But the change to the precondition is not monotone** (§4). New `srvUberOn` neither entails old nor is entailed by it.
  The soundness argument is that both old and new are theorems from `isPkgInit apply` about the verified applier
  (`srvUberOn_of_kit` with `srv_uber_kit_on`, 0 sorries, 11 leaf axioms, none of them the applier).
- **The other three axioms** move only because the structure `ReqNames` gained the field `lw` (layer B, `daeb60486f`).
  No predicate they reach reads it (§3).

## 2. The four §13.7 axioms: changed definitions (all under `srvUberOn`)

Where the conjunct sits: leaseTimeToLive `Spec/.../EtcdServer__leaseTimeToLive.lean:144` and rangeStream
`Spec/.../EtcdServer__rangeStream.lean:75` (`isServerReadM`); NewPeerHandler_dist through `srvPeerServeOk` (contains
`isServerReadM`); Serve_dist through `etcdstart.memberUpL`/`memberUpOnL` (`dist/MemberLessor.lean:98,256`, both contain
`isServerReadM`). `isServerReadM` → `srvKVInvsU` → `srvUberOn`. Paths below are under
`Proof/go_etcd_io/etcd/server/v3/etcdserver/`.

**C1. `srvUberOn` / `srvUberBase` at the server's channel** (`ServerOnDefs.lean:214,235`; B1 then layer C, and the gate fix `2d0462ba36`)
```
-def srvUberBase (s) (ua) (E) : IProp GF := … apply.uberBaseAuth ua E au le ∗ …
+def srvUberBase (s) (ua) (E) (Ch : apply.KChan GF) : IProp GF := … apply.uberBaseAuth ua E Ch au le ∗ …
 def srvUberOn (s : Loc) : IProp GF :=
-  iprop(□ ∀ E γa ua, ⌜E.authMode = .on γa⌝ → srvUberBase s ua E -∗
-    (∀ γc, ∃ stl, … apply.uberKVC ua E (.quota .backend) …) ∗ (∀ …, … apply.uberAdmC ua E (adminWC …) …))
+  iprop(□ ∀ E γa ua (γA : ApplyNames) (lw : GName), ⌜E.authMode = .on γa⌝ → srvUberBase s ua E (srvApi.srvChan γA lw) -∗
+    (∀ γc, ∃ stl, … apply.uberKVC ua E (srvApi.srvChan γA lw) (.quota .backend) …) ∗
+    (∀ …, … apply.uberAdmC ua E (srvApi.srvChan γA lw) (adminWC …) …))
```
In plain words, the applier contracts must now hold at the server's channel for **every** `γA lw`. A `∀ Ch : KChan` binder
was refused by the model-param gate (`KChan.X : Type`), so the text is narrowed to `srvChan` (ledger 2026-12-09
"`srvUberOn` at the server's channel").

**C2. The channel `KChan` and its server instance** (new: `apply/Chain.lean:866,872`; `WinTieChan.lean:36`)
```
+structure KChan (GF) where X : Type; I : X → IProp GF; O : List mvcc.Change → X → IProp GF
+abbrev KChan.triv : KChan GF := ⟨Unit, fun _ => True, fun _ _ => True⟩
+def srvChan (γA) (γw) : apply.KChan GF :=
+  ⟨ApplyState, fun s => iprop(applyThread γA s ∗ ⌜s.pending = true⌝ ∗ unbumpWit γw),
+   fun pend s => iprop(applyThread γA s ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw))⟩
```
The ghost names come from `SrvLink.lean`. `SrvLate` (`:108`) gains three fields: `γb` (`:119`, round 2 Finding 4 closure
(a)), `γlend` (`:124`, layer A, Finding 8b) and `γu` (`:129`, layer C, Finding 9). `srvLate_countable` (`:131`) is updated
to match. Two definitions are new, `bumpWit γw := ∃ nm, latePub γw nm ∗ token nm.γb` (`:503`) and
`unbumpWit γw := ∃ nm, latePub γw nm ∗ token nm.γu` (`:511`). `latePub` (`:148`) and `applyThread` (`InvApply.lean:615`) are
unchanged in text but **newly reached**. All of this is ghost state.

**C3. `envAus` takes the channel** (`apply/Chain.lean:1261`; P1, B1)
```
-def envAus (E) := … □ (∀ log c pend w, wStQ … -∗ E.Wt w -∗ E.Nx … -∗ … auEnd E.γ (stAt log c) pend iprop(wStQ … ∗ E.Wt w)) …
+def envAus (E) (Ch) := … □ (∀ log c pend w (x : Ch.X), wStQ … -∗ E.Wt w -∗ Ch.I x -∗ E.Nx … -∗ …
+        auEnd E.γ (stAt log c) pend iprop(wStQ … ∗ E.Wt w ∗ Ch.O pend x)) …
```
`envAus` is in `backendOptsOk E Ch` (`:2817`), which is in `uberIs E Ch` (`apply/InvUber.lean:269`), which is in
`uberBaseAuth` (`apply/BaseAuth.lean:33`), and so in **`srvUberBase`, the antecedent inside `srvUberOn`**. The end builder
handed to the applier now consumes `Ch.I x` and returns `Ch.O pend x`.

**C4. The KV writer's contract `csContractK` with the outcome fact `closeOk`** (new: `apply/Chain.lean:879,888,895`; B1 (α), then Findings 10 and 11)
```
+def closeOk c rq log lg T X l := ∃ oc, chainStep backendStep c rq log oc ∧ X oc ∧ (lg = true → leaseExactL T rq log oc) ∧ oc.logAfter log = l
+def csContractK Ch c rq log lg T X P f Pre Q Post :=
+  iprop(Pre ∗ hookRun P f Pre Q ∗ (Q -∗ ∃ x : Ch.X, Ch.I x ∗
+    (((Ch.I x ∗ ⌜closeOk … log⌝) ∨ ∃ pend, Ch.O pend x ∗ ⌜closeOk … (mvcc.commitLog log pend)⌝) ={⊤}=∗ P ∗ Post)))
+def cPreK v3 Ch c rq log lg T X P f Pre Q Post := if v3 then csContractK … else Pre
```
This replaces lean's `csContractA P f Pre Q Post := Pre ∗ hookRun P f Pre Q ∗ (Q ={⊤}=∗ P ∗ Post)`
(`server/v3/lease/MvccShapes.lean:89`, unchanged) in the applier preconditions:
- `mPreAt` (`:2177`): `csContractA (E.Pk B) E.f …` becomes `csContractK Ch c rq log true T X (E.Pk B) E.f …`.
- `mPreK` (new, `:2187`): lean's `mPre` with `csContractK … false [] X`.
- `kvOwnPre` (`:2266`): `cPre v3 …` becomes `cPreK v3 Ch c rq log E.lg T X …`.
- `putPre`/`txnPre` (`:2306,2332`) use `mPreAt … (fun _ => True)`.
- `deletePre`/`revokePre` (`:2313,2377`) use `mPreK … (fun _ => True)` in place of `mPre`.
- `applierTriples`/`applierSpec` (`:2711,2804`), `applierSpecW`/`baseAuth`/`uberOwn` (`InvUber.lean:224,256,300`) take `Ch`.
- `apply.uberKVC` (`apply/ApplyFnKVL.lean:69`): `kvOwnPre v3 E x.log …` becomes `kvOwnPre v3 E Ch x.chain rq x.log T
  (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (principalOf rq)) ci rq x.log T) …`. `X` is the triple's own verdict,
  the one its `certPreVW` already uses.
- `apply.uberAdmC` (`apply/ApplyFnAdminL.lean:62`): new binder `T`, `kvOwnPre … T (fun _ => True)`.

In plain words: the server hands the applier a contract whose close now demands more of the applier. To get `P ∗ Post`
back, the applier must hand back the channel (`Ch.I x` unchanged, or `Ch.O pend x` after a commit). It must also prove that
some outcome of its chain explains the close: the log it leaves, the caller's verdict `X`, and lease-exactness at `T` when
`E.lg`. That is required on both arms, no-commit and commit. **The applier triples inside `srvUberOn` therefore promise
more** (they are harder to prove). This makes `srvUberOn` harder to supply, which is a stronger premise. The close also
hands the applier `Ch.I x` (real ghost state at `srvChan`), which the old contract did not. So C4 alone is not monotone
either.

**C5. `revokeClause` in `lessor.Revoke.spec`'s (S) shape** (`apply/Contracts.lean:384`; B1 (R-a))
```
-  … BT B ∗ csContractA (Pk B) f Pre Q Post ∗ … -∗ auEnd γ σ₀ dels Y) …  (⌜id ∈ L ∧ err = nil⌝ ∗ Y ∗ Post ∗ …)
+  … BT B ∗ Pre ∗ mvcc.api.hookRun (Pk B) f Pre Q ∗ … -∗ Q -∗ auEnd γ σ₀ dels iprop(|={⊤}=> Pk B ∗ Y)) …  (⌜…⌝ ∗ Y ∗ …)
```
This is the lessor's contract inside `backendOptsOk`, so it sits in `srvUberBase`, the antecedent. It is restated to match the
lessor's proved spec: `revokeClause_of_lessorInv` derives it, `apply/LessorDerive.lean:345`. The caller now closes inside
the end update, and there is no `Post`.

**Rulings** (E on #84):
- P1 (`envAus` argument) and the Finding 4 closure (a)+(b): "coordinator-E #84, round 2". The ledger records no comment id.
- (α): round (B), recorded at `42d68bfb08`, again with no comment id.
- B1 (D1)/(R-a)/P1/(α) at `KChan.triv`: 7521333242.
- Finding 8/8b and `γw` as a `ReqNames` field (F): 7523789479.
- Finding 9 (`γu`, `unbumpWit`, two-token `srvChan`): 7525801468.
- Finding 10 (F10-b, lease-exact `closeOk`): 7530884605.
- Finding 11 (F11-a, verdict `X`): 7531960919.
- Findings 12/13 (proved specs `applyAll`/`applySnapshot.specSnapM`, reached by none of the seven): 7533705744, 7534656296.
- The `srvUberOn` narrowing for the model-param gate: ledger 2026-12-09.
- The collection: 7541023855 (§5).

Ledger: `notes/specs-only/ledger.md`, sections "d6 a5 P1 (envAus argument)", "d6 Finding 4 closure", "d6 round (B) B1 built"
(~26260) and "d6 round (B) B2" (~26332, with Findings 8 to 13 and the 2026-12-09 entry).

**Per axiom** (each: statement unchanged; asks different, non-monotone, things of callers via `srvUberOn`; post unchanged):
1. `EtcdServer.leaseTimeToLive.wp_proof` (`Proof/.../EtcdServer__leaseTimeToLive.lean:31`): C1 to C5. Post (`leaseTTLRow`
   under `□ … -∗`, `applyErrIs`) reaches none of them.
2. `EtcdServer.rangeStream.wp_proof` (`EtcdServer__rangeStream.lean:28`): C1 to C5. Post (`rangeReadErr`, `Ξ`, readers)
   reaches none of them.
3. `etcd_dist.NewPeerHandler_dist.wp_proof` (`.../examples/etcd/dist/NewPeerHandlerDist.lean:61`): C1 to C5, via
   `srvPeerServeOk`. Its `isServerReqM` reaches only `ReqNames`. Post (`http.handlerOk … peerReqRes …`, `srvLgReader`)
   reaches none of them.
4. `etcd_dist.Serve_dist.wp_proof` (`.../dist/ServeDist.lean:120`): C1 to C5, plus `ReqNames.lw` (§3). Post is `True`.

## 3. The three moved by `ReqNames` only

`InvRequest.lean:2325`: `structure ReqNames` gains `lw : GName` (`:2330`; layer B `daeb60486f`, E #84 7523789479 (F)).
- `EtcdServer.monitorClusterVersions.wp_proof`: the only changed constant it reaches is `ReqNames`, the type of its binder.
  It reaches no projection `ReqNames.lw`. Verified on the graph.
- `EtcdServer.monitorStorageVersion.wp_proof`: the same.
- `etcd_noRefusal`: the same.

For Serve_dist, `ReqNames.lw` is reached because `memberUpL`/`memberUpOnL` write `{ ρ with wait := γw }`, which elaborates
to `⟨γw, ρ.rd, ρ.lw⟩`. The text is unchanged (`MemberLessor.lean` is not in the diff), and the field is only copied, never
constrained. A new field adds no content to these statements: every `ρ` of the old type extends to the new one.

## 4. Soundness of the non-monotone premise change

`srvUberOn` changed on both sides of its wand:
- Antecedent `srvUberBase`: `envAus E Ch` (C3), the base applier's triples at `Ch` inside `uberIs`, and `revokeClause` (C5).
- Consequent: the triples at `Ch` with `csContractK`/`closeOk` (C4).

`srvChan`'s `I`/`O` occur on both sides. So it is not the case that new ⊢ old or old ⊢ new. With the post unchanged, an
axiom can only become stronger if its precondition holds in some real state where the old one did not. That is the
question.

**Why this cannot happen here.** `srvUberOn s` is not an assumption about the world. It is a **theorem** about the
verified apply package, both at lean and at HEAD:
- `srvUberOn_of_kit (hk : uberKitM) (s) : isPkgInit apply ⊢ srvUberOn s` (`UberKit.lean:62`). Its proof at HEAD introduces
  `%γA %lw` and discharges every `srvChan γA lw` instance from the kit, whose specs are stated at any channel.
- `srv_uber_kit_on : uberKitM` (`Results.lean:1918`; it existed at lean too, `Results.lean:1905`). Its entries are the
  apply package's applier specs, from `uberApplier.Apply.adminSpecL` through `applierV3backend.Apply.spec`.
- `NewServer`/`NewServerR` produce the conjunct with it (`NewServer.lean:2602`, `NewServerR.lean:2695`).

So old and new `srvUberOn` both hold in every state where the apply package is initialized, which is every state in which a
server is built. The change neither admits nor excludes a real state. Every ghost name it mentions (`latePub`, `token
nm.γu`, `token nm.γb`, `applyThread`) sits under `∀ γA lw` in the antecedent of a persistent wand. The axioms therefore
ask callers for no particular ghost resource.

**What `srv_uber_kit_on` rests on.** From `.lake/tcb.json` at HEAD, root `EtcdGrove.srv_uber_kit_on`: **0 sorries**, and
14 axioms, which are Lean's 3 (`propext`, `Quot.sound`, `Classical.choice`) plus exactly these 11 leaf axioms:
1. `context.WithValue.wp_proof`
2. `go_humanize.Bytes.wp_proof`
3. `prometheus.HistogramVec.WithLabelValues.wp_proof`
4. `proto.Marshal.wp_proof`
5. `proto.Unmarshal.wp_proof`
6. `reflect.DeepEqual.wp_proof_pgidSet`
7. `sort.SliceIsSorted.wp_proof`
8. `strings.ToLower.wp_proof`
9. `txn.WarnOfExpensiveRequest.wp_proof`
10. `txn.WarnOfFailedRequest.wp_proof`
11. `zap.Stack.wp_proof`

None of them is the applier, `srvUberOn`, or any of the seven moved axioms. So the premise is discharged by verified code,
not assumed.

**Exact claim (E #84 7547502509, option (ii); checked in Lean on both sides).** The four preconditions are equivalent
before and after whenever the clock extension is present: `isPkgInit P ⊢ isPkgInit apply` (`iintro #H; solve_pkg_init`,
P = the axiom's own top-level package: `etcdserver` for leaseTimeToLive/rangeStream, `etcdhttp` for NewPeerHandler_dist,
`etcdstart` for Serve_dist), then `srvUberOn_of_kit srv_uber_kit_on`. `srvUberOn s` sits only under `∃`s inside `∗`, at
the top-level `s`. Without the clock, neither the old nor the new `srvUberOn` is derivable from a proved fact, and the
axioms ask the same of such a caller, before and after.
- Scratch check (compiled at `f9fbe7d457`, then removed from the tree): `notes/coord03/uber-redundancy-check.lean` on this branch.
- Lean side: at lean `3383ddb99a`, `srvUberOn_of_kit` (`UberKit.lean:62`) and `srv_uber_kit_on` (`Results.lean:1905`,
  the same clock instances) are proved theorems of the same shape.
- Not changed here: none of the four statements carries the clock instances, though they stand for code calling
  `time.Now`. That predates (B) and is an M6 review item ("§13.7 axioms: clock instances").

## 5. `etc/tcb-collections/d6-a5-link.txt` (option (A), E #84 7541023855)

The criterion "no axiom mentions the link's names" is relaxed for the four §13.7 axioms only. The comment is updated, and
four lines are added:
```
mention EtcdServer.leaseTimeToLive.wp_proof latePub
mention EtcdServer.rangeStream.wp_proof latePub
mention etcd_dist.NewPeerHandler_dist.wp_proof latePub
mention etcd_dist.Serve_dist.wp_proof latePub
```
The `nomention` lines (`au_end_tie`, `au_restore_tie`, `envAus_tie`, `isServerCI`, …) are unchanged, so any other new reach
still fails. The graph agrees: the three `ReqNames`-only axioms reach neither `latePub` nor `applyThread`.

## 6. What the approver should scrutinize

1. **The premise is non-monotone (§4).** Accepting it means accepting "`srvUberOn` is a theorem from `isPkgInit apply`" as
   the argument, rather than "the premise only got stronger". Check `srvUberOn_of_kit` (`UberKit.lean:62`) and the 11 leaf
   axioms above.
2. **C4 is the substantive content.** Read `closeOk` and `csContractK` (`Chain.lean:879-897`). The close now carries an
   outcome fact on both arms. With `X := kvOutLT`, an auth-layer rejection must match the latest auth state (Finding 11).
   With `E.lg`, the outcome must be lease-exact at `T` (Finding 10).
3. **New ghost names in trusted text**: `SrvLate.γb/γlend/γu`, `bumpWit`, `unbumpWit`, `latePub`, `applyThread`, all under
   `∀ γA lw`. Item 5's collection change is the record of this.
4. **C5 `revokeClause`** drops `Post` and moves `Q` into the end update. It is in the antecedent and matches the proved
   `lessor.Revoke.spec` ((R-a)).
5. **Model defect, deferred** (ledger 2026-12-08): the capped layer's txn in `chainLog`. It is unreachable at the server's
   chain (`γk.ch0` has no capped layer).

## 7. Not determined

- The changed-definition list comes from line-range overlap with the diff's hunks. `.lake/tcb.prev.json` has no run at the
  baseline fingerprints, so `tcb-report` could not name them itself. A definition changed only through something outside
  its recorded range, such as a changed notation or instance that its text does not show, would be missed. One false
  positive is possible: `SrvLate`'s range covers the field docstrings.
- I checked polarity per top-level conjunct of each post through the graph, not by hand through every nested wand of
  `leaseTTLRow` or `http.handlerOk`.
- I did not measure whether `srv_uber_kit_on`'s axiom set changed since lean. The 11 are HEAD's.
- The ledger records no #84 comment ids for the round-2 P1 / Finding 4 closure rulings or for (α).
- Cluster-writers is on lean (`3383ddb99a`) and merged into HEAD, so this table is the one on merged text (E #84 7541023855's condition).
