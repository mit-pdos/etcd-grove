# K10: the store protocol of the distributed k8s theorem (K12)

K10's notes (agent K10-1 and after, for coordinator etcd-grove-03). Design: `/shared/tmp/k10/DESIGN-K10-0.md`
(K10-0, paper), Scope `/shared/tmp/k10/SCOPE.md`, K11's note `/shared/tmp/k10/DESIGN-K11-0.md`. User decision
2026-11-29: the revision bound T2 goes **R-a** (time receipts, no new trust). T1 (a `DeepEqual` clause) is with
coordinator-E/Upamanyu: not added here.

## K10-1 (2026-11-29)

### 1. Are time receipts global or per machine? **Global.** R-a's design stands.

Perennial pin `284d1037f6abcb252b27e7476cf1c0d98c8c9bb6` (`lake-manifest.json`):

- `Perennial/GooseLang/Lifting.lean:721-747`: `class GooseGlobalGS` holds `goose_receiptGS : ReceiptGS GF`
  (line 734); `class GooseLocalGS` (per node) holds `goose_threadGS : ThreadGS GF` (line 747) and no receipt state.
- `Perennial/GooseLang/Receipts.lean:61-67`: `ReceiptGS` is the token map `receiptTokName`, the counter
  `receiptLbName` and `receiptBound`. `⧗ n` (line 86) is `n` distinct tokens of that one map, each with a `⧖ (k+1)`;
  `receipt_lt` (line 262): `⧗ n ⊢ ⌜n < receiptBound⌝`.
- `Perennial/GooseLang/DistAdequacy.lean:96-99`: `globalInterp` (the part of the state interpretation shared by the
  nodes) holds `receiptFuel s`; `nodeInterp` (lines 91-93) holds `threadFuel t`, no receipt fuel.
- `DistAdequacy.lean:320-324` (`dist_soundness`, the core of every dist adequacy theorem): `receipt_init N` runs
  **once**, and the one `GooseGlobalGS` built from it is given to every node.
- `DistAdequacy.lean:34-36` (header): "Time receipts bound the steps of all nodes together (the step fuel is global);
  thread tokens are per node"; `DistLang.lean:38` the same; `bdistInit` (`DistAdequacy.lean:213-216`): one step fuel
  `N - 1` for the configuration. A crash keeps the step fuel (header, line 50).

So all machines' `⧗` come from one token map below one `receiptBound GF`: an invariant holding `⧗ (σ.rev − σ₀.rev)`
gets `σ.rev − σ₀.rev < receiptBound GF` whatever machines minted them; no `#machines ·` factor, no node-count premise.
The k8s dist statement (`Spec/.../examples/k8s/dist/TopLevelRobustness.lean:126`) is `Robust … (bound :=
etcd_dist.etcdSteps)` with `etcdSteps = 2^48` (`Proof/.../examples/etcd/dist/TopLevelDefs.lean:303`), so the proof gets
`receiptBound GF = 2^48`. To note for K12: the orchestrator's facts carry only `receiptBound GF ≤ 2^63`
(`DispatchDefs.lean:126`, `orchMachinePureK`); `store_contract` needs `≤ 2^48` (or `σ₀.rev + receiptBound GF ≤ 2^61`),
passed down from the top-level proof, which has the equality.

Minting: any Go step on any machine gives `⧗ 1` (`Golang/Theory/PostLifting.lean:379`, `wp_go_step_receipt`; this
repository's tactic `wp_take_receipt as Hr`, `Proof/ReceiptTactics.lean`).

### 2. The `k8s.casOk` change under R-a (NOT applied: for the user)

**Why.** Under R-a, `kvPfxInvP` (KVPfxHist) holds `⧗ (σ.rev − σ₀.rev)` and every write constructor
(`kvPfxP_au1HE`/`kvPfxP_au1H`/`kvPfxP_auRWH`) takes `⧗ 1`. The compactor's CAS update is built by K11's
`casOk_of_cinvD` from `kvPfxP_au1H`, inside `casOk`'s `□ ∀ ev rev, …`. `casOk` is persistent (the library's
`runCompactLoop` fires a round every interval until `Stop`, without limit), so its body cannot be paid from a stock
allocated at the start, and a persistent body cannot own an exclusive `⧗ 1`. The receipt must come from the round
itself: the library's `Compact` runs Go steps, each of which can mint one. So `casOk`'s body must accept a `⧗ 1`.
No amortization exists: compactors alone can win round after round (each win's `rev` is its previous round's header
revision, one CAS earlier), so the revision grows with time even with no other writer.

**Before** (`Proof/k8s_io/apiserver/pkg/storage/etcd3/CompactorDefs.lean:118-124` (docstring 118-120, def 121-124), K2 Draft 2, approved 2026-11-04):

```lean
/-- **The compactor's contract** (persistent; the caller's, see the file header): given `ev = 0` or
`Seen`, and a revision `rev` it may write (`revOk`), the round's transaction's atomic update at each
of the client's KVs `ks`, fired at most once, whose result gives `casPost`. -/
def casOk (ks : List KVNames) (γk : KVNames) (Seen : IProp GF)
    (recorded : w64 → IProp GF) : IProp GF :=
  iprop(□ ∀ (ev rev : w64), (⌜ev = W64 0⌝ ∨ Seen) -∗ revOk γk rev -∗
      [∧list] γ ∈ ks, kvOpAu1 γ (.txn (casTxn ev rev)) (casPost γk Seen recorded ev rev))
```

**After:**

```lean
/-- **The compactor's contract** (persistent; the caller's, see the file header): given `ev = 0` or
`Seen`, a revision `rev` it may write (`revOk`) and one time receipt (`⧗ 1`, the round's: a write's
revision is paid for by a step, so that the cluster's revision stays below the receipt bound), the
round's transaction's atomic update at each of the client's KVs `ks`, fired at most once, whose
result gives `casPost`. -/
def casOk (ks : List KVNames) (γk : KVNames) (Seen : IProp GF)
    (recorded : w64 → IProp GF) : IProp GF :=
  iprop(□ ∀ (ev rev : w64), (⌜ev = W64 0⌝ ∨ Seen) -∗ revOk γk rev -∗ ⧗ 1 -∗
      [∧list] γ ∈ ks, kvOpAu1 γ (.txn (casTxn ev rev)) (casPost γk Seen recorded ev rev))
```

(The file header's sentence "for a round's transaction, the caller's atomic update at each member" gains "given one
time receipt". The receipt comes before the `[∧list]`: the conjunction picks the one member that fires, which gets
it.)

**English.** Before: the caller promises, for every round whose expected version is `0` or whose key it has seen,
and every reached revision `rev`, an atomic update of the round's CAS at each member. After: the same, but the
compactor hands one time receipt per round. For the compactor (the library) the spec is *stronger* (it must pay one
receipt per `Compact`); for the caller it is *weaker* (it gets a receipt it may drop). Nothing else changes: `Seen`,
`recorded`, `casPost`, `revOk`, the at-most-once firing.

**Ledger entry to add first** (`notes/specs-only/ledger.md`):

> 2026-11-29 · `k8s.casOk` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/CompactorDefs.lean`) · **Defect:** on the
> shared cluster (K12, revision bound R-a), every write's update must pay one time receipt into `KVPfxHist`'s shared
> invariant; `casOk`'s persistent body gets none, and the library fires it once per round, without limit, so the
> caller cannot build it. · **Evidence:** K10-0 §5, K11-0 §4.4, K10-1 (`notes/k8s-dist-k10.md`). · **Proposed
> change:** `casOk`'s body takes `⧗ 1 -∗` after `revOk γk rev`; `Compact`'s proof mints it (`wp_take_receipt`). ·
> **Decision:** pending (user).

**Who uses it** (every Lean file naming `casOk`, k12a `a3f3f4aa3d`):

| file | use | effect of the change |
|---|---|---|
| `Proof/k8s_io/apiserver/pkg/storage/etcd3/CompactorDefs.lean` | the def, `casOk_persistent` (`□`, still `Persistent`) | the edit |
| `Spec/k8s_io/apiserver/pkg/storage/etcd3/Compact.lean:51` | `casOk K.kvs γk Seen recorded` in the pre | text unchanged; the spec gets stronger (the proof pays) |
| `Spec/.../etcd3/compactor__runCompactLoop.lean:48`, `NewCompactor.lean:49`, `StartCompactorPerEndpoint.lean:49` | passed through to `Compact` | text unchanged; proofs unchanged (they pass `casOk` along) |
| `Proof/k8s_io/apiserver/pkg/storage/etcd3/Compact.lean:177-179` | `iunfold casOk at Hcas'`, `Hcas' $$ %ev %rev Hev Hrev` | add `wp_take_receipt as Hr` before the `Txn` call (a pure step / resolution exists: `wp_auto`s at lines 76, 87, ...) and pass `Hr`: `Hcas' $$ %ev %rev Hev Hrev Hr` |
| `Proof/.../examples/k8s/compactor/Aus.lean:356-364` (`casOk_of_cinv`, in-process) | builds `casOk` from `cinv` | one more intro, dropped: `iintro !> %ev %rev #Hev #Hrev _` |
| `Proof/.../examples/k8s/compactor/apiserver.lean:61`, `Inv.lean:7`, `NewCompactor.lean:7` (proof) | `casOk_of_cinv` passed on; comments | unchanged |
| K11's `casOk_of_cinvD` (not written yet) | builds `casOk` from `KVPfxHist` | passes the `⧗ 1` to `kvPfxP_au1H` |

**No top-level statement reaches it.** No `TopLevelRobustness`/`TopLevelDefs` file names it, and
`etc/theorem-loc.py --no-go --list-tcb` of `k8s_robust_single_process` (in-process k8s, whose proof uses the compactor)
and of `k8s_robust_nocrash` (dist) lists no `casOk` (0 matches): it is a proof-internal contract, part of no
statement's TCB. No gate in `etc/` names it. The rebuild: CompactorDefs' cone (the compactor library's specs and
proofs, the in-process compactor example, `k8s/all`'s linking).

**Alternatives considered** (none avoids an approved statement under R-a):

- **(A) `⧗ 1 -∗` in `casOk`'s body** (above). Recommended: one premise, library proof pays with one tactic, the
  in-process caller drops it.
- **(B) a receipt in `Compact.spec`'s pre instead** (`runCompactLoop`'s proof mints it per round): it still has to
  reach the update built from `casOk`, so `casOk` changes as well; and `Compact.spec` (also K2-approved) changes too.
  Worse.
- **(C) the client law** `casCommit` of the dist `K8sEtcd` (the dist client's `Txn` runs Go steps and could mint):
  it receives the update `kvOpAu1 …` already built from `casOk`, which K11 cannot build without a receipt. It would
  need `kvOpAu1` itself to take a receipt from its firer: a change to the client-wide AU shape (every client spec).
  Much worse.
- **(D) amortize** (pay compactor wins from other writes, a debt in `cinvD`, a stock at the start): impossible, the
  compactors' own wins grow the revision without bound (see "Why"); no code of the caller runs per round (the clock is
  a fixed `RealClock`, `NewCompactor.spec`).
- **(E) a persistent receipt `⧖ (σ.rev − σ₀.rev)`** in the invariant: raising it at a commit needs a step at the
  firing, which is the remote server's (`Serve_dist`): R-b's territory (an axiom's meaning), which the user declined.
- **(F) R-b** (strengthen `Serve_dist`, redefine `kvRoom`): leaves `casOk` alone but adds trust; declined 2026-11-29.

### 3. Not started

The pure lemmas L1-L4 (DESIGN-K10-0 §1) were not started: step 2's before/after is a hard stop.

### Handoff

- Next: the user's decision on (A). Then K10-6 (R-a threading: `kvPfxInvP`'s `⧗`, the 11+4 call sites, Serve's
  receipt, the pending entry's `⧗ 1`) can apply (A) with its ledger entry, and K11-1 waits for it.
- The pure lemmas L1-L4 over `pMF` with `Rel P` (DESIGN-K10-0 §1.2) are independent of (A) and can start at once, in a
  new defs module under `Proof/.../examples/k8s/dist/`.

## K10-2 (2026-11-29)

### 1. `casOk` takes one time receipt (applied)

The user approved K10-1's option (A) on 2026-11-29 (via etcd-grove-03). Ledger entry first
(`notes/specs-only/ledger.md`, "2026-11-29 · `k8s.casOk`"), then commit `9cc8193cf8`:

- `CompactorDefs.lean`: `casOk`'s body `… -∗ revOk γk rev -∗ ⧗ 1 -∗ [∧list] …`, docstring and file header as drafted.
- `Compact.lean` (proof): `wp_take_receipt as Hr` replaces the `wp_auto` after the put slice literal (`ipersist Hsl2`):
  that `wp_auto` resolves every function and method of the transaction chain at once (`Version`, `Compare`, `Txn`,
  `If`/`Then`/`Else`, and `Commit` only after `Else` returns, as a `methods` value already), so the receipt is taken
  at the first of those resolutions and kept to `Hcas' $$ %ev %rev Hev Hrev Hr`. Imports `Proof.ReceiptTactics`.
- `Aus.lean` (`casOk_of_cinv`): `iintro !> %ev %rev #Hev #Hrev _`.
- No `Spec/` text changed; no `TopLevelRobustness`/`TopLevelDefs` file changed (`git diff 87618078d5 --stat`).

### 2. L1-L4 (`PendRel.lean`): written, NOT compiling, NOT committed

`Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/PendRel.lean` is left **untracked** in the worktree (the
coordinator's hard stop came before its fix). Content (defs tier, pure, no trusted text): `liftP P c`, `FRel P Sf Sl`
(DESIGN-K10-0 §1.2's `Rel`, with the `NoWrap` guard); L0 (`SSilent.lift`, `SReach.lift`, `PStep.lift`,
`SReach.noWrap_src`, `pstep_read_keep`, `isObs_of_write`), L1 (`fpost_lift`, `FRel.fpost`, `FRel.pSeqF_step`,
`FRel.pMF_step`), L2 (`fpost_read_sub`, `FRel.read_far`, `_step`), L3 (`fpost_land`, `FRel.land`, `_step`), L4
(`FRel.commitW`, `FRel.commitR`, `pstep_errR_all`, and `_step` forms with the premise `∃ c, Sf c ∧ NoWrap c`).
No lemma was found false; the errors (`etc/lean-check.py -a`, 2026-11-29) are all of three mechanical kinds:

- `cases h with | ok _ _ ho` etc.: the constructors' index arguments (`c`, `i`, ...) are not named in `cases`
  alternatives; name only the non-index fields (`| ok ho`, `| errW hw ho`, `| errR hw ho`, `| obs o hob ho`,
  `| apply i hi`, `| perm p hp`, `| foreign hw`).
- Inside `theorem FRel.xxx`, the bare `fpost` resolves to `FRel.fpost`: write `k8s_dist.fpost` (or rename the
  theorem `FRel.fpost` to `FRel.fpost_both`).
- `hs.lift P` with `hs : linkv.PStep …`: dot notation looks in `linkv.PStep`; call `PStep.lift P hs` (or rename
  to `pstep_lift`).

Next: fix those three, `-a` check, commit.

### 3. T1 option (ii) (drafted, not applied)

`/shared/tmp/k10/encstoreout-nodeepequal.patch` and its note `/shared/tmp/k10/encstoreout-nodeepequal.md`
(structural `rawEq` instead of `reflect.DeepEqual`; one deviation for review: a `StorageError`'s inner error
compared by message).

### Build and next

- Build of record for `9cc8193cf8` (casOk): fk-lean1, `fklean1-check.sh` on the 13 leaves of `etc/importers.py
  --leaves` over the three edited files (k8s `all.TopLevelRobustness`, `compactor.Results`, `etcd3.Results`, the
  apiserver `etcd3.Results`, k8s/dist's linking modules): `Build completed successfully (13020 jobs)`, exit 0,
  772 s (log `/shared/tmp/k10/k10-2-build1.log`).
- Next: (1) fix and commit `PendRel.lean` (§2); (2) T1 waits for Upamanyu (patch drafted, §3); (3) K10-6 (R-a
  threading) can now rely on `casOk`'s `⧗ 1`; K11's `casOk_of_cinvD` passes it to `kvPfxP_au1H`.

## K10-3 (2026-11-29)

1. `PendRel.lean` (L0-L4) fixed and committed: K10-2's three mechanical kinds; `FRel.fpost` renamed
   `FRel.fpost_both`, `PStep.lift` renamed `pstep_lift`. `etc/lean-check.py -a`: 0 errors.
2. DESIGN-K10-0 §3, `Do` over a service: new defs module `Net/Proof/.../lib/remote/DoSvc.lean` (`DoSvc extends RSvc`
   with `isWrite`, `isUnk`; `RBase.doSvc`; `doCodecOk S cd` = `wireOk S.toRSvc cd` ∗ `IsRead`/`Unknown`/`IsUnknown`
   triples; `codecOk_doCodecOk`). `Net/Spec/.../remote/Do.lean`: `Do.spec_svc` added (the DESIGN's statement, with
   `svcAddr S.toRSvc a`); `Do.spec`'s text unchanged (the file now imports `DoSvc`, which imports `Defs`).
   `Net/Proof/.../remote/Do.lean`: `Do.wp_proof_svc : Do.spec_svc` (the old proof lifted: `Fu` replaces `True` as the
   update with no result; a decoded output is classified by `IsUnknown`, `isUnk o` returning it as unknown with
   `Fu o`); `Do.wp_proof` (same callee arguments, so `Link.lean` unchanged) is the corollary at `RBase.doSvc`.
   All three files: `lean-check -a`, 0 errors, 0 warnings. Not yet built with `lake build` (importers of the Spec
   file: remote's `Link`/`Run`, counter, kvremote, etcd-dist rebuild): next agent, `etc/importers.py --leaves` over
   the three files, then `fklean1-check.sh`.
3. Not started: DESIGN §2's `PendD`. T1 still waits for Upamanyu.

## K10-4 (2026-11-29)

1. Build of record for K10-3 (`Do.spec_svc`, `DoSvc`, `PendRel`): `etc/importers.py --leaves` over the four files
   (12 lake targets: the dsverify net `TopLevelRobustness`es, counter, etcd-dist, kvremote, `PendRel`), fk-lean1,
   `lake build` exit 0 (17024 jobs, 187s; log `/shared/tmp/k10/k104-build1.log`). No fix needed.
   `etc/tier-check.py --check`: ok (207 known).
2. DESIGN §2 done: `Proof/.../k8s/dist/PendD.lean` (defs tier), `lean-check -a` 0 errors:
   - pure: `pendInsD` (+ insert/delete perms), `FRel.perm`, `runF_closed`, `PendDOk Sf Sl M nx` (rel `FRel (pendInsD M)`,
     live far config, fresh, writes), `PendDOk.init`, and one lemma per table row: `fire` (L1), `read_far` (L2),
     `land` (L3), `commitW` (L4a,c), `commitR` (L4b,c);
   - ghost: `pendDN` (`nroot.@"k8sdist_pend"`), `pendDE := drvED ∪ pendDN`, `lintestN_pendDE`, `pendDE_sub`,
     `pendDLib γl g0 S`, `pendDBody` (halves kept inside `kStateD`/`pendDLib`: an equivalent form of the
     design's), `pendCtxD`, `pendTokD`, `pendD_alloc`, `pendDLib_step`, `pendDBody_intro` (L2), `pendD_fire_commit`
     (L1), `pendD_fire_land` (L3), `pendD_commitW`, `pendD_commitR`.
   - Lean note: `⊢ A -∗ B -∗ |==> C` made `imod` of a `==∗` lemma fail ("is not a modality"); `A -∗ B ==∗ C` works.
3. Next: `storeSvc.upd` (DESIGN §2's sketch) and `pendD_choice` over these; T1 still waits for Upamanyu.

## K10-5 (2026-11-29)

1. DESIGN §2's `storeSvc.upd` and `pendD_choice`, in `PendD.lean` (commit d03fc5e454; `lean-check -a` 0 errors):
   `linAUD γl g0 x K` (lintest's update over `pendDLib`, mask `⊤ \ pendDE`, as `remote`'s `linAU`), `pendDE_subN`,
   `storeUpdD γ γl γp g0 factsOf srvOk i Φ` (`pendCtxD` and one of: no commit `⌜isWriteL i = false⌝ ∗ □ (∀ o,
   factsOf i o -∗ Φ o)`; landing `∃ n, pendTokD γp n i ∗ …`; commit `∃ K, ▷ linAUD … (boxIn i) K ∗ (∀ o_c o,
   srvOk i o_c o -∗ K o_c -∗ Φ o)`), `storeUpdD_read` (`pendCtxD ⊢ □ storeUpdD … i (factsOf i)` for a read), and
   `pendD_choice` (`Do.spec_svc`'s choice form; the known branch keeps `▷ linAUD` in the commit branch, `Φb o :=
   ∃ o_c, srvOk i o_c o ∗ K o_c`; the unknown branch spends the credit and commits now through `pendD_commitW`/`R`).
   Forms decided: the names are explicit parameters (the `onceVal` wrapper comes with the store's wire, which
   needs T1); `srvOk`/`factsOf` (Serve's post plus the wire's description; the persistent facts) and the
   known-branch premise `Pk bs o` are parameters; the unknown answer `ou` comes with its `decOp` facts as
   hypotheses (`hW`: a write's decodes to `(i, .err)`; `hR`: a read's to a step keeping every configuration),
   which the wire layer will discharge.
2. C1 finding (HARD STOP, not edited; no ledger entry yet): `RunStore` (`examples/k8s/dist/store.go`) does NOT
   filter: it sets `rawLost` when any answer lacks `RawOK` and then skips `RealCheck` entirely ("model only: a
   raw answer did not cross the wire"). So the gate is "all `RawOK`". But `RunStore.lean` ignores `rawLost`'s
   value (`k8sdistAtomN.@"rawLost"` holds plain ownership, "values unused by the proof"), and `distS.ioOk i o`
   cannot name `RawOK` (it is `StoreOut`'s, not in `(i, o)`). Making the gate work needs a ghost tracker: e.g.
   `distS g0 γr` with `ioOk := plain ∗ (k8setcd3S.ioOk i o ∨ rawSet γr)`, `rawSet γr` a persistent witness (a
   discarded `ghostMapElem γr 0 ()`), the `rawLost` invariant `∃ v M, ownBool v ∗ ghostMapAuth γr 1 M ∗ ⌜v =
   false → M = ∅⌝`, the three `RawOK = false` arms minting the witness at their `Store(true)`, and the `Load`'s
   `false` case refuting every witness to give `opsIoOk k8setcd3S` for `RealCheck` (`distS_opsIoOk_k8s` becomes
   conditional). Estimate ~0.5 session plus a `RunStore`/`RunStoreLinked` rebuild. Needs the coordinator's go.
3. Next: the coordinator's decision on C1 (the tracker above, with the ledger text amended to say so); then
   step (3), `storeDoOk`'s post from `PendD` + `Do.spec_svc` (needs the store's wire, T1).

## K10-6 (2026-11-29)

1. C1 decided by etcd-grove-03 (K10-5's tracker). Ledger entry `notes/specs-only/ledger.md` "2026-11-29 · `distS`"
   (commit 7ca1b2cf80, before the edit); DESIGN §6 amended (`/shared/tmp/k10/DESIGN-K10-0.md`, scratch).
2. Implemented in `RunStore.lean` (commit 8e0603a1e2; `lean-check -a` 0 errors): `rawSet γr` (`0 ↪[γr]□ 0`),
   `rawLostInv γr u` (`∃ v M, ownBool u v ∗ ghostMapAuth γr 1 M ∗ ⌜v = false → M = ∅⌝ ∗ (⌜M = ∅⌝ ∨ rawSet γr)`;
   the last conjunct, a form decided, lets a second `Store(true)` hand out the witness again), `rawSet_mint`,
   `rawSet_refute`, `wp_Bool_Store_raw` (post `rawSet γr`), `wp_Bool_Load_raw` (pre `R ∨ rawSet γr`, `R`
   persistent; post `⌜v = false⌝ -∗ R`), `distPlain` (`k8setcd3S`'s pure part) with `distPlain_of`; `distS g0 γr`'s
   `ioOk := distPlain ∗ (k8setcd3S.ioOk ∨ rawSet γr) ∗ ⌜…⌝`; `distS_opsIoOk_k8s` now gives `opsIoOk k8setcd3S ∨
   rawSet γr`. The three `RawOK = false` arms take the right disjunct with the minted witness, the `true` arms the left.
   The old `wp_Bool_Store_inv`/`wp_Bool_Load_inv` (unused) removed. `RunStore.wp_proof`'s signature, `RunStore.spec`,
   `storeDoOk` unchanged; `RunStoreLinked` untouched (it is the only leaf above `RunStore`).
3. Build of record (fk-lean1, `fklean1-check.sh`, at 8e0603a1e2): `RunStoreLinked` (the only leaf above `RunStore`;
   no TopLevel/Results imports it yet), "Build completed successfully (12575 jobs)", log `/shared/tmp/k10/k10-6-build.log`.
   No statement text outside `RunStore.lean` changed (`git diff --stat e1caa8581d`: RunStore.lean, ledger.md, this file).
4. **K10 paused for T1: next is `storeDoOk`'s post via the store's wire** (DESIGN §3/§6 step 3: the raw half becomes
   `⌜so.RawOK' = false⌝ ∨ k8setcd3S.ioOk …`; `RunStore`'s `RawOK = false` arms then get `distPlain` from the new
   post instead of `distPlain_of Hio3`, nothing else).

## K10-7 (2026-11-29): T1's first question, which Raw shapes fail to round-trip

Test `examples/k8s/dist/rawshapes_test.go` (`go test -run TestRawShapes -v ./` in `examples/k8s/dist`, ~20s; log of
record `/shared/tmp/k10/k10-7-rawshapes.log`): `TestRawShapesReal` drives the real store (one member, Gen's traffic
through `k8s.Serve`, modes plain and compacting, plus a watch phase concurrent with writers, plus every sampled input
again over a closed client) and fails if a shape that `FailureFree` lets through to Kubernetes' checker does not
round-trip (`DeepEqual` of the decoded Raw) or has `RawOK` false; `TestRawShapesConstructed` pins the verdict of 34
constructed shapes the traffic does not reach.

Answer: **no shape that reaches the checker fails today; the guard is defensive for the checked runs.** Every real
answer with `Err != EOther` (and every non-failed watch) round-trips: `*Obj`, `*ObjList` (empty/non-empty items,
remaining count, continue), `*StorageError` codes 1/2/4 (inner `errors.New`), `errDeleteRejected`/`errUpdateRejected`,
`*StatusError` TooLargeResourceVersion and ResourceExpired, watch events Added/Modified/Deleted/Bookmark of `*Obj` and
Error of `*metav1.Status` (Expired). The only real answers with `RawOK = false` are the client's own errors
(`*status.Error` code Canceled over a closed client; in a partition context/grpc/rpctypes errors): all `errOut` →
`EOther`, so `FailureFree` already skips the checker before `rawLost` is read. Not carried, unreachable in the
workload: `storage.InternalError` (value type, unexported inner; transform/decode failures), `NewCorruptObjError` with
a non-`errors.New` inner, `storage.InvalidError`, `ErrResourceVersionSetOnCreate`, `fmt.Errorf`s, foreign objects
(`timedWatchEvent` needs `RecordTimestamps`). `EncStoreOut` panics on a typed-nil `*StorageError` (`encErr`) and on a
typed-nil `*StatusError`/`*metav1.Status` (`compacted`); never returned.

## K10-8 (2026-11-29): T1 applied (RawOK, the self-check and the skip deleted)

Upamanyu's decision via coordinator-E (#50, 19:23Z); ledger "2026-11-29 · T1" (commit d8265afc09) supersedes K10-6's
`distS` entry.

1. Go (commit 78c8ef7141): `StoreOut.RawOK`, `EncStoreOut`'s re-decode (and `reflect`), `RunStore`'s `rawLost` and
   its "model only: a raw answer did not cross the wire" skip deleted. The encoder carries typed-nil `*Obj`,
   `*ObjList`, `*metav1.Status`, `*StorageError`, `*StatusError` exactly (tags `rawNil*`; `compacted` returns false on
   the typed-nil errors, which `IsResourceExpired` would dereference). Every error it does not carry (the client's own,
   `storage.InternalError`, a `NewCorruptObjError` with an inner error, anything else) goes as `rawOther`, decoded as
   `errOtherWire()` (a fresh `errors.New`); an object of another type as `rawOther`, decoded as nil. Each such error is
   the driver's `EOther` (`errOut`), whose `k8setcd3S.ioOk` raw half is already `plainOut y = otherL` (no claim on
   `Raw`), and `FailureFree` keeps it from Kubernetes' checker. A `StorageError`'s inner error is carried (as
   `errors.New` of its message) unless its code is `ErrCodeCorruptObj`: every other constructor sets an
   `errors.New` inner or none. Tests: `TestRawShapes*` kept (no `RawOK`; constructed verdicts: typed-nil cases now
   round-trip, CorruptObj with an `errors.New` inner now does not (EOther); each non-carried error checked to decode
   as `errOtherWire` and to be the driver's EOther, `driverEOther`); `TestStoreCodec` covers the new cases;
   `TestNonVacuity`'s (K12-NV's) first log column is now the round trip itself. `go vet`, `go test ./` pass (logs
   `/shared/tmp/k10/k10-8/{tests,pkgtests}.log`).
2. Lean (commit c80fd9995b): `etc/goose.py --project k8s-dist` (on fk-lean1, Perennial 284d1037f), `etc/gen-init.py`
   and `etc/gen-specs-pkginit.py` (the package imports `errors` instead of `reflect`). `RunStore.lean`: K10-6's
   tracker removed; `distS`, `distS_opsIoOk_pure`, `distS_opsIoOk_k8s` back to their K8-48 text; no RawOK split.
   `RunStore.spec`, `storeDoOk`, every exported or trusted text unchanged. No codec proofs exist yet, so the
   "other error" ↔ `EOther` tie has no Lean obligation beyond `k8setcd3S.ioOk`'s `otherL` disjunct (for K10 step 3).
3. Build of record (fk-lean1, `fklean1-check.sh`, at c80fd9995b): the 18 leaves of `etc/importers.py --leaves --git
   78c8ef7141` (`RunStoreLinked`, `k8s.dist.{InitLinked,PkgTable,TopLevelWitness,MainDeployment,...}`,
   `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, the SpecPlan PkgInit), "Build completed successfully (13284
   jobs)", no `sorryAx`, log `/shared/tmp/k10/k10-8/build.log`. `etc/goose.py --check --project k8s-dist` up to date;
   `etc/gen-specs-pkginit.py --check` clean after regeneration; `etc/tier-check.py --check` ok. (`etc/bounds-check.py
   --check` fails on `examples/etcd/dist/client` spec-thread 2 vs 0, files this branch's K10-8 does not touch.)
4. Next: K10 step 3 (`storeDoOk`'s post via the store's wire), now without a raw disjunct.

## K10-9 (2026-11-29): K10 step 3, the chain to `storeDoOk`'s post; HARD STOP (a design step false in Lean)

### The chain (DESIGN-K10-0 §2-§3 after D2)

For `a`, `x` with `addrsL[x.Client] = a`, `storeDoOk`'s atomic triple at `E = drvED ∪ pendDN` is `Do a (mkOk Input #x)
StoreCodec() StoreAttempt` under:

1. `Do.spec_svc` (exists, K10-3) at `S := storeSvc γo : DoSvc Input SOut` (new, K10-7's), `i := x`, `Fu := factsOf x`.
   Its premises: `isPkgInit remote`, `mapCtx`, `svcAddr` (K10-7's `sN`), `budUnits = True` (`mapCtx_alloc ⊤ []`),
   `ivAt (mkOk Input #x) x` (`storeSvc.ivAt x i := ⌜x = mkOk Input #i⌝`), a read's `□ upd` (`storeUpdD_read`, exists),
   the choice (`pendD_choice`, exists, fed lintest's AU as `linAUD` and `£ 1`), and **`doCodecOk storeSvc
   StoreCodec()`** (new: `storeCodec_ok`, below). `threadTok` is framed around `Do`.
2. `SOut` (new): the 18 plain fields of `Output` (no `Raw`, D2) and `compacted`; `encOut o` = `encOutput`'s bytes.
3. The codec (new, one `Spec`/`Proof` pair per Go function, kvremote's `EncInput`/`DecOutput` as template, mechanical):
   `encObj`, `decObj`, `EncInput`, `DecInput`, `encOutput`, `DecOutput` (over `enc`'s specs; byte functions
   `inputBytesK`, `objBytes`, `outBytes` with their injectivity from `enc`'s `*_append_inj`); `EncStoreOut` and
   `compacted` (server half, K10-7's `storeOp_svcOp` side: `compacted`'s triple is the server form of `ovAt`'s premise
   or a real spec over `IsResourceExpired.spec`); the closures `IsRead` (`isWrite.spec`, exists), `Unknown`,
   `IsUnknown`.
4. The post (new: `storeDo_post_known`, `storeDo_post_unk`): known, `ovRcv v o` (client form: `v = mkOk StoreOut #so`,
   `so`'s plain fields and `Compacted` are `o`'s) and `Φb o = ∃ o_c, srvOk x o_c o ∗ K o_c`: the step equality
   transfers by `o`'s plain fields; `storeIoOk g0 x so.Out'` from `srvOk`'s `k8setcd3S.ioOk` by `storeIoOk_of_k8s`
   (exists; `storeIoOk` reads only `x` and `y.Err'`); `OutRevsBelow`, the 200 cap, the `Compacted` provenance,
   `cachedObjOk` from `srvOk` (K10-4's strengthened `Serve` post: still parameters `srvOk`/`factsOf` of
   `storeUpdD`). Unknown: `Ψ := K (unkOut x)` committed by `pendD_choice`; `Unknown`'s values (`Err = EOther` or
   `WFailed`, `Compacted = false`) satisfy every fact; a decoded `IsUnknown` answer gets them from `Fu = factsOf x`.

### HARD STOP: `doCodecOk storeSvc StoreCodec()` (and `wireOk storeSvc StoreCodec()`) is unprovable

The store's wire is asymmetric (the far side encodes a `k8s.Output`, the client decodes a `StoreOut`), but
`RSvc`/`wireOk` have ONE `ovAt` for both the value `EncOut` takes and the value `DecOut` returns, and ONE `unkAns` for
both a non-output the far side may answer (encoded by `EncOut`) and `Unknown(in)`'s value:

- `wireOk`'s `EncOut` clause `∀ v o, {{ ovAt v o }} EncOut v` and its `DecOut` clause `{{ b ↦* encOut o }} DecOut b
  {{ ok → ovAt x o }}`: `DecOut` returns a `StoreOut`, so `ovAt` must hold of a `StoreOut`, and then `EncOut`
  (`EncStoreOut(out.(k8s.Output))`) panics on it.
- `doCodecOk`'s `Unknown` clause gives `unkAns i v` of a `StoreOut`, and `wireOk`'s `∀ i v, unkAns i v → {{ True }}
  EncOut v` then panics too; `doCodecOk`'s `IsUnknown` clause on every `ovAt v o` panics on the server form
  (`out.(StoreOut)` of a `k8s.Output`).

`Do` itself never calls `EncOut`/`DecIn`, and `Serve` never encodes `Unknown`'s value nor calls `IsUnknown`: only the
statements conflate the two sides. Proposed fix (Net/ only, no trust; kvremote, counter, etcd-dist, K11's compactor
unchanged in meaning):
- `RWire` gains `ovRcv : GoInterface → O → IProp GF := ovAt` (persistent; default for every existing instance): what
  `DecOut` returns. `wireOk`'s `DecOut` clause concludes `S.ovRcv x o`; `Report.spec`'s post `S.ovAt v o` becomes
  `S.ovRcv v o` (equal by default for every caller).
- `DoSvc` gains `unkOut : I → GoInterface → Prop` (`Unknown`'s values) with `unkAns_out : ∀ i v, unkAns i v → unkOut i
  v`; `RBase.doSvc` sets `unkOut := unkAns`. `doCodecOk`'s `Unknown`/`IsUnknown` clauses use `unkOut` and `ovRcv`.
- `Do.spec_svc`'s post: `(∃ o, S.ovRcv v o ∗ ⌜S.isUnk o = false⌝ ∗ Φ o) ∨ (Ψ ∗ (⌜S.unkOut i v⌝ ∨ ∃ o, S.ovRcv v o ∗
  ⌜S.isUnk o = true⌝ ∗ Fu o))` (was `ovAt`/`unkAns`). `Do.spec` (RBase) text unchanged.
- The store then sets `unkAns := False` (`k8s.Serve` always answers an `Output`), `ovAt` = the server form
  (`Output` with plain fields `o`'s and `compacted`'s result `o.compacted`), `ovRcv` = the client form.
Estimate: ~0.5 session (Defs/DoSvc/Do/Report/serveConn proofs; builds of remote's importers).

## K10-10 (2026-11-29): K10-9's fix applied (decided by etcd-grove-03); the store's wire started

### Spec texts, before / after (Net/ and etcd-dist's `reportAll`; `Do.spec` (RBase) unchanged)

- `RWire` (Defs.lean): new fields `ovRcv : GoInterface → O → IProp GF := ovAt` and
  `ovRcv_persistent : ∀ v o, Persistent (ovRcv v o) := by intros; infer_instance` (instance `RWire.ovRcv_pers`).
- `wireOk`'s `DecOut` clause: before `{{ b ↦*{dq} S.encOut o }} DecOut b {{ x ok, ⌜ok = true⌝ -∗ S.ovAt x o }}`;
  after `... -∗ S.ovRcv x o }}`.
- `DoSvc` (DoSvc.lean): new fields `unkOut : I → GoInterface → Prop := unkAns` and
  `unkAns_out : ∀ i v, unkAns i v → unkOut i v := by intros; assumption`; `RBase.doSvc` sets `unkOut := unkAns`.
- `doCodecOk`: `Unknown`'s post before `⌜S.unkAns i v⌝`, after `⌜S.unkOut i v⌝`; `IsUnknown` of an output before
  `{{ S.ovAt v o }}`, after `{{ S.ovRcv v o }}`; `IsUnknown` of an unknown answer before `⌜S.unkAns i v⌝ -∗`, after
  `⌜S.unkOut i v⌝ -∗`.
- `Do.spec_svc`'s post: before `(∃ o, S.ovAt v o ∗ ⌜S.isUnk o = false⌝ ∗ Φ o) ∨ (Ψ ∗ (⌜S.unkAns i v⌝ ∨ ∃ o, S.ovAt v o
  ∗ ⌜S.isUnk o = true⌝ ∗ Fu o))`; after the same with `S.ovRcv` for both `S.ovAt` and `S.unkOut i v` for `S.unkAns i v`.
- `Report.spec`'s post: before `⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗ ((∃ o, S.ovAt v o ∗ Φ o) ∨ ⌜S.unkAns i v⌝))`; after
  `S.ovRcv` for `S.ovAt`.
- `reportAll.spec` (etcd-dist client, generic over `S : RSvc`, mirrors `Report`): post before `(∃ o, S.ovAt v o ∗ Φ c
  o)`, after `(∃ o, S.ovRcv v o ∗ Φ c o)` (and its proof's loop invariant, line 49). Mechanical: every instance
  (`writerSvc`, the principal report) has the default `ovRcv = ovAt`; its callers built unchanged.

Proof changes: `Do.lean` (a decoded `unkAns` answer goes to `unkOut` by `S.unkAns_out`), `RBase.doSvc`'s literal.

### The store's wire (step 2, started)

`Proof/.../k8s/dist/StoreWire.lean` (checks with `-a`; imported by nothing yet): `objBytes`, `inBytes`, `SOut` (18 plain fields +
`Compacted`, `Pos.Countable`), `SOut.bytes`, `SOut.ofOut`, `Input.countable`, `cap63`, `SOut.isUnk`, `unkSO`,
`storeSvc upd` (`ovAt`: a `k8s.Output` `y` with `SOut.ofOut y o.Compacted = o` and `{{ True }} compacted y.Raw
{{ RET o.Compacted }}`; `ovRcv`: a decoded `StoreOut` with `SOut.ofOut so.Out so.Compacted = o`; `unkAns := False`;
`unkOut i v := v = mkOk StoreOut #(unkSO i)`). `upd` is a parameter: the codec's proofs do not read it.

### Handoff K10-10 (START HERE)

1. Next: the codec's Spec/Proof pairs on kvremote's template (`Proof/.../etcd/dist/kvremote/{EncOutput,DecOutput,
   EncInput,DecInput,encKV,decKV}.lean`): `encObj`/`decObj` (`objBytes`), `EncInput`/`DecInput` (`inBytes`),
   `encOutput`/`DecOutput` (`SOut.bytes (SOut.ofOut so.Out' so.Compacted')`); then `StoreCodec`'s
   `doCodecOk (storeSvc upd) StoreCodec()` (EncOut: `EncStoreOut` calls `compacted`, whose triple `ovAt` carries;
   DecOut: `cap63` bytes, `[]` refused since `SOut.bytes` is nonempty; injectivity from enc's `*_append_inj`).
   `/shared/tmp/k10/gen.py` generates the byte definitions (field lists in Go order); reuse it for the proofs.
2. Then `storeDo_post_known`/`storeDo_post_unk` (K10-9's chain, item 4) at `storeSvc (storeUpdD ...)`.

## K10-11 (2026-11-29): the store codec proved (`doCodecOk (storeSvc upd) StoreCodec()`)

Spec/Proof pairs (k8s/dist unless noted; one per Go function, on kvremote's template, generated by
`/shared/tmp/k10/gen_codec.py` and `gen_codec2.py`): `encObj`, `decObj` (`objBytes`), `EncInput`, `DecInput`
(`inBytes`), `encOutput`, `DecOutput` (`SOut.bytes (SOut.ofOut so.Out' so.Compacted')`), `EncStoreOut` (pre: the
triple `{{ True }} compacted y.Raw {{ RET #c }}` that `storeSvc`'s `ovAt` carries; post the bytes of
`SOut.ofOut y c`), `k8s_etcd3.IsWrite` (export.go; `isWriteL`), and `StoreCodec` (post `doCodecOk (storeSvc upd)
cd`, binders `[dist.Assumptions] [RemoteGS]`, variable `[HasExt netExt]`). `StoreWire` gained the bytes'
injectivity (`*_append_inj`, `inBytes_inj`, `SOut.bytes_inj`, `*_ne_nil`) and `inBytes_cap_dec`/`SOut.bytes_cap_dec`.

Forms decided: `EncStoreOut`'s premise is a triple of `compacted` (as `ovAt`); `IsWrite.spec` new in etcd3 (the codec
calls the export, which had no spec); nothing in a Link yet (k8s/dist's linking of these proofs is for the chain).

Proof notes (32-field records): `simp only [inBytes, ...]` (the definition as a simp lemma) and `omega` over the
long length sums time out at a whole-declaration `whnf` (200000 heartbeats, not raised by `set_option`): unfold
first (`unfold inBytes; simp only [List.append_assoc]`), state the encoder's left-nested bytes as `rfl`
(`EncInput`), and carry the length bound by `len_suffix`.

### Handoff K10-11 (START HERE)

1. Done: the codec (commits 5e67a324fe, dd5526fbe1); build of record: see the K10-11 report.
2. Next: `storeDo_post_known`/`storeDo_post_unk` (K10-9's chain, item 4) at `storeSvc (storeUpdD ...)`, then
   `Do.spec_svc` applied in `storeDoOk` with `StoreCodec.spec`'s `doCodecOk`; the codec's specs go to k8s/dist's
   linking (whatever module links `storeDoOk`) as callees.

## K10-12 (2026-11-30): `Do`'s post gives `storeDoOk`'s (chain item 4); HARD STOP (no later credit for the choice)

`Proof/.../k8s/dist/StoreDo.lean` (defs tier, checks with `-a`; commit a24512ff7f):
- `ansPost c g0 x oc y cp`: `storeDoOk`'s post facts of an answer `y` (flag `cp`) committed at `oc`; `soFacts c g0 x oc o`:
  some Go output with the model answer `o` has them; `srvAnsOk c g0 x oc o`: the server side's form (a Go output `y`,
  `oc = boxOut y`, `o`'s plain fields, `k8setcd3S`'s `ioOk`, the other four facts).
- `ansPost_plain` (facts move by equal plain values; the step by `decOp_box`/`step_plain`), `soFacts_out`,
  `srvAnsOk_soFacts` (`storeIoOk` by `storeIoOk_of_k8s`), `unkSO_post` (`Unknown(in)`'s output has every fact, from
  `GenInA`/`FloorOk`), `unkSO_choiceW`/`unkSO_choiceR` (`pendD_choice`'s side conditions at `ouOf x =
  boxOut (unkSO x).Out'`).
- `storeDo_post_known`: `srvAnsOk c g0 x oc o ∗ (storeSvc upd).ovRcv v o ⊢ ∃ so, ⌜v = mkOk so⌝ ∗ ansPost c g0 x oc
  so.Out' so.Compacted'`; `storeDo_post_unk` (hypothesis `Hunk`): `Do`'s unknown disjunct ⊢ the same at `ouOf x`.

Server-side hypotheses left (named, for the chain's final theorem; K10-4's stronger `Serve` post):
- `Hsrv : ∀ x oc o, srvOk x oc o ⊢ srvAnsOk c g0 x oc o` (trivial if `storeUpdD`'s `srvOk := srvAnsOk c g0`);
- `Hunk : ∀ x o, factsOf x o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c g0 x (ouOf x) o` (a decoded `IsUnknown` answer is
  step-equal to `Unknown(in)`'s: an `EOther` error, or a failed watch with `Err ≠ EOther`);
- and `Do.spec_svc`'s resource premises: `isPkgInit remote`, `mapCtx (I := Input)`, `svcAddr (storeSvc (storeUpdD …)) a`
  for each `a ∈ addrsL`, `ρ.bud a = none` (`budUnits_none`), `pendCtxD γ γl γp g0`, `doCodecOk` from `StoreCodec.spec`.

### HARD STOP: `storeDoOk` from `Do.spec_svc` needs a later credit neither gives

`pendD_choice` needs `£ 1` to strip the `▷` of lintest's update (`storeDoOk`'s atomic triple: `▷ |={⊤∖E,∅}=> …`) when
no answer will come (it commits at the choice). `storeDoOk`'s triple is stated on `Do`'s application itself, so no
step precedes `Do.spec_svc`'s choice, and `Do.spec_svc`'s choice `∀ known bs, |={⊤}=> …` gets no credit (DESIGN-K10-0
§2 assumed "plus a credit"). Fixes (one text change, either):
- (B, recommended; Net/ only) `Do.spec_svc`'s choice premise: before `(∀ (known : Bool) (bs : List w8), |={⊤}=> if
  known then … else (Ψ ∗ S.upd i Fu))`, after `(∀ (known : Bool) (bs : List w8), £ 1 -∗ |={⊤}=> if known then … else
  (Ψ ∗ S.upd i Fu))`. `Do.lean`: the `wp_auto` before the prophecies becomes `wp_auto_lc 1` and the credit goes to
  `imod Hch`; `Do.wp_proof` (RBase) drops it. `Do.spec`, kvremote, counter, etcd-dist unchanged.
- (A) `storeDoOk`'s pre: before `⌜GenInA x ∧ FloorOk g0.st.rv x⌝ ∗ cachedIn c x ∗ threadTok`, after the same `∗ £ 1`
  (RunStore's apply closure takes it by `wp_auto_lc 1`); changes the exported `RunStore.spec` premise.

### Handoff K10-12 (START HERE)

1. Done: `StoreDo.lean` (above). Waiting for the coordinator's choice of fix (B) or (A).
2. Next, after it: the chain's final theorem in `StoreDo.lean` (or a module beside it): `storeDoOk c g0 (pendDLib γl g0)
   pendDE addrsL cd` from `wp_Do : Do.spec_svc`, the hypotheses above: `iintro`, `pendD_choice` with `K o_c := ∀ v,
   Post o_c v -∗ Φ' #v` (the AU is `▷ linAUD` by unfolding), `Pk bs o := encOut o = bs ∧ isUnk o = false`,
   `ou := ouOf x`; `wp_apply wp_Do (storeSvc U) a _ x (fun o => ∃ oc, srvOk x oc o ∗ K oc) (K (ouOf x)) (factsOf x)`;
   the read's `□ upd` by `storeUpdD_read`; posts by `storeDo_post_known`/`storeDo_post_unk`, framing `threadTok`.
   Then a `StoreCodec()` corollary (`doCodecOk` from `StoreCodec.spec`).

## K10-13 (2026-11-30): fix (B) and `storeDoOk` from `Do` (K10-9's chain closed)

Fix (B), decided by etcd-grove-03 (not (A): `storeDoOk`'s and `RunStore.spec`'s texts unchanged). `Do.spec_svc`'s choice
premise (`Net/Spec/.../lib/remote/Do.lean`):
- before: `(∀ (known : Bool) (bs : List w8), |={⊤}=> if known then (∃ Φb, S.upd i Φb ∗ (∀ o, ⌜S.encOut o = bs ∧
  S.isUnk o = false⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗ Φ o)) else (Ψ ∗ S.upd i Fu))`;
- after: `(∀ (known : Bool) (bs : List w8), £ 1 -∗ |={⊤}=> if known then … else (Ψ ∗ S.upd i Fu))` (the rest unchanged).

`Do.lean`: `wp_auto_lc 1` before the two `NewProph` calls, its `Hlc1` passed to `imod Hch`; `Do.wp_proof` (the `RBase`
instance) drops the credit (`iintro %known %bs -`). `Do.spec`'s text unchanged. Built on fk-lean1 (commit 823a7b3b62,
`lake build` of `etc/importers.py --leaves` of both Do files plus `StoreDo`, exit 0): remote's `Link`, `counter`'s
`Linked`/`TopLevelRobustness`, etcd-dist's and kvremote's `TopLevelRobustness`, the nine dsverify net kits'
`TopLevelRobustness`.

`Proof/.../k8s/dist/StoreDoOk.lean` (defs tier; checks with `-a`):
- `storeDoPost c g0 x oc v` (`storeDoOk`'s post, by definition), `storeDoPost_intro` (from `storeDo_post_*`'s form and
  `threadTok`);
- `storeDoOk_of_Do (wp_Do : Do.spec_svc) c g0 γ γl γp addrsL cd factsOf srvOk Hsrv Hunk Hbud : ⊢ isPkgInit remote -∗
  mapCtx (I := Input) -∗ ([∗list] a ∈ addrsL, svcAddr (storeSvc (storeUpdD γ γl γp g0 factsOf srvOk)).toRSvc a) -∗
  pendCtxD γ γl γp g0 -∗ doCodecOk (storeSvc (storeUpdD …)) cd -∗ storeDoOk c g0 (pendDLib γl g0) pendDE addrsL cd`, with
  `Hsrv : ∀ x oc o, srvOk x oc o ⊢ srvAnsOk c g0 x oc o`, `Hunk : ∀ x o, factsOf x o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c
  g0 x (ouOf x) o`, `Hbud : ∀ a ∈ addrsL, ρ.bud a = none`. Proof: `pendD_choice` with `K oc := ∀ v, storeDoPost c g0 x oc v
  -∗ Φ' #v` and the choice's credit; the read's `□ upd` by `storeUpdD_read`; posts by `storeDo_post_known`/`_unk`.
- `storeDoOk_of_StoreCodec [k8s.dist.Assumptions] (wp_Do) (wp_StoreCodec : StoreCodec.spec) … : {{ isPkgInit k8s.dist ∗
  isPkgInit remote ∗ mapCtx ∗ [∗list] svcAddr … ∗ pendCtxD γ γl γp g0 }} StoreCodec #() {{ cd, RET #cd; storeDoOk c g0
  (pendDLib γl g0) pendDE addrsL cd }}`.

Forms decided: the final theorem in a module of its own (`StoreDoOk.lean`, beside `StoreDo.lean`: it imports `Do`'s and
`StoreCodec`'s specs); its resources as wands (all persistent); `Hbud` pure (`budUnits_none`).

### Handoff K10-13 (START HERE)

1. Done: fix (B) (823a7b3b62), `storeDoOk_of_Do` and `storeDoOk_of_StoreCodec` (`StoreDoOk.lean`). Nothing links them yet.
2. Next: discharge the named hypotheses where the deployment is assembled: `Hsrv`/`Hunk` from the server side (K10-4's
   stronger `Serve` post; `Hsrv` is trivial if `srvOk := srvAnsOk c g0`), `Hbud` (the store addresses' budgets unlimited),
   `svcAddr` of each store address at `storeSvc (storeUpdD …)` (the store nodes' `Serve`), `pendCtxD` (`pendD_alloc`),
   `mapCtx`; then feed `storeDoOk` to `RunStore.spec` (`DispatchDefs`' `storeDoOk c (seedSharedL r1 r2) libState E addrsL
   cd`: `libState := pendDLib γl g0`, `E := pendDE`) in k8s/dist's linking module.

## K10-14 (2026-11-30): K10-4 planned, `Serve`'s new post written; no Lean yet (prerequisite R-a not threaded)

### Who uses `k8s_etcd3.Serve.spec` (checked before any edit)

Only `Proof/.../k8s/etcd3/Link.lean`'s `wp_Serve` (= `Serve.wp_proof wp_callD wp_runWatchD`); nothing applies it yet (the
dist store node will, through `storeOp_svcOp`). The single-process `k8s_robust_single_process` uses `Apply.spec` and
`etcdstart`'s `wp_Serve` (the `wp_Serve srv clientAddr …` in `etcd3/Main.lean`, `startCluster.lean`, `compactor/`), never
`k8s_etcd3.Serve.spec`. So the strengthening below breaks no caller. **Premises: unchanged** (none added).

### The new post (exact text; the premises and the precondition unchanged)

    <<{ ∃∃ S' o, k8s_dist.kStateD γ g0 S' ∗
          ⌜(k8s_dist.pMF g0 decOp).step S (boxIn x, o) = some S' ∧ ∃ cf, S' cf ∧ k8s_dist.NoWrap cf⌝ }>>
    {{ (y : Output), RET #y;
        ⌜∀ s, (k8s_dist.pMF g0 decOp).step s (boxIn x, boxOut y) = (k8s_dist.pMF g0 decOp).step s (boxIn x, o)⌝ ∗
        (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ∗
        ⌜OutRevsBelow storeRevBound x y⌝ ∗
        ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
        rawCompOk x y.Raw' ∗
        (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ∗
        threadTok }}

with a new defs-tier predicate (the Raw-shape fact, DESIGN §4, only as much as `compacted` needs):

    def rawCompOk (x : Input) (r : k8s.Raw) : IProp GF :=
      iprop((⌜r.Err' = interface.nil⌝ ∨ apiErrOk r.Err') ∗
        □ ∀ st cs, apiErrAt r.Err' (.status st cs) -∗ ⌜st.Reason' = go!"Expired" →
          pastReadPubL x = true ∨ pinnedReadL x = true⌝)

(`storeRevBound` (2^61) must be reachable from the Spec file: move its definition into a defs module below `CallD` if
it is not.) The post then gives `srvAnsOk c g0 x (boxOut y) o` for `o := SOut.ofOut y b` with `b` what `compacted
y.Raw'` returns: needs a new `compacted.spec` (k8s/dist, `storecodec.go:36`: typed-nil switch, then
`IsResourceExpired.spec`), stated over `rawCompOk`: `{{ rawCompOk x r }} compacted #r {{ b, RET #b; ⌜b = true →
pastReadPubL x ∨ pinnedReadL x⌝ ∗ {{True}} compacted #r {{RET #b; True}} }}` (the second conjunct, deterministic, is
what `storeSvc.ovAt` asks).

### Where each fact comes from (the plan)

1. **`NoWrap` in the atomic post (L4(c)).** Every firing goes through `StoreFire.linUD_commit` (7 call sites:
   StoreFire 277/418/462, StoreRead 232/383, StoreRW 133, StoreWatch 357); each has the new `KOkD … S' …` (`Hok'`) at
   hand, so `hnw := (Hok'.cfg).elim fun cf ⟨hS, hrel, _⟩ => ⟨cf, hS, nowrap_of_krelH hrel⟩`. Edit: `linUD`'s commit
   conjunct `⌜step … = some S' ∧ ∃ cf, S' cf ∧ NoWrap cf⌝`, `linUD_commit` gains `hnw`; `Serve.lean:171` (the
   AU-to-`linUD` conversion) passes it through; `runWatchD.spec` mentions `linUD` only (text unchanged). Mechanical,
   small. Do this first.
2. **`cachedObjOk`.** Already computed at the firing sites (`ansOk_step … Hans`, e.g. StoreFire 270) and carried by
   the dist families as in-process `Apply`; `Serve.lean` drops it: thread `ansOk c y` into `Φt`'s continuation
   (`ansOk_plain`, as `Apply.lean:709`). EOther arms: `ansOk` of an error is `True`.
3. **The 200 cap.** Watch arm only: from `runWatchD.spec`'s post (strengthen it if it does not say it; it comes from
   `consume.spec` through `watchEvents`/`runWatch`, K8's `WRun`).
4. **`rawCompOk`.** The store's error constructors (`interpretListError`, `interpretWatchError`, the storage error
   constructors, `NewResourceExpired` on compaction) through `callD.spec`'s post: `callD.spec` must say what `Raw.Err`
   is (today it does not: check, ~0.5 session, DESIGN §4); `rangeErrSound`/`listErrF`/`withRev > 0` (K8-5) give the
   `Expired` provenance.
5. **`OutRevsBelow storeRevBound` (2^61): BLOCKED on R-a.** It needs `σ.rev < 2^61` of the shared KV; today the
   store only knows `RevBoundD σ` (`σ.rev + 2 < 2^63`). R-a (DESIGN §5: `kvPfxInvP` holding `⧗ (σ.rev − σ₀.rev)`, its 11
   write-constructor sites plus CallD's 4, Serve minting a receipt at its first instruction into the call's one-shot
   cell, the pending entry's `⧗ 1`) is **not threaded** (`KVPfxHist.lean` has no `⧗`; only `casOk`'s receipt, K10-2,
   landed). The scope's K10-4 row lists this dependency ("revision law (K10-6) for `OutRevsBelow`"). R-a needs a bound
   `σ₀.rev + receiptBound GF ≤ 2^61` passed down from K12 (`etcdSteps = 2^48`), which `Serve.spec` would then take as a
   premise: **a new premise on `Serve.spec`** (hard stop) unless it rides inside `kInvD`/`kvPfxHP` (preferred: put
   the bound into `kInvD`'s allocation, so `Serve.spec`'s text keeps its premises).

### Handoff K10-14 (START HERE)

1. Nothing edited in Lean. The new post above is the target; premises unchanged; no single-process caller.
2. Next, in order: (1) `NoWrap` through `linUD`/`linUD_commit` (item 1) and `cachedObjOk` through `Serve.lean`
   (item 2), then `Serve.spec`'s post with those two, one fk-lean1 build of `etc/importers.py --leaves` over
   `StoreFire.lean`/`Serve.lean` (K8's cone); (2) the 200 cap (item 3); (3) `rawCompOk` and `compacted.spec`
   (item 4); (4) R-a (coordinator to schedule; decide where `σ₀.rev + receiptBound ≤ 2^61` lives), then
   `OutRevsBelow`; (5) `storeOp_svcOp`/`store_start` with `srvOk := srvAnsOk c g0`, `factsOf := soFacts c g0`-style
   (`Hunk` from `unkSO`'s zeros and `Fu`).

## K10-15 (2026-11-30): K10-14's steps 1-2 applied (`NoWrap`, `cachedObjOk`, the 200 cap); step 3 planned

Decided by etcd-grove-03 (2026-11-30): K10-14's new post for `Serve.spec`, premises unchanged; `OutRevsBelow` not in
this session (R-a's bound `σ₀.rev + receiptBound ≤ 2^61` goes inside `kInvD`'s allocation, a later agent).

### Specs changed (premises of every one unchanged; posts only)

- `k8s_etcd3.Serve.spec` (atomic post and return):
  before `<<{ ∃∃ S' o, kStateD γ g0 S' ∗ ⌜step S (boxIn x, o) = some S'⌝ }>>
  {{ y, RET #y; ⌜∀ s, step s (boxIn x, boxOut y) = step s (boxIn x, o)⌝ ∗ ioOk (boxIn x) (boxOut y) ∗ threadTok }}`;
  after `<<{ ∃∃ S' o, kStateD γ g0 S' ∗ ⌜step S (boxIn x, o) = some S' ∧ ∃ cf, S' cf ∧ NoWrap cf⌝ }>>
  {{ y, RET #y; ⌜∀ s, …⌝ ∗ ioOk (boxIn x) (boxOut y) ∗
     ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
     (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ∗ threadTok }}`.
  (K10-14's target minus `OutRevsBelow` and `rawCompOk`, still to come.)
- `runWatchD.spec`: return `Φ #(boxOut y) ∗ threadTok` → `Φ #(boxOut y) ∗
  ⌜y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗ threadTok`.
- `runWatch.spec`: the events disjunct's pure conjunct gains `∧ rs.length ≤ 200` (last).
- `watchEvents.spec`: `⌜List.Forall₂ kWEvRel kes (rs.map toWEvL)⌝` → `⌜… ∧ rs.length ≤ 200⌝` (`consume.spec`'s post
  already had it; `watchEvents` dropped it).
- Internal: `linUD` (StoreFire.lean) commits `⌜step S (i, o) = some S' ∧ ∃ cf, S' cf ∧ NoWrap cf⌝`; `linUD_commit`
  takes `hnw`, given at its 7 call sites by the new `KOkD.nowrap` (StoreInv.lean, from `nowrap_of_krelH`).
  `Serve.lean`'s continuation `Φt` takes the cap and the cached clause; `hfin` takes `ansOk c y` beside `rawOk`
  (the answering arms keep `ansOk` from the call's `callAt`, the list arm from `lOut_name`). `Apply.lean`'s
  watch arm only drops the new conjunct.

Single-process callers: `runWatch.spec`/`watchEvents.spec` are used by `Apply` (single-process) as well; their posts
only grew. No axiom, `sorry` or trusted text.

### Step 3 (`rawCompOk`, `compacted.spec`): findings, not started in Lean

1. `compacted(raw)` (`storecodec.go:36`) reads `raw.Events` as well (a watch's Error event with a `*metav1.Status` of
   reason `Expired`), not only `raw.Err`. For a watch (`x.Kind' = 5`) the goal is trivial: `pinnedReadL x = true`.
   For a unary input, `call` builds `Raw{Err: err}` or `Raw{Object: …}`, so `Raw.Events` is the zero slice and the loop
   does nothing: `rawCompOk x r` needs a clause `x.Kind' ≠ 5 → r.Events' = slice.nil` (callG's post can say it: the
   three `Raw` literals of `call`).
2. `callD.spec` is `call.specG` instantiated (`callD.lean`, 49 lines); `call.specG`'s post says nothing of `y.Raw'` in
   the `EOther` disjunct (`⌜plainOut y = otherL⌝`), and only `rawOk x y` (`RawRel`: storage errors, rejections, too
   large; never a status of reason `Expired`) otherwise. So step 3 strengthens `call.specG`'s post (`Proof/.../etcd3/
   callG.lean`, 566+ lines, its `EOther` arms) with `rawCompOk x y.Raw'`, which needs, from each store operation's
   spec (`Get`, `GetList`, `Create`, `Delete`, `GuaranteedUpdate`), what its error is when it is not one `errOut`
   classifies: `apiErrOk err`, and a status of reason `Expired` only for a list or get at a past revision
   (`interpretListError`/`NewResourceExpired`, K8-5's `rangeErrSound`/`listErrF`/`withRev > 0`). Not yet checked
   whether those store specs' posts say it; that check is step 3's first task.
3. Then `compacted.spec` (k8s/dist) as K10-14 wrote it, its proof by the typed-nil switch and
   `IsResourceExpired.spec`, and `Serve.spec`'s `rawCompOk x y.Raw'` conjunct.

### Builds

- After step 1 (`581d883ae0`): fk-lean1, leaves `k8s.all.TopLevelRobustness`, `k8s.dist.Results`,
  `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`, `k8s.etcd3.Results`: exit 0 (12984 jobs).
- Build of record (`bf8e8bd2f3`, the same leaves): fk-lean1 exit 0 (12984 jobs; log `/shared/tmp/k10/build-k10-15b.log`).

### Handoff K10-15 (START HERE)

1. Done: K10-14's steps 1-2 (commits `581d883ae0`, `bf8e8bd2f3`); the specs' before/after above.
2. Next: (3) step 3 above: first read the store operations' specs for their non-classified errors, then
   `call.specG`'s post (`rawCompOk`, the `Events` clause), `compacted.spec`, `Serve.spec`'s conjunct;
   (4) R-a inside `kInvD`'s allocation (coordinator), then `OutRevsBelow`; (5) `storeOp_svcOp`/`store_start`.

## K10-16 (2026-11-30): step 3's first task, the store's errors read; HARD STOP (no `Expired` provenance for a list)

Nothing edited in Lean. Step 3's task (1): what an error `errOut` does not classify (`EOther`) can be, per the store
operations' specs, and whether a status of reason `Expired` comes only from a read at a past (or pinned) revision.

### `apiErrOk`: supported (no spec change)

Every `EOther` arm of `call`'s proof (`Proof/.../etcd3/callG.lean` 657-658, 770-771, 847-848, 985-986, 1049-1050)
already gets `errIs err y` with `y = otherL`, whose last disjunct carries `notTooLarge err` (`∃ w, apiErrAt err w ∗ …`),
so `apiErrOk err` by `apierrors.apiErrAt_ok`. The unary operations' unclassified errors are `unkErr`'s (`Store.lean`
168: the client's, `clientErrPlain_holds`: no `APIStatus`; an `InternalError`; the codec's `encErr`): `.plain` views,
never `.status`, so the `Expired` clause holds vacuously for them (given a lemma that a `.plain` and a `.status` view
of one error exclude each other, not written yet).

### `Expired` only at a past or pinned revision: NOT supported for a list

`store.GetList.spec`'s error disjunct is `listErr c err ∗ …` (`ListDefs.lean` 343), unconditionally: `unkErr`, or a
`.status` view with reason `Expired`, code 410, whatever the read's revision and limit. The chain below it says no more:
`interpretListError.spec` returns `listErrF c e` from any `kClientErr err`; `store.listReadError.spec` returns
`tooLargeErrIs … ∨ listErr c e` from `readErrIs c withRev Q err`; `store.getList.spec`'s error is `readErrIs c
lo.Revision' Q err`; `readErrIs` and the client's `rangeErrSound` (`client/v3/kubernetes/Defs.lean` 315) carry **only
the future half** (B4, decided by etcd-grove-81: `futureRevDesc` → the state is below the asked revision); nothing
relates `compactedDesc` (`cache/v3/Base.lean` 99) to the asked revision. So for a list with `pastReadPubL x = false`
and `pinnedReadL x = false` (latest revision, `Limit ≤ 0`), the specs allow an `Expired` `Raw.Err`, and `rawCompOk x
y.Raw'` (K10-14) is not provable from `call.specG`'s callees. (Real etcd: a range at revision 0 never answers
`ErrCompacted`, and a non-paginated list reads once at revision 0, so the fact is true; the specs do not say it.)

What would supply it (for the coordinator; each changes proved specs' posts, no premise, but crosses packages and B4):
(a) a compacted half in `rangeErrSound` (`d = compactedDesc → o ≠ 0`, or `→ o < compact revision`), from the client's
`Get`/`List` proofs over the KV range's spec (`EtcdServer.Range`'s spec mentions `ErrCompacted`; in the dist store's
shared KV, its KV spec), then `readErrIs`, `listReadError`'s post (`Expired → withRev ≠ 0 ∨ paging`), `GetList`'s post
(`listErr` arm: `Expired → listRevL … ≠ 0 ∨ 0 < Limit`), and `pastReadL`/`pinnedReadL` from those; or (b) weaken the
dist protocol's `Compacted → pastReadPubL ∨ pinnedReadL` (`StoreDoOk.lean` 57, `RunStoreDefs.lean` 124, used by
`RunStore.lean` 420) to `Compacted → Kind ∈ {list, watch}`, if the client side can do without it (not checked).
Recommendation: (a), the stronger and true statement, scoped as its own stage (the client chain, then the store).

### Handoff K10-16 (START HERE)

1. Nothing in Lean changed since K10-15 (`29b04b9e83`); this section is the step-3 finding. HARD STOP: the coordinator
   decides (a) or (b) above.
2. After the decision: `call.specG`'s `EOther` post with `rawCompOk` and `x.Kind' ≠ 5 → r.Events' = slice.nil` (the
   three `Raw` literals of `call`); a `.plain`/`.status` exclusion lemma for the unary arms; `compacted.spec`;
   `Serve.spec`'s conjunct (K10-15's step 3); then R-a / `OutRevsBelow`; `storeOp_svcOp`/`store_start`.

## K10-17 (2026-11-30): option (a)'s bottom fact traced; HARD STOP (it needs trusted text)

Decided by etcd-grove-03, 2026-11-30: option **(a)** of K10-16 (a compacted half up the client chain, posts of
proved specs only, no premise; (b) rejected). The brief's first task, before any edit: where the bottom fact ("a
range at revision 0 is never answered `ErrCompacted`") comes from. Nothing in Lean edited.

### Where the fact must come from

The chain, bottom up, for the dist store (the K10 theorem's): `store.GetList`/`getList` → `Client.ListV`/`GetV`
(`rangeErrSound`, `kubernetes/Defs.lean` 315) → `kvGetFuture.law` (`kubernetes/KvDefs.lean`), proved by
`kvGetFuture.law_of_specG` (`KvGetFuture.lean`) from `kv.Get.specG` at the view's `Range` spec
**`etcdRangeSpecV`** (`client/v3/KVService.lean` 2456), through the retry interceptor's `ifcErrOut` and
`futureΨ`. `etcdRangeSpecV` is the only `Range` spec a remote client holds, and across machines it is
**trusted**: the table entry served by the axiom `Serve_dist.wp_proof` (`examples/etcd/dist/ServeDist.lean` 89).
Its error arms today: every description when `rangeCheck` refuses; `□ ∀ d, d ≠ futureRevDesc → Ψe d` (so the
caller must accept `compactedDesc` at any revision, 0 included); the future arm. So the trusted spec does
**not** imply the fact, and no proved spec below the client says more (in process `etcdRangeSpecV_E`/`_M` are
proved, but they prove the same weak view spec).

What would supply it is the **compacted half of GAP-1** (`notes/axiom-review/k8s-rangeerr-packet.md` §7,
`k8s-rangeerr-review.md`): `etcdRangeSpecV`'s other-descriptions arm excludes `compactedDesc` too and a compacted
arm owes `Ψe compactedDesc` only with `∃ σ crev, □ Q σ ∗ ⌜crev ≤ σ.rev ∧ o.rev ≤ σ.rev ∧ rangeRev(σ.rev, o.rev) <
crev⌝` (review form C1: hence `0 < o.rev`). Reviewed SOUND WITH CONDITIONS; coordinator-E decided (packet §7.5)
it lands separately, on `gap1-compacted/2026-11-28` (@ `a80cff0857`, not queued, not built), with left: (a) the
arm in C1's form (the branch has the weak `o.rev ≤ σ.rev`, which does not give positivity), (b) D2 in process
(`crev ≤ log.length - 1` from mvcc's `store.Read` through `EtcdServer__Range`'s `hlL`, `rangeErrAt`,
`rangeErrReply`: `rangeCompactedAt` alone does not give it), (c) a short re-review of the exact text. Go
evidence: `examples/axiomcx/rangefuturerev/rangecompacted_test.go` (0 compacted answers at revision 0 in 550k
reads). Changing `etcdRangeSpecV` changes what `Serve_dist.wp_proof` asserts: a trust-base change, the brief's
hard stop.

### How (a) changes B4

B4 (decided by etcd-grove-81, 7e-1; `notes/k8s-7e-1-draft.md` 112: "The k8s consumers use the future half only")
kept `rangeErrSound`/`readErrIs` to the future half. (a) supersedes it for the k8s chain: `rangeErrSound` gains
`d = compactedDesc → ∃ σ, □ Q σ ∗ ⌜0 < o⌝` (or just `o ≠ 0`), proved in `Client__ListV`/`GetV` from
`kvGetFuture.law`'s strengthened error arm, which `kvGetFuture.law_of_specG` proves from C1's compacted arm. The
rest of (a) (`readErrIs`, `listReadError`, `GetList`'s `Expired → listRevL ≠ 0 ∨ 0 < Limit`, `pastReadPubL ∨
pinnedReadL`) is proved-spec posts only, as decided; it is blocked only on the bottom.

### Handoff K10-17 (START HERE)

1. HARD STOP: option (a) needs the compacted half of `etcdRangeSpecV` (trusted via `Serve_dist.wp_proof`):
   `gap1-compacted/2026-11-28`'s items (a)-(c) above, then its landing; the coordinator decides whether and who.
2. Once it is on the branch: `kvGetFuture.law`'s error arm + `rangeErrSound`'s compacted half (`o ≠ 0`), then up
   the chain as decided (K10-16's (a)), then K10-16's step 3 (`call.specG`'s `EOther` post with `rawCompOk` and
   the `Events` clause, the `.plain`/`.status` exclusion lemma, `compacted.spec`, `Serve.spec`'s conjunct).
3. Independent of it, doable now: the `.plain`/`.status` exclusion lemma and `call.specG`'s `Events` clause
   (`x.Kind' ≠ 5 → r.Events' = slice.nil`), which need no compacted fact; `rawCompOk` itself waits.

## K10-18 (2026-11-30): task 1 done (the `.plain`/`.status` exclusion, `call`'s `EOther` events clause); R-a planned, not threaded

Decided by etcd-grove-03 (2026-11-30): R-a, with `σ₀.rev + receiptBound ≤ 2^61` inside `kInvD`'s allocation (not a
premise of `Serve.spec` or any exported spec); the compacted fact waits on GAP-1's compacted half (coordinator-E).

### Specs changed (posts only; premises unchanged)

- `call.specG` (`Spec/.../k8s/etcd3/callG.lean`), `call.spec` (`call.lean`), `callD.spec` (`callD.lean`), the
  return's `EOther` disjunct:
  before `⌜plainOut y = otherL⌝ ∨ …`;
  after  `⌜plainOut y = otherL ∧ (x.Kind' ≠ W64 5 → y.Raw'.Events' = slice.nil)⌝ ∨ …` (the other disjunct
  unchanged). `call` builds only `Raw{Err: err}`/`Raw{Object: …}`, so the events are the zero slice.
- New lemma `apierrors.apiErrAt_plain_status_excl` (`Proof/k8s_io/apimachinery/pkg/api/errors/Checks.lean`):
  `apiErrAt err .plain ∗ apiErrAt err (.status st cs) ⊢ False` (from `apiErrAt_plain_agree`).
- Proof changes: `callG.lean`'s `call_post` carries the events clause as a generic `P` (the goal's form after
  `isimp`, where the projection reduces to `True`); `Serve.lean` (10 sites) and `Apply.lean` (10 sites, the
  single-process `Apply`, statement unchanged) take `Hy.1`.

### R-a: not threaded (stopped at the context budget); the plan, checked against the code

Nothing of R-a is edited. What the code says, beyond DESIGN §5:

1. **The constructors need an at-most-one-revision premise.** `PfxLocal p f` (`KVPfxDist.lean` 70) lets `f`
   append any number of revisions (`(f σ).changes = σ.changes ++ new`, `new` unbounded), so `⧗ 1` per firing
   does not pay for `(f σ).rev − σ.rev`. Add `(h1 : ∀ σ, (f σ).rev ≤ σ.rev + 1)` to `kvPfxP_au1HE`/`au1H`/
   `auRWH` (an internal premise its callers discharge): every caller's `f` is `kvOpStep op`, and
   `kvOpStep_rev_le_succ` (`etcd/dist/client/AuthLeaseCellModel.lean` 527) proves it (move it down into
   `KVPfxDist.lean` or `KVModel*`, a defs module both reach, rather than import the cell model).
2. **The invariant**: `kvPfxInvP`'s body gains `⧗ (σ.rev − σ₀.rev)` (timeless: `receipt_timeless`); the write
   constructors take `⧗ 1` and, at the update, put back `⧗ ((f σ).rev − σ₀.rev)` from `⧗ (σ.rev − σ₀.rev) ∗ ⧗ 1`
   (`receipt_add`, dropping the surplus when `f` does not commit; `KVExt.rev_le` for the subtraction).
   `kvPfxP_alloc` (line 714) starts at `⧗ 0` (`receipt_zero`).
3. **The bound reaches the firings as a pure fact**: the steps' `⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk … ∧
   kvRoom σ⌝` gains `σ.rev − σ₀.rev + 1 < receiptBound GF` in the write constructors (`receipt_lt` on the
   combined `⧗`) and `σ.rev − σ₀.rev < receiptBound GF` in the read ones (`kvPfxP_readAuHE`/`ET`/`H`): posts of
   internal lemmas, so the k8s/dist wrappers (`kvPfxP_au1HG` StoreFire 190, `au1HRW`/`readAuHG`/`readAuHRW`
   StoreRead 71-143, `readAuHTRW` CallD 201) pass them through unchanged in shape.
4. **Who pays**: names used outside KVPfxHist: `kvPfxP_au1H` 9, `au1HE` 2, `au1HG` 5, `au1HRW` 4 (writes, 20
   uses), reads 21 uses (unchanged but for the new fact). The receipt rides the call's one-shot `linUD` cell
   (`rwCallD`'s `γt`), minted at `Serve`'s first instruction (`wp_take_receipt as Hr`); a pending write's late
   firing takes the `⧗ 1` stored in `kInvD`'s pending map entry; the compactor pays from `casOk`'s receipt.
5. **`kInvD`'s allocation** takes `σ₀.rev + receiptBound GF ≤ 2^61` and keeps it as a pure conjunct (persistent),
   so a firing derives `σ.rev < 2^61` from item 3; `Serve`'s answer then gives `OutRevsBelow storeRevBound x y`.
   `RunStore.spec`/`storeDoOk`/the library specs: not re-checked for this step yet (DESIGN §5 says unchanged; the
   one to check is whoever calls `kInvD`'s allocation: it must get the bound from K12's `receiptBound GF = 2^48`
   and `σ₀`, and if that is `RunStore.spec`'s premise list, it is a HARD STOP).

### Builds

- Task 1 checked with `etc/lean-check.py -a --fast` (callG, call, callD, Serve, Apply, Checks: 0 errors). Build of
  record (`5d5b0f29ce`): fk-lean1, `etc/importers.py --leaves` of `Checks.lean` and `callG`'s spec (8 leaves:
  `k8s.all.TopLevelRobustness`, `k8s.compactor.Results`, `k8s.dist.Results`, `k8s.dist.RunStoreLinked`,
  `k8s.etcd3.Results`, `storage.etcd3.Results`, `client_go.informers.Results`, `client_go.tools.cache.Results`)
  plus `k8s.dist.StoreDoOk`: exit 0, 13625 jobs, 0 errors (log `/shared/tmp/k10/build-k10-18.log`).

### Handoff K10-18 (START HERE)

1. Done: task 1 (this commit): `call.specG`/`call.spec`/`callD.spec`'s `EOther` events clause,
   `apiErrAt_plain_status_excl`. Posts only; no premise, axiom, `sorry` or trusted text.
2. Next: R-a, items 1-5 above, in order (KVPfxHist's constructors and invariant first, with the
   at-most-one-revision premise; then the k8s/dist wrappers and the 20 write uses; `Serve`'s receipt; `kInvD`'s
   allocation with the bound, checking who allocates it before editing). Then `OutRevsBelow storeRevBound x y` in
   `Serve.spec`'s post (K10-14's text). `rawCompOk` waits on GAP-1's compacted half (not ours).

## K10-19 (2026-11-30): R-a items 1-2 in `KVPfxHist` (checked); callers not threaded (context budget)

**The `kInvD`-caller check (passed, no stop).** Nothing allocates `kInvD` today: no `inv_alloc` of `drvDInvN`
anywhere; `kInvD` is only a premise of `Serve.spec` and `runWatchD.spec`. Its allocation belongs to K12b's proof of
`StoreNode.spec` (a draft whose share `sN` is a parameter), so the bound `σ₀.rev + receiptBound GF ≤ 2^61` inside it
becomes a premise of no exported or top-level statement: K12b discharges it there from adequacy's receipt bound
(`receiptBound GF ≤ 2^48`, which `sN`/`StoreNode.spec` must carry) and `σ₀` (the share's start). Receipts are global
(`GooseGlobalGS.goose_receiptGS`, `DistAdequacy.globalInterp`'s `receiptFuel`): one counter for all machines, so
DESIGN §5's per-machine worry does not arise.

**Done (commits `65773c7a48`, and the next):**
- `etcd/dist/KVOpStepRev.lean` (new defs module): `etcd_authlease.kvOpStep_rev_le_succ`, moved from
  `client/AuthLeaseCellModel.lean` (name and statement unchanged; a direct case proof, since `kvOpStep_commit`'s
  module `client/v3/EtcdModelKV` is not reached by k8s/dist). `KVPfxHist` imports it publicly.
- `kvPfxInvP`'s body gains `⧗ (σ.rev - σ₀.rev)`; `kvPfxP_alloc` starts it at `⧗ 0`. The reads and `kvPfxP_seen` put
  it back unchanged.
- `kvPfxP_au1HE`/`kvPfxP_au1H` (internal), before → after:
  - new premise `(h1 : ∀ σ, (f σ).rev ≤ σ.rev + 1)`;
  - precondition `… ∗ monoListLbOwn γh l0 ∗ (step)` → `… ∗ monoListLbOwn γh l0 ∗ ⧗ 1 ∗ (step)`;
  - step `∀ σ, ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ⌝ -∗ monoListAuthOwn … -∗ W … -∗ …`
    → `∀ σ, ⌜… ∧ kvRoom σ ∧ σ.rev - σ₀.rev + 1 < receiptBound GF⌝ -∗ ⧗ (σ.rev + 1 - (f σ).rev) -∗
    monoListAuthOwn … -∗ W … -∗ …` (the step gets the surplus back: `⧗ 1` when `f` moves no revision, so a declined
    firing can return its receipt with its token; `⧗ 0` otherwise).
- `kvPfxP_auRWH` deleted: no users, and a persistent update cannot pay one receipt per firing.

**Not done (next, in order):**
1. The wrappers `kvPfxP_au1HG` (StoreFire 190) and `kvPfxP_au1HRW` (StoreRead 126): restate as above.
2. Their 4 uses (the "20 uses" of K10-18 counted mentions in comments; the real write uses are these): `createD_au`,
   `pendD_au1` (StoreFire), `rwD_au`, `pendD_rw` (StoreRW): pass `h1 := etcd_authlease.kvOpStep_rev_le_succ op`, take
   `⧗ 1` in the precondition. `rwD_au`/`pendD_rw` are persistent with a returned token: gate on
   `dghostVar γt 1 () ∗ ⧗ 1` (resp. `pendTok γ n x ∗ ⧗ 1`) and return the surplus with the token on decline
   (`rwD_cb`/`pendD_cb` get the step's new `⧗` argument). Then the pending map entry (`kInvD`'s, the `pendTok`)
   holds `⧗ 1`; `rwCallD`'s cell `γt` holds it; `Serve` mints it (`ReceiptTactics.lean`, `wp_GoInstruction_receipt`).
3. The read constructors (`kvPfxP_readAuHE`/`ET`/`H`, 21 uses) gain `σ.rev - σ₀.rev < receiptBound GF` in their
   step fact (`persistent_entails_left (receipt_lt _)` on `Hrc`, as `au1HE` does).
4. `kInvD := inv … ∗ ⌜σ₀.rev + receiptBound GF ≤ 2^61⌝`, then `OutRevsBelow storeRevBound x y` in `Serve.spec`'s post.

### Handoff K10-19 (START HERE)

1. Branch `k12a/2026-11-29`: `KVPfxHist` and `KVOpStepRev` check (`lean-check -a`, 0 errors); k8s/dist's
   `StoreFire`/`StoreRead`/`StoreRW` do NOT build until item 1-2 above. No build of record since `130ba10508`.
2. Do items 1-4 above in order; `AuthLeaseCellModel` (lost a theorem, gained an import) is unchecked: check it too.
3. No premise of an exported spec changes; `Serve.spec`'s text changes only in its post (item 4).

## K10-20 (2026-11-30): R-a items 1-2 done through `Serve` (checked); items 3-4 not started

**Done (commits `3b93e1f25b`, `63ad48f02e`; every file `lean-check -a`, 0 errors):**
- `AuthLeaseCellModel` (K10-19's unchecked edit): checks.
- Wrappers `kvPfxP_au1HG` (StoreFire), `kvPfxP_au1HRW` (StoreRead), before → after: as K10-19's `au1H`
  (new `h1`; precondition gains `⧗ 1`; step fact gains `σ.rev - σ₀.rev + 1 < receiptBound GF`, step takes
  `⧗ (σ.rev + 1 - (f σ).rev)`).
- `createD_au`, `pendD_au1` (StoreFire): precondition `kvPfxHP ∗ kInvD ∗ monoListLbOwn γsh l0 ∗ T` →
  `… ∗ monoListLbOwn γsh l0 ∗ ⧗ 1 ∗ T` (`T` = `linUD …`/`pendTok γ n x`); `h1 := kvOpStep_rev_le_succ op`; the
  surplus is dropped (the firing commits). Same `⧗ 1` added to `createD_k8sAu1D`, `pendD_k8sAu1D` (CallD).
- `rwD_au`, `pendD_rw` (StoreRW): `□ (T -∗ kvOpAu1RW γk op (… if ok σ || hand σ then R else T …))` →
  `□ (T ∗ ⧗ 1 -∗ kvOpAu1RW γk op (… if ok σ || hand σ then R else T ∗ ⧗ 1 …))` (`T` = `dghostVar γt 1 ()` /
  `pendTok γ n x`): on decline `kvOpStep op σ = σ` (from `h` and `rdFacts`), so the surplus is `⧗ 1` and goes
  back with the token. `rwD_cb`/`pendD_cb`/`rwD_handCb`/`pendD_handCb` unchanged (the receipt is handled
  around them).
- `rwD_k8sAuRWD`, `pendD_k8sAuRWD` (CallD): `k8sAuRWD … T Φ` → `k8sAuRWD … (T ∗ ⧗ 1) Φ`; the read law drops the
  receipt. So `rwCallD`'s cell and the pending map entry do NOT change (deviation from K10-19's plan: the token
  `W` of `k8sAuRWD`/`callPreD` carries the receipt instead; simpler, no invariant changes).
- `Serve.wp_proof` (statement unchanged): `wp_apply +noauto` on `NewProph`, then `wp_take_receipt as Hr1`
  (`call`'s `FuncResolve`); `Hr1` goes to the Create families, and with the token into `W` for Delete/Update
  (both the answering and the `EOther` arms).

**Not done (next, in order):** K10-19's items 3 (read constructors' step fact gains `σ.rev - σ₀.rev <
receiptBound GF`; the 21 uses destructure the fact `⟨-, he, -, hroom⟩`, which then needs a 5th component; also
the wrappers `kvPfxP_readAuHG`/`HRW`/`HTRW`) and 4 (`kInvD`'s bound, `OutRevsBelow storeRevBound x y` in
`Serve.spec`'s post).

### Handoff K10-20 (START HERE)

1. Branch `k12a/2026-11-29`, head after `63ad48f02e` (+ this notes commit). k8s/dist and `Serve` build again
   (build of record `63ad48f02e`: fk-lean1, 11 leaves: `etcd.authlease.Results`,
   `etcd.dist.TopLevelRobustness`, K10-18's 9 (incl. `k8s.etcd3.Results`, the single-process theorem's): exit 0,
   14608 jobs, 0 errors; log `/shared/tmp/k10/build-k10-20.log`).
2. Do K10-19's items 3, 4 (above). Item 3 first in `KVPfxHist` (`receipt_lt` on `Hrc` as `au1HE` does, before
   the step), then its wrappers and 21 uses (`grep -n "kvPfxP_readAu" Proof -r`).
3. No premise of an exported spec has changed; `Serve.spec`'s text changes only in its post (item 4).

## K10-21 (2026-11-30): R-a item 3 done; item 4: `kInvD`'s bound done, `OutRevsBelow` NOT started (scoped below)

**Done (commits `e6145e8256`, `0e4b0bc93a`, `074ea00a57`; every edited file `lean-check -a`, 0 errors):**
- `kvPfxP_readAuHE`, `kvPfxP_readAuHET`, `kvPfxP_readAuH` (KVPfxHist, internal), before → after: the step fact
  `⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ PfxChOk p okp σ.changes ∧ kvRoom σ⌝` →
  `⌜… ∧ kvRoom σ ∧ σ.rev - σ₀.rev < receiptBound GF⌝` (proof: `persistent_entails_left (receipt_lt _)` on the
  invariant's `Hrc`, as `au1HE`). Nothing else changes.
- Wrappers `kvPfxP_readAuHG`, `kvPfxP_readAuHRW` (StoreRead), `kvPfxP_readAuHTRW` (CallD): the same change in their
  step fact (statements otherwise unchanged).
- Uses: the `obtain ⟨-, he, -, hroom⟩ := Hpre` of the read steps gain a fifth `-` (StoreRead ×2, StoreWatch,
  StoreList ×2). The callbacks with their own 4-conjunct fact (`rwD_cb`, `pendD_cb`, `rwD_readCb`) are unchanged;
  `rwD_handAu` (CallD) passes them the first four conjuncts (`replace Hpre := …`).
- `kInvD` (StoreInv), before → after (decided by etcd-grove-03: inside the invariant):
  `iprop(inv drvDInvN (kInvDBody γ c g0 γs γsh σ₀))` →
  `iprop(inv drvDInvN (kInvDBody γ c g0 γs γsh σ₀) ∗ ⌜σ₀.rev + receiptBound GF ≤ 2 ^ 61⌝)`.
  Its 14 consumers destructure `⟨#Hinv, %HbD⟩` (the bound is not used yet). `Serve.spec` and `runWatchD.spec`
  name `kInvD` as before: their **text is unchanged**; the invariant they take is stronger, and nothing allocates
  it yet (K12b's `StoreNode` will, from adequacy's `receiptBound GF` and `σ₀`).
- `Serve.spec`'s post: **unchanged** (OutRevsBelow not added, see below).

**Not done: `OutRevsBelow storeRevBound x y` in `Serve.spec`'s post.** Larger than one step: nothing in the tree
derives an answer's revision bound from the store's state (`OutRevsBelow` is only consumed: `StoreDo`,
`StoreDoOk`, `Record`, `RunStoreDefs`). The plan:
1. The bound at a firing: write steps give `σ.rev - σ₀.rev + 1 < receiptBound GF`, read steps `σ.rev - σ₀.rev <
   receiptBound GF`; with `kInvD`'s `HbD` (and `KVExt.rev_le`): `σ.rev + 1 < 2^61` resp. `σ.rev < 2^61`. Carry
   it out of each firing (the `rdFacts`/`ansOk` conjuncts the families already return, or a new `⌜σ.rev < 2^61⌝`).
2. A model lemma (pure, `etcd3/Inv` or a new defs module): on `ks` with every revision it names `≤ ks.rv` (an
   `HWf`-style fact from `kvWf c σ`/`KRelH`, `ks.rv = σ.rev`), `OutRevsBelow (ks.rv + 2) x (kStep eD eU x ks).2`,
   and the same for `lOut x σ` (lists: `y.RV'`, `ListRV'`, items, `decItemRVsL`) and the error outputs
   (`rvOfMsgL`, `preMsgL x o`). `OutRevsBelow` is a function of `plainOut y` (`of_plain` in StoreDo), so the
   lemma is about the model's answer and moves to `y` by the step equality.
3. Watch (`x.Kind' = 5`): the events' objects' revisions `≤` the firing's `σ.rev`; from `runWatchD.spec`'s post
   (strengthen it: an internal spec), via `consume`/`watchEvents`.
4. EOther/unknown answers (`otherL`, zero outputs): every field 0 (StoreDo 217-247 does exactly this).
5. Then `Serve.spec`'s post gains `⌜OutRevsBelow storeRevBound x y⌝` (post only; `storeRevBound` must be
   reachable from the Spec file).

### Handoff K10-21 (START HERE)

1. Branch `k12a/2026-11-29`, head after `074ea00a57` (+ this notes commit). R-a items 1-3 and `kInvD`'s bound are
   threaded and check. Build of record `074ea00a57`: fk-lean1, K10-20's 11 leaves (incl. `k8s.etcd3.Results`), exit 0,
   0 errors; log `/shared/tmp/k10/build-k10-21.log`.
2. Next: `OutRevsBelow` in `Serve.spec`'s post, plan items 1-5 above (model lemma first: it is pure and decides
   how much the firing must carry).
3. No premise of an exported spec has changed; `kInvD` is stronger (inside, as decided); `Serve.spec`'s text is
   unchanged.

## K10-22 (2026-11-30): HARD STOP at plan item 2: `OutRevsBelow`'s `rvOfMsgL` clause is false under `Serve.spec`'s premises

No Lean changed. Checking the model lemma's cases before writing it: every clause of `OutRevsBelow storeRevBound x y`
follows from the model's state (`ks.rv`, item revisions `≤ ks.rv`, the firing's `σ.rev + 1 < 2^61`) **except**
`uint.nat (rvOfMsgL y.ErrMsg') < B` on a failed **UID** precondition (`invalidOutL`, `Err = 5`, `preMsgL`'s UID branch).

**The case.** `parseRVD s` is `0` for `[]`, `bytesBE s` for 8 bytes, else none (Codec.lean:259). `preMsgL x o` on
the UID branch is `"Precondition failed: UID in precondition: " ++ x.PreUID' ++ ", UID in object meta: " ++ o.UID'`.
The pattern `rvPatL` has no `,` and the two fixed parts no `R`, so a match starts inside `x.PreUID'` (then the rest
is `≥ 22` bytes: `rvOfMsgL = 0`) or inside the stored object's `o.UID'`. A stored UID `rvPatL ++ [0xff × 8]`
(40 bytes: `InOk` only asks `x.UID'.length < 256`, so a `GenIn` `Create` may write it) and then a `Delete` with
`HasPreUID`, `PreUID ≠` it, answers `y` with `rvOfMsgL y.ErrMsg' = 2^64 - 1`. So `⌜OutRevsBelow storeRevBound x y⌝`
in `Serve.spec`'s post is false for that run (nothing in `kInOk`/`GenInA` or `kInvD` bounds stored UIDs).
The rest is fine: on the RV branch `rvOfMsgL ∈ {0, o.ResourceVersion'}` for any `PreRV'` (a match inside `PreRV'`
leaves `≥ 34` bytes; `preRVHeadL` has no match), the `preMsgL x o` clause reduces to it (`rvStr` injective; the
UID and RV branches differ at byte 21), and the other fields are `ks.rv`, `ks.rv + 1`, item revisions, list
revisions (`lOut`: `σ.rev` or `R ≤ σ.rev`), or `0`.

**In the deployment it cannot happen** (`uidOf`: 2-byte UIDs; `withPre`: `PreUID` a cached object's), but
`Serve.spec`'s premises do not say so. Options (need a decision; each changes an exported statement or Go):
- (a) `InOk` gains `x.UID'.length < 40` (`uidOf`'s 2 suffice; `GenIn` is `Gen`'s post, so a stronger post there)
  and `kInvDV` an invariant "every stored object's UID is shorter than 40" (kept by Create: `x.UID'`; Update: kept
  or the zero object's; foreign writes: need checking: `okS` admits every change). Premise-side change: `kInOk`.
- (b) `rvOfMsg` (export.go, our harness) reads only a message starting with `preRVHeadL` (the RV branch), else 0;
  re-translate; `rvOfMsgL` changes with it; then the clause needs no UID fact. Smallest; changes Go and the
  definition `rvOfMsgL` (`HistoryRevs`' spec vocabulary, `Spec/.../rvOfMsg.lean`).
- (c) drop the clause from `OutRevsBelow` for the UID branch: `RecBelow`/`HistoryRevs` still record
  `rvOfMsgL`, so the cache's bound breaks; not recommended.
Recommendation: (b).

### Handoff K10-22 (START HERE)

1. Branch `k12a/2026-11-29`, head `807d11615b` + this notes commit; no Lean change since K10-21's build of record.
2. Waiting on the coordinator's choice among (a)/(b)/(c) above. Then plan items 2 (model lemma; with (b), the
   UID branch's `rvOfMsgL` is `0`), 1, 3, 4, 5 as in K10-20's list.
3. No premise of an exported spec has changed; `Serve.spec`'s text is unchanged.

## K10-23 (2026-11-30): option (b) applied (`rvOfMsg` reads only the RV branch); plan item 2 started

Decided by etcd-grove-03 (2026-11-30): K10-22's option (b).

**Reachability (checked first).** `rvOfMsg` is called only by `HistoryRevs` (export.go), and `HistoryRevs` only
by `Seeded.NoForeign` (export.go, a function no Go program calls; its Lean result feeds only `k8s.dist`'s
`StoreCheck`/`Results`) and by `examples/k8s/dist/store.go` (`RunStore`'s check), besides tests (`grep` of every
non-test `.go` under `examples/`). The single-process program (`examples/k8s/all`, `k8s_robust_single_process`'s
`k8sProgram`) imports `k8setcd3` but reaches neither; nothing under `Proof/.../k8s/all` names them. So the
change touches only the distributed program's behaviour, and that only on a message holding the pattern
outside the RV branch, which the deployment never produces (2-byte UIDs): `HistoryRevs`' result is unchanged on
every history the deployment makes.

**Go diff** (`examples/k8s/etcd3/export.go`; new test `rvofmsg_test.go`, `TestRvOfMsg`: the RV branch reads 7,
a UID message whose stored UID is `rvPatL ++ [0xff × 8]` (K10-22's case) reads 0, `""` reads 0):
```
-// rvOfMsg is the resource version a failed precondition's message names (preMsg), or 0.
+// rvOfMsg is the resource version a failed resource-version precondition's message names (preMsg's
+// second branch), or 0. A message that does not start as that branch's is 0: ... (K10-22).
 func rvOfMsg(msg string) uint64 {
+	const h = "Precondition failed: ResourceVersion in precondition: "
+	if len(msg) < len(h) || msg[0:len(h)] != h {
+		return 0
+	}
 	const p = "ResourceVersion in object meta: "
```
`go vet` + `go test -count=1` of `examples/k8s/etcd3` (374s) and `examples/k8s/dist` (its own module): pass.
`etc/goose.py --project k8s-apiserver --perennial /shared/perennial-f5be43244`: one file (`Code/.../k8s/etcd3.lean`,
`rvOfMsg.impl`); `--check`: up to date.

**Vocabulary, before → after** (`HistRevsDefs`; `rvOfMsg.spec`'s and `HistoryRevs.spec`'s texts unchanged, they
name `rvOfMsgL`):
- before: `def rvOfMsgL msg := match (List.range msg.length).find? (rvPatL <+: msg.drop ·) with | none => 0 | some i => (parseRVD (msg.drop (i + 32))).getD 0`
- after: that body is `rvFindL msg`, and `def rvOfMsgL msg := if preRVHeadL <+: msg then rvFindL msg else 0`.
- New lemmas: `rvOfMsgL_preMsgL_uid` (UID branch: `rvOfMsgL (preMsgL x o) = 0`, whatever `o.UID'` holds),
  `rvOfMsgL_preMsgL_cases` (`0` or `o.ResourceVersion'`, given `x.PreRV'` shorter than the pattern).
  `rvOfMsgL_preMsgL` keeps its statement. `rvOfMsg.wp_proof`: the guard's two cases added; the loop's lemmas
  renamed `rvFindL_none`/`rvFindL_some`. `StoreDo`'s zero-output case: `rvFindL`, `ite_self` added to its `simp`.
- Checked (`lean-check -a`, 0 errors): `HistRevsDefs`, `rvOfMsg`, `HistoryRevs`, `Calls`, `StoreDo`.

With (b), plan item 2's `rvOfMsgL y.ErrMsg'` clause needs no UID fact: on `invalidOutL`'s precondition answers
it is `rvOfMsgL_preMsgL_cases`, so `0` or the stored object's revision (`≤ ks.rv`).

### Handoff K10-23 (START HERE)

1. Branch `k12a/2026-11-29`, head `86fa4a7df4` (option (b)) + this notes commit. Build of record `86fa4a7df4`:
   fk-lean1, the 33 `etc/importers.py --leaves` of the changed files (incl. `k8s.all.TopLevelRobustness`,
   `k8s.etcd3.Results`, `k8s.dist.Results`), exit 0, 0 errors, 13338 jobs; log `/shared/tmp/k10/build-k10-23.log`. No premise or exported statement changed; `Serve.spec`'s text unchanged; the single-process program
   does not reach `rvOfMsg` (above).
2. Next: plan items 2, 1, 3, 4, 5 (K10-21's list), none started in Lean beyond `rvOfMsgL_preMsgL_cases`.
   Item 2 (pure, `etcd3/Inv` or a new defs module beside it): for `ks` whose item revisions are `≤ ks.rv`,
   `OutRevsBelow (ks.rv + 2) x (kStep eD eU x ks).2`, case by case on `kStep` (Inv.lean:118) and `lOut`
   (Inv.lean:153); the precondition answers (`invalidOutL`, `Err = 5`) by `rvOfMsgL_preMsgL_cases`, the
   `preMsgL x o` clause by `rvStr` injectivity (both branches name `o`), `PreRV'.length < 32` from `RawOK`'s
   / `RevsFrom`'s `≤ 8`.
3. Stopped at the context budget (the coordinator's stop); no uncommitted work.

## K10-24 (2026-11-30): plan item 2 (the pure model lemma) done; items 1, 3-5 not started

**Done (commits `0afa3f4301`, `554585e6f6`; new defs module `etcd3/OutRevsModel.lean`, `lean-check -a`: 0 errors):**
- `outRevsBelow_kStep eD eU x ks (hrv : ks.rv + 1 < 2^64) (hits : ∀ k it, ks.items k = some it → it.rv ≤ ks.rv)
  (hpre : x.PreRV'.length < rvPatL.length) : OutRevsBelow (ks.rv + 2) x (kStep eD eU x ks).2`.
- `outRevsBelow_kStep_abs c σ eD eU x B (hwf : kvWf c σ) (hB : (c.abs σ).rv + 2 ≤ B) (h64 : B ≤ 2^64) hpre`:
  the same at a firing's state (`abs_items_rv_le`: items' revisions `≤` from `KWf`'s mod revisions).
- Helpers: `outRevsBelow_of_fields` (no list, no events: the four revision fields suffice), `RespBelow` /
  `outRevsBelow_outOf` (per store response), `preD_msg` (a failed precondition's message is
  `preMsgL x (o.toObj (W64 r))`), `rvOfMsgL_preD_lt`, `outRevsBelow_mono`, `rvOfMsgL_nil`, `uint_nat_w64_nat`.
- No spec changed: `Serve.spec`, `runWatchD.spec`, the families: **text unchanged** (no before/after yet).

**Found: `hpre` is not available in `Serve`.** `Serve.spec`'s premise `kInOk` gives `GenInA x ∧ FloorOk`, and
neither `GenIn`/`InOk` nor `GenInW` bounds `x.PreRV'.length` (only `RevsFrom`, `Gen`'s, does: `≤ 8`). Not a false
step: both clauses that used `hpre` hold for any `PreRV'`, but need two new pure lemmas (replace `hpre` by them):
- `rvOfMsgL_preMsgL_cases` without `hl`: on the RV branch the first match `i` is `≤ real := 54 + |P| + 2`; if
  `i = real` it is `o.RV` (as now); if `i < real - 8` the rest `drop (i+32)` has length `real - i + |rvStr| > 8`, so
  `parseRVD` is `none` and the result `0`; `real - 8 ≤ i < real` is excluded per position exactly as
  `rvOfMsgL_preMsgL`'s loop does (`preRVHead_noPat`, `not_rvPat_prefix_comma` with `|drop m P| ≤ 6`, `sep_noPat`).
- `preMsgL_rv_eq`: `preMsgL x o = preMsgL x o'` and `o` on the RV branch → `o'` on the RV branch (the UID branch
  differs at byte 21) and `o.RV = o'.RV` (cancel the common prefix, `rvStr_inj`). Then `RespBelow`'s `invalidObj`
  case states the `preMsgL` clause directly (for the stored object) instead of deriving it from `rvOfMsgL`.

### Handoff K10-24 (START HERE)

1. Branch `k12a/2026-11-29`, head `554585e6f6` + this notes commit. `OutRevsModel` checks (`lean-check -a`); no
   build of record since K10-23's (`86fa4a7df4`): the new module is imported by nothing yet.
2. Next, in order: (a) the two lemmas above, then drop `hpre` from `outRevsBelow_kStep(_abs)`; (b) item 1: the
   families' posts (`createD_k8sAu1D`/`rwD_k8sAuRWD`/`getD_maker` in `dist/CallD.lean`, from `createD_au` etc. in
   `StoreFire`/`StoreRW`/`StoreRead`) gain `⌜OutRevsBelow (2^61) x (kStep … (c.abs σ)).2⌝` beside `ansOk c (…)`,
   from the step fact (`σ.rev - σ₀.rev + 1 < receiptBound GF`), `kInvD`'s `HbD` and `kvWf c σ`
   (`(c.abs σ).rv = σ.rev`: check `linkv.absSt`'s `rev`); lists the same for `lOut x σ` (not written: items from
   `kListL`, `decItemRVsL_encItemsL`); (c) `runWatchD.spec`'s post; (d) `otherL`/unknown (as `unkSO_post`);
   (e) `Serve.spec`'s post. `storeRevBound` (`dist/RunStoreDefs`, `2^61`) is not reachable from the Spec: state
   `2^61` there or move the abbrev to a defs module.
3. No premise or exported statement changed; no axiom, sorry or trusted text.

## K10-25 (2026-11-30): `hpre` gone; the model bound at a firing's next state; the families not started

**Done (commits `b6841c05ed`, `a5adad20e7`; `lean-check -a`: `HistRevsDefs`, `OutRevsModel` 0 errors):**
- `HistRevsDefs`: `rvOfMsgL_preMsgL_rv` (RV branch, **any** `PreRV'`: the pattern's first match is the object's
  own, or more than 8 bytes before it, so the rest does not parse, `0`; in between `rvPat_not_at`),
  `preMsgL_rv_app`, `not_preRVHead_uid`, `preMsgL_rv_eq` (equal messages, `o` on the RV branch → `o'` too, same
  revision). Internal statement change, before → after:
  - before: `rvOfMsgL_preMsgL_cases (x o) (hl : x.PreRV'.length < rvPatL.length) : rvOfMsgL (preMsgL x o) = 0 ∨ … = o.ResourceVersion'`
  - after: `rvOfMsgL_preMsgL_cases (x o) : rvOfMsgL (preMsgL x o) = 0 ∨ … = o.ResourceVersion'` (only `OutRevsModel` used it).
- `OutRevsModel`: `hpre` dropped from `outRevsBelow_kStep`/`_abs` (and `outRevsBelow_of_fields`/`_outOf`, which take
  the `preMsgL` clause as `hpm` / `MsgBelow B x m` instead; `rvOfMsgL_preD_lt` → `msgBelow_preD`). New:
  `outRevsBelow_kStep_next`: `OutRevsBelow ((kStep eD eU x ks).1.rv + 1) x (kStep …).2` (a write that takes effect
  answers at the new revision, everything else at or below the old), and `outRevsBelow_kStep_post c σ σ' … B
  (hwf : kvWf c σ) (hrv : σ.rev + 1 < 2^64) (habs : c.abs σ' = (kStep … (c.abs σ)).1) (hB : σ'.rev + 1 ≤ B)`.
- No spec changed (`Serve.spec`, `runWatchD.spec`, the families: text unchanged); no premise, axiom, sorry.

**Why `_post`, not `_abs` (found):** `outRevsBelow_kStep_abs` needs `(c.abs σ).rv + 2 ≤ 2^61`. A firing's update
(`kvPfxP_au1HG`, `createD_au`/`rwD_au`) has `σ.rev - σ₀.rev + 1 < receiptBound GF` and `kInvD`'s `HbD : σ₀.rev +
receiptBound GF ≤ 2^61`, so `σ.rev + 2 ≤ 2^61`: enough. But a read's (`kvPfxP_readAuHTRW`: `rwD_hand`, `getD_read_au`)
has only `σ.rev - σ₀.rev < receiptBound GF`, i.e. `σ.rev + 1 ≤ 2^61`. There the step is the identity
(`Hid`/`handD`; a `Get`'s `kStep` is `(ks, …)`), so `_post` with `σ' = σ` gives it.

### Handoff K10-25 (START HERE)

1. Branch `k12a/2026-11-29`, head `a5adad20e7` + this notes commit. Build of record: fk-lean1 at `a9fe6ba13c`, the 12 `etc/importers.py --leaves` targets (incl. `k8s.all.TopLevelRobustness`, `k8s.dist.Results`, `k8s.etcd3.Results`): exit 0, 0 errors, 13021 jobs, `/shared/tmp/k10/build-k10-25.log`.
2. Next, item (b) of K10-24's list, the families' posts (all in one commit: `Serve.lean` names the families' `Q`
   texts at lines ~489/499/544/553/599/608/651, so it must follow):
   - `createD_au` (`StoreFire`:220): post `(contAt … ∗ ansOk c (kStep …).2 ∗ ⌜OutRevsBelow (2^61) x (kStep … (c.abs σ)).2⌝)`;
     in the proof keep `Hpre`'s 5th component (now `-`) and use `outRevsBelow_kStep_post c σ (kvOpStep op σ)` with
     `habs'`, `hwσ`, `kvRoom_two hroom`, `HbD`, `etcd_authlease.kvOpStep_rev_le_succ op σ`.
   - `rwD_cb` (`StoreRW`:62): add to its callback's pure pre `(f σ).rev + 1 ≤ 2^61` (internal; callers: `rwD_au`
     from `HbD` + its 5th component + `kvOpStep_rev_le_succ`; `rwD_handCb`/`pendD_handCb` (f = id) from a new
     conjunct `σ.rev + 1 ≤ 2^61` in `rwD_hand`'s `Hh` pre, which `rwD_hand` has: `HbD` + `kvPfxP_readAuHTRW`'s last
     conjunct, now dropped by its `replace Hpre`). In the lin branch: `_post` with `σ' = f σ`, `hlin`.
   - `rwD_au`, `rwD_handCb`, `rwD_k8sAuRWD`, `createD_k8sAu1D`: the same conjunct in their posts.
   - `getD_maker`: the conjunct goes into `getCallD`'s disjunct (`StoreRead`:170) where `ansOk_read` is made
     (`getD_read_au`, ~line 250): `_post` with `σ' = σ` (`kStep`'s Get is `(ks, …)`), bound from the read's
     `σ.rev - σ₀.rev < receiptBound GF` (now `-` at line 211) and `HbD`.
   - `Serve.lean`: update the `Q` texts; drop the conjunct where `ansOk` is taken (items c-e then carry it).
3. Then (c) `lOut`, (d) `runWatchD.spec`'s post, (e) other/unknown, (f) `Serve.spec`'s post (K10-24's list).

## K10-26 (2026-11-30): item (b), the families' posts, done; (c) blocked on a length bound (found)

**Done (commit `90c0a27b23`, `lean-check -a` 0 errors on `StoreFire`, `StoreRW`, `StoreRead`, `CallD`, `etcd3/Serve`):**
`StoreFire` imports `etcd3/OutRevsModel`. Internal statements, before → after (none exported; `Serve.spec`,
`runWatchD.spec` unchanged):
- `createD_au` COMM: `(contAt … ∗ ansOk c (kStep eD eU x (c.abs σ)).2) ∗ ⌜kvWf c σ ∧ …⌝ ∗ kvSeen c.γh σ` →
  `(contAt … ∗ ansOk c (kStep …).2 ∗ ⌜OutRevsBelow (2 ^ 61) x (kStep eD eU x (c.abs σ)).2⌝) ∗ ⌜kvWf c σ ∧ …⌝ ∗ kvSeen c.γh σ`
  (from `outRevsBelow_kStep_post` at `σ' = kvOpStep op σ`, the receipt bound, `HbD`, `kvOpStep_rev_le_succ`).
- `rwD_cb`: callback's pure pre `⌜l0 <+: … ∧ kvRoom σ⌝` → `⌜l0 <+: … ∧ kvRoom σ ∧ (f σ).rev + 1 ≤ 2 ^ 61⌝`
  (new internal premise; callers `rwD_au`, `rwD_handCb` discharge it); its `if ok σ || hand σ` branch
  `contAt … ∗ ansOk …` → `contAt … ∗ ansOk … ∗ ⌜OutRevsBelow (2 ^ 61) x (kStep …).2⌝`.
- `rwD_au`: the same branch of its `kvOpAu1RW` post, `contAt … ∗ ansOk …` → `… ∗ ⌜OutRevsBelow (2 ^ 61) x (kStep …).2⌝`.
- `rwD_hand`, `rwD_handCb`, `pendD_handCb`: their callback's pure pre gains `∧ σ.rev + 1 ≤ 2 ^ 61` (`rwD_hand` gives it
  from `kvPfxP_readAuHTRW`'s `σ.rev - σ₀.rev < receiptBound GF` and `HbD`); `rwD_handCb`'s post `(contAt … ∗ ansOk …)` →
  `(contAt … ∗ ansOk … ∗ ⌜OutRevsBelow …⌝)`.
- `createD_k8sAu1D`, `rwD_k8sAuRWD`: the family's `Φ σ`, `contAt … ∗ ansOk c (kStep …).2` → `contAt … ∗ ansOk … ∗ ⌜OutRevsBelow (2 ^ 61) x (kStep …).2⌝`.
- `getCallD` (def): committed disjunct `(contAt … ∗ ansOk …) ∨ dghostVar γt …` → `(contAt … ∗ ansOk … ∗ ⌜OutRevsBelow (2 ^ 61) x (kStep …).2⌝) ∨ …`
  (`getD_read_au`: `_post` at `σ' = σ = σc`); `etcd3/Serve.lean`'s `getCallD_take` post likewise; `Serve`'s spelled-out
  `Q` texts follow, and the conjunct is dropped (`%_Hob`) where `ansOk` is taken, for (f) to use.

**Found, (c) `lOut`: the list items' clause needs `(encItemsL os0).length < 2 ^ 64`.** `OutRevsBelow`'s
`∀ os, y.Items' = encItemsL os → ∀ o ∈ os, …` quantifies over every `os`, not only `itemOk` ones, so
`encItemsL_inj` does not apply. The plan that works: (i) `encItemL_prefix_rv` (copy of `Codec.encItemL_prefix`
with `itemOk` replaced by each encoding's length `< 2^64`: gives `a.RV = b.RV ∧ ra = rb`); (ii) `encItemsL_rvs_eq xs ys
(h : encItemsL xs = encItemsL ys) (hl : (encItemsL xs).length < 2^64) : xs.map RV = ys.map RV` by induction (the
second list's head length from `h`'s lengths); (iii) the decoded clause from `decItemRVsL_encItemsL` (same `hl`);
(iv) each item's revision `sint.nat v.modRev ≤ σ.rev` from `kvWfHist c σc` (`listQD` has it; `σ.store = σ.at σ.rev`;
`R = listRevL … n ≤ n ≤ σ.rev` on the non-`tooLarge` branch). The open piece is `hl`: a count bound (in-scope
keys are `wkKeysL`'s, `keysOkP`, but distinctness of `(σ.at r).kvs`' keys is needed; or `kvKeysShort`'s `< 2^41`,
not in `listQD` now) times each item's size (`encodeWith_length`: `8 + 5·255 + 2^20` from `fitsD` and `valsOkP`,
`callG.kListL_vals`). Not a false step; not started (context).

### Handoff K10-26 (START HERE)

1. Branch `k12a/2026-11-29`, head `90c0a27b23` + this notes commit. Build of record: fk-lean1 at `90c0a27b23`, the 5
   `etc/importers.py --leaves` targets of `dist/StoreFire` (`k8s.all.TopLevelRobustness`, `k8s.dist.Results`,
   `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`, `k8s.etcd3.Results`): exit 0, 0 errors, 12986 jobs,
   `/shared/tmp/k10/build-k10-26.log`. Statements of the results unchanged.
2. Next: (c) the `lOut` lemma by the plan above (decide the count bound first: `keysOkP` + key distinctness, or add
   `kvKeysShort` to `listQD`'s pure facts from `kInvD`); then (d) `runWatchD.spec`'s post, (e) other/unknown
   (`otherL`, `tooLargeL`: `outRevsBelow_of_fields`), (f) `Serve.spec`'s post: write `2 ^ 61` there (the Spec already
   imports `etcd3.Calls`, where `OutRevsBelow` is; `storeRevBound` would need a move) — decided, not yet done. In
   `Serve.lean`: `Φt` gains `⌜OutRevsBelow (2 ^ 61) x y⌝ -∗`, `hfin`'s disjunct carries it (the four `%_Hob`).
3. No premise or exported statement changed; no axiom, sorry or trusted text.

## K10-27 (2026-11-30): (c) and (e) done (pure lemmas); (d), (f) and listQD's bound not started (context)

**Count bound (decided by etcd-grove-03, route used):** `kvKeysShortP regP σc`, from `keysOkP σc`, which `listQD`'s pure
facts already carry (`StoreList.keysOkP_shortP`: the workload's keys are distinct and few). No change to `listQD` or
`kInvD` for the count, no new premise.

**Done (`OutRevsModel.lean`, now also importing `etcd3/InvP`; `lean-check -a` 0 errors):**
- (c) `encItemL_prefix_rv`, `encItemsL_rvs_eq` (equal encodings, encoding `< 2^64`: equal revision lists, no `itemOk`),
  `encItemsL_length_le`, `encItemL_toObj_length` (`≤ 2^22` from `DObj.fits` and a value `≤ 2^20`),
  `loop_items_length_le`, `outRevsBelow_listOutDriver`, `listRevL_cases`, and
  `outRevsBelow_lOut c x σ B (hwh : kvWfHist c σ) (hks : kvKeysShortP regP σ) (hv : valsOkP σ) (hB : σ.rev + 1 ≤ B)
  (h64 : B ≤ 2^63) : OutRevsBelow B x (lOut x σ)`.
- (e) `outRevsBelow_otherL`, `outRevsBelow_tooLargeL` (any `0 < B`).
No spec or internal statement changed.

### Handoff K10-27 (START HERE)

1. Branch `k12a/2026-11-29`, head: this notes commit (Lean commits `f6c4accec5` (c), the (e) commit after it). Build of
   record: fk-lean1 at `f8b24fc0e7`, the 5 `--leaves` targets of `etcd3/OutRevsModel` (`k8s.all.TopLevelRobustness`,
   `k8s.dist.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`, `k8s.etcd3.Results`): exit 0, 0 errors, 12986
   jobs, `/shared/tmp/k10/build-k10-27.log`. Statements of the results unchanged.
2. Next, in order:
   - `listQD` (`dist/StoreRead.lean`:338, internal): append `∧ σc.rev + 1 ≤ 2 ^ 61` to its pure facts (after `valsOkP σc`);
     `listD_read_au` gets it from `Hpre`'s last conjunct `σ.rev - σ₀.rev < receiptBound GF` (now dropped by `obtain
     ⟨-, he, -, hroom, -⟩`), `HbD : σ₀.rev + receiptBound GF ≤ 2^61` and `hs.kvs_rev.2`; fix the destructurings of
     `listQD`'s facts (`StoreList.listQD_pure`, `StoreListCase` 127/293, `Serve` 750 `Hw.2.2.2.1`).
   - (d) `runWatchD.spec`'s post: `⌜OutRevsBelow (2 ^ 61) x y⌝` (x is kind 5: only `y.RV'` and the non-error events'
     revisions). In `runWatchD.lean` the outputs are `wFailedOut` (no events) and `wEventsRawOut (encWEventsL wes) rsl`
     (two branches: only-Error events, trivial; the stream, `kStreamOk … σ st kes` with `watchQD`'s `Hq` at `σ`):
     needs each non-error event's object revision `≤ σ.rev` (look for a `kStreamOk` lemma on `e.rv`, through
     `forall₂ hws` and `decWEventsL_enc`) and `σ.rev < 2^61` (add to `watchQD` as above for `listQD` if absent).
     NOT scoped yet: check first that the stream's revision bound exists; if it needs new invariant content, stop.
   - (f) Spec `Serve.lean` post: add `⌜OutRevsBelow (2 ^ 61) x y⌝` beside the 200-events conjunct; `Φt` (Serve.lean:177)
     takes it; `hfin` (207) takes `⌜OutRevsBelow (2^61) x y⌝` as a pure hypothesis; arms: the four `%_Hob`
     (521/577/635/707), otherL arms (292…470: `outRevsBelow_otherL`, after `plainOut`: check `OutRevsBelow` is invariant
     under `plainOut`/`setRaw`, it reads no `Raw'`), the list arm (782: `outRevsBelow_lOut` at `σc` from `listQD`, then
     `lOut_sameL`, `Hy`), the watch arm (from (d)).
3. No premise or exported statement changed; no axiom, sorry or trusted text.

## K10-28 (2026-11-30): listQD's bound, (d) and (f) done

**(1)** `listQD`'s pure facts end `∧ valsOkP σc ∧ σc.rev + 1 ≤ 2 ^ 61` (`listD_read_au`: from `Hpre`'s receipt conjunct,
`HbD` and `hs.kvs_rev.2`, as `getD_read_au`); `StoreList.listQD_pure` passes the first five on. Commit `2f78099e10`.

**(d) scoping.** No lemma bounded a stream event's revision from above (`WatchFromL`/`watchFromL_of_kStreamOk` give
lower bounds; `kRawTail_revOk`/`kRawIdealL_revOk` are at the raw level, which `runWatchD` does not see). The facts
were all there, internal: `KTail`'s `r ≤ σ.rev`/`p ≤ σ.rev`, `kRangeEvsL_mem` + `sint_nat_W64_le` for the tail's
events, `kStreamRel`'s `forceInit → st ≤ σ.rev` for the annotated bookmark, `crOk` (through `khistW_ofD`, from
`watchQD`'s `kvWfHist`/`KHistID`) for the initial events' mod revisions. Only new content: `watchQD` (dist-internal)
gains `⌜σ.rev + 1 ≤ 2 ^ 61⌝` (a separate pure conjunct; `watchD_read_au` gets it as `listD_read_au` does). No premise,
nothing visible outside k8s/dist and etcd3. New lemmas (`etcd3/runWatchD.lean`): `sint_nat_le_uint_nat`, `kEvOfL_rv`,
`kTail_rv_le`, `kIdealL_rv_le` (every ideal-stream event `≤ σ.rev`), `outRevsBelow_wFailed`, `outRevsBelow_wEvents`.
Commit `810b95541d`.

**(f)** `Serve.lean`: `outRevsBelow_plain'` (it reads no `Raw'`); `Φt` takes `⌜OutRevsBelow (2^61) x y⌝`; `hfin`'s right
disjunct carries it (its left, `plainOut y = otherL`, gives it by `outRevsBelow_otherL`), so the five otherL arms are
unchanged; the four `%_Hob` arms and the list arm (`outRevsBelow_lOut` at `σc` from `listQD`, `lOut_sameL`) prove it;
the watch arm passes `runWatchD`'s. Commit `bd93ba5fad`.

**Posts, before → after** (stronger posts only, no premise changed):
- `runWatchD.spec`: `Φ #(boxOut y) ∗ ⌜y.WFailed' = false → … ≤ 200⌝ ∗ threadTok` →
  `Φ #(boxOut y) ∗ ⌜y.WFailed' = false → … ≤ 200⌝ ∗ ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗ threadTok`.
- `Serve.spec`: `… ∗ ⌜x.Kind' = W64 5 → y.WFailed' = false → … ≤ 200⌝ ∗ (⌜x.Kind' ≠ W64 5 ∧ …⌝ -∗ cachedObjOk c (objOfL y))
  ∗ threadTok` → the same with `⌜OutRevsBelow (2 ^ 61) x y⌝ ∗` after the 200-events conjunct.
- Internal: `listQD`'s facts (+ `σc.rev + 1 ≤ 2 ^ 61`), `watchQD` (+ `⌜σ.rev + 1 ≤ 2 ^ 61⌝`).

### Handoff K10-28 (START HERE)

1. Branch `k12a/2026-11-29`, Lean commits `2f78099e10` (1), `810b95541d` (d), `bd93ba5fad` (f), each `lean-check -a`
   0 errors (StoreRead, StoreList, StoreListCase, StoreWatch, etcd3/Serve, runWatchD). Build of record: fk-lean1 at
   `fa04236f88`, targets `k8s.all.TopLevelRobustness`, `k8s.dist.Results`, `k8s.dist.RunStoreLinked`,
   `k8s.dist.StoreDoOk`, `k8s.etcd3.Results` (the `--leaves` of StoreRead, plus StoreDoOk): exit 0, 0 errors, 12986
   jobs, `/shared/tmp/k10/build-k10-28.log`. Statements of the results unchanged.
2. Next: `Serve.spec`'s new conjunct is to be carried to `Record` (`RunStoreDefs.lean`'s header: over `remote.Serve`/
   `remote.Do` and the codec), K10's plan.
3. No premise or exported statement changed; no axiom, sorry or trusted text.

## K10-29 (2026-11-30): the client side already carries `OutRevsBelow`; `srvAnsOk` fixed to `Serve.spec`'s form

**What was there.** The client half of the chain was already threaded before this session: `storeDoOk`'s post has
`⌜OutRevsBelow storeRevBound x so.Out'⌝`; `storeDoOk_of_Do`/`storeDoOk_of_StoreCodec` (StoreDoOk) prove it from
`Do.spec_svc` given the server side's facts as hypotheses `Hsrv : srvOk x oc o ⊢ srvAnsOk c g0 x oc o` and `Hunk`;
`srvAnsOk`/`soFacts`/`ansPost` (StoreDo) carry `OutRevsBelow` of the far output `y`, and it crosses the wire by
equal plain fields (the far `ovAt`'s `SOut.ofOut y o.Compacted = o`, the dialer's `ovRcv`, `ofOut_plain`,
`ansPost_plain` with `of_plain`: `OutRevsBelow` reads only plain fields); the unknown answer's zeros have it
(`unkSO_post`); `RunStore` passes it to `Record` (`wp_Record … storeRevBound x so.Out' Hob`, three sites). PendD/PendRel
need no revision bound (their liveness is `NoWrap`, from `Serve`'s atomic post).

**The defect found (internal).** `srvAnsOk` said `oc = boxOut y` (the committed answer is the far output itself), but
`Serve.spec`'s post gives only `∀ s, step s (boxIn x, boxOut y) = step s (boxIn x, o)`: `Hsrv` could not have been
discharged from `Serve.spec`. Fixed (commit `5d5d95f1c8`), before → after:
- `srvAnsOk c g0 x oc o`: `∃ y, ⌜oc = boxOut y ∧ SOut.ofOut y o.Compacted = o⌝ ∗ ioOk (boxIn x) oc ∗ …` →
  `∃ y, ⌜SOut.ofOut y o.Compacted = o⌝ ∗ ⌜∀ s, step s (boxIn x, boxOut y) = step s (boxIn x, oc)⌝ ∗
  ioOk (boxIn x) (boxOut y) ∗ …` (the rest unchanged). `srvAnsOk_soFacts` follows (ansPost's step conjunct is it).
- New `srvAnsOk_of_serve`: `Serve.spec`'s post conjuncts at `y` (step at `oc`, `ioOk`, 200 cap, `OutRevsBelow (2 ^ 61)`,
  cache fact) with the far `ovAt` fact and the `Compacted` provenance (a pure premise: not in `Serve`'s post, K10-17's
  hard stop) give `srvAnsOk`. So `OutRevsBelow` runs end to end from `Serve.spec` to `Record`, modulo that provenance.

No exported spec changed (`storeDoOk`, `RunStore.spec`, `Serve.spec`, `Record.spec`: text unchanged); no axiom, `sorry`
or trusted text.

**Left for the far op (`storeOp_svcOp`, StoreNode's, K12b):** instantiate `srvOk := srvAnsOk c g0` (`Hsrv` = refl)
and prove the op from `Serve.spec` with `srvAnsOk_of_serve`; the `Compacted` provenance (K10-17); and `factsOf`/`Hunk`
for the no-commit/landing firings, where `soFacts` needs the far output's step equal to `ouOf x`'s (true for an `EOther`
write's error by `ansOf`; for a failed watch it needs the failed output's plain fields to be `unkSO`'s, which
`Serve.spec` does not state: check before relying on it).

### Handoff K10-29 (START HERE)

1. Branch `k12a/2026-11-29`, Lean commit `5d5d95f1c8` (StoreDo, StoreDoOk `lean-check -a` 0 errors).
2. Build of record: fk-lean1 at `5d5d95f1c8`, targets `k8s.dist.StoreDoOk` (the only `--leaves` of StoreDo),
   `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.Results`, `k8s.dist.RunStoreLinked`: exit 0, 0 errors,
   12986 jobs (StoreDo compiled by Lake for the lean-check of StoreDoOk in the same host worktree, StoreDoOk here),
   `/shared/tmp/k10/build-k10-29.log`. Statements of the results unchanged.
3. Next: the far op (above), or K10-17's `Compacted` provenance once `gap1-compacted` lands.

## K10-30 (2026-11-30): `Hunk` from the server side; `Serve.spec`'s post gains "a unary answer is no failed watch's"

**The question (K10-29's open item).** For a firing that commits no answer, the near side's lintest commits
`ouOf x = boxOut (unkSO x).Out'` (`pendD_choice`), and `Hunk` must give, from the far side's facts of a decoded
`IsUnknown` answer `o`, `soFacts c g0 x (ouOf x) o`: some Go output with `o`'s plain fields whose model step is
`ouOf x`'s, with `storeIoOk`, `OutRevsBelow`, the cap, the cache fact.

**What a failed watch's output is.** In Go exactly `unkSO`'s: `runWatch` returns `Output{WFailed: true}` on a
skipped or failed watch (`examples/k8s/etcd3/watch.go`), all other fields zero. But `soFacts` does not need the
plain fields to be `unkSO`'s, only the step: the model observes a watch's answer (`isObs`), and `watchOkL` passes
every failed watch, so two failed-watch answers that are not `EOther` errors step alike at every state
(`pstep_watch_failed`, `step_ouOf`); a watch never answers `EOther` (`storeIoOk`, from `ioOk`). A unary `EOther`
error steps as `.err`, as `unkSO`'s (`ansOf`). So `runWatchD.spec` needs nothing more.

**What was missing.** An `IsUnknown` answer is `Err = 4 ∨ WFailed`: a unary answer with `WFailed` set and no
`EOther` would step as `.ok`, not as the unknown answer's `.err`, and nothing in `Serve.spec`'s post excluded it.
Added (post only, premises unchanged): `⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝`, proved in `Serve.wp_proof`
(every unary output has the plain value of `otherL`, a `kStep` output or `lOut`, none with `WFailed`:
`kStep_wfailed'`, `lOut_wfailed'`, `outOf_wfailed'`, `wfailed_plain'`; `hfin`'s rawOk disjunct carries it).
`srvAnsOk` carries it too (`srvAnsOk_of_serve` takes it), and **`srvAnsOk_unk`**: `srvAnsOk c g0 x oc o ⊢
⌜isUnk o⌝ -∗ soFacts c g0 x (ouOf x) o`, so `Hunk` holds for `factsOf x o := ∃ oc, srvAnsOk c g0 x oc o` (the
far op instantiates it, K12b).

Before → after, `Serve.spec`'s post: `… ∗ ⌜x.Kind' = 5 → y.WFailed' = false → … ≤ 200⌝ ∗ ⌜OutRevsBelow (2 ^ 61) x y⌝
∗ …` → `… ∗ ⌜x.Kind' = 5 → y.WFailed' = false → … ≤ 200⌝ ∗ ⌜x.Kind' ≠ 5 → y.WFailed' = false⌝ ∗ ⌜OutRevsBelow
(2 ^ 61) x y⌝ ∗ …`. `runWatchD.spec` unchanged. No axiom, `sorry` or trusted text; no top-level statement changed.

### Handoff K10-30 (START HERE)

1. Branch `k12a/2026-11-29`, Lean commit `afd4f12450` (Serve, StoreDo, StoreDoOk `lean-check -a` 0 errors).
2. Build of record: fk-lean1 at `afd4f12450`, targets `k8s.all.TopLevelRobustness`, `k8s.dist.Results`,
   `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`, `k8s.etcd3.Results` (`etc/importers.py --leaves` of the Serve spec
   and proof and StoreDo): exit 0, 0 errors, 12986 jobs (Serve and StoreDo compiled by Lake for the lean-checks in the
   same host worktree), `/shared/tmp/k10/build-k10-30.log`. Statements of the results unchanged.
3. Next: the far op (`storeOp_svcOp`, K12b): `srvOk := srvAnsOk c g0`, `factsOf x o := ∃ oc, srvAnsOk c g0 x oc o`
   (`Hsrv` = refl, `Hunk` = `srvAnsOk_unk`), from `Serve.spec` with `srvAnsOk_of_serve`; then K10-17's `Compacted`
   provenance once `gap1-compacted` lands.

## K10-31 (2026-11-30): lean merged (902ce08945 + hraft H1 = 81ad9d4273); the provenance's bottom drafted, not checked

**Merge.** `git merge refs/remotes/gh/lean` (81ad9d4273) committed clean as `1d2ddc52af`: no conflicts; the merge
drivers kept ten entries on STATUS's line and appended the older ones to `status-history.md` (only additions vs
lean, 20167 lines ≥ both sides). Build of the leaves (fk-lean1): see "Builds" below.

**Packet §7.9** gains coordinator-E's decision (02:49Z): F1's wrap-free premise is an optional cleanup, not pending.

**The provenance, drafted (uncommitted, never checked: context stop):** patch `/shared/tmp/k10/k10-31-provenance-wip.patch`
(`git apply`). The bottom of K10-17's chain, posts only:
- `k8s.rangeErrSound` (`client/v3/kubernetes/Defs.lean`) gains the compacted half
  `□ (⌜d = compactedDesc⌝ -∗ ⌜Is-cond⌝ -∗ ∃ R σ crev, □ Q R σ ∗ ⌜crev ≤ σ.rev ∧ sint.Z o ≤ σ.rev ∧
  sint.Z (rangeRev (W64 σ.rev) o) < crev⌝)` (C1's premise verbatim) and a lemma `rangeErrSound_mono` (move to `Q'`).
- `futureΨ` (`KvGetFuture.lean`) gains the compacted conjunct; `rangePre_VF` discharges C1's compacted arm with it;
  `kvGetFuture.law_of_specG` gives the new half (`compactedDesc ∈ handlerDescs`). `kvGetFuture.law`'s text is
  unchanged (it names `rangeErrSound`).
- In process: `View.lean` from `rangeErrReply_compactedV … (Or.inr hs)`. Transports: `Client__ListV`, `Client__GetV`,
  `store__getList` (via `rangeErrSound_mono`; its `readErrIs` keeps the future half: `icases … -`).

**Plan (next), up K10-16's (a) chain:** check the patch (lc.sh on Defs, KvGetFuture, View, Client__ListV/GetV,
store__getList; then `etc/importers.py --uses rangeErrSound`); then `readErrIs` + `listReadError` + `GetList`'s
`listErr` arm carry the C1 fact at the read's revision (raw, `∃ R σ crev, □ Q R σ ∗ …`); "revision ≠ 0" needs
`σ.rev < 2^63` (F1), available where `Q` is concrete: the dist store's read updates carry `kvRoom σ` (`CallD.lean`
172-243, `RevBoundD`), so derive it in `call.specG`'s `EOther` arm as `rawCompOk x y.Raw'`; then `compacted.spec`,
`Serve.spec`'s conjunct, and `srvAnsOk_of_serve` without `hcp`.

### Builds

Build of record: fk-lean1 at `1d2ddc52af`, targets (`Proof.github_com.mit_pdos.etcd_grove.examples.` +) `k8s.all.TopLevelRobustness`,
`k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.CompactorLinked`, `k8s.compactor.DistLinked`,
`etcd.dist.TopLevelRobustness`, `k8s.dist.StoreDoOk`, `k8s.dist.TopLevelWitness`, `k8s.dist.EtcdClientDistLinked`: exit 0,
13945 jobs, 2298 s, no breaks to fix; log `/shared/tmp/k10/build-k10-31-merge.log`.

### Handoff K10-31 (START HERE)

1. Branch `k12a/2026-11-29`: merge `1d2ddc52af`, notes commit after it. Lean unchanged since the merge.
2. Next: the plan above, starting with `/shared/tmp/k10/k10-31-provenance-wip.patch`.

## K10-32 (2026-11-30): plan step (1) done and built (`rangeErrSound`'s compacted half); step (2) drafted, not checked

**Step (1), commit `b890a11ae0`** (K10-31's patch, one fix: `store__getList` instantiates `rangeErrSound_mono`'s
`Q` with `_`). Posts only, no premise, no top-level or trusted text touched; the single-process proofs re-prove
unchanged. Spec change (`k8s.rangeErrSound`, `client/v3/kubernetes/Defs.lean`), so every post naming it
(`Client.List/Get.specV`, `Client.List/Get.spec`, `kvGetFuture.law`, `store.getList`'s inputs):
- before: `∃ d, descIs err d ∗ □ (d = futureRevDesc -∗ isCond -∗ ∃ R σ, □ Q R σ ∗ ⌜σ.rev < o⌝)`
- after: the same `∗ □ (d = compactedDesc -∗ isCond -∗ ∃ R σ crev, □ Q R σ ∗ ⌜crev ≤ σ.rev ∧ o ≤ σ.rev ∧
  rangeRev(σ.rev, o) < crev⌝)` (C1's premise). New lemma `rangeErrSound_mono`. `futureΨ` gains the same conjunct.
Build of record: fk-lean1 at `b890a11ae0`, the 24 leaves of the changed files (`/shared/tmp/k10/k10-32-leaves.txt`:
incl. `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`,
`k8s.dist.EtcdClientDistLinked`; no etcd-dist/putget leaf imports the changed files): exit 0, 13118 jobs, 335 s;
log `/shared/tmp/k10/build-k10-32-a.log`.

**Step (2), drafted, NEVER CHECKED (context stop): `/shared/tmp/k10/k10-32-step2-wip.patch`** (`git apply`):
- `readErrIs` (`ListDefs.lean`) gains `rangeErrSound`'s compacted half at `rev`; `store__getList` keeps it
  (`#Hrs2c` instead of `-`). New defs `compRead rev Q` (= `∃ R σ crev, □ Q R σ ∗ ⌜C1 at rev⌝`).
- `interpretListError.spec`'s post: `listErrF c e ∗ ⌜e = err ∨ ∃ y, err = mkOk EtcdError #y ∧ y.desc' =
  compactedDesc⌝` (proof: `descIs_etcdError_eq` on rpctypesInit's `ErrCompacted` description; may need
  `EtcdError.TypeAssumptions` in scope); `syncPaginated` drops the new conjunct.
- `store.listReadError.spec`'s `listErr c e` arm: `listErr c e ∗ (kClientErr e ∨ compRead withRev Q)` (the
  kClientErr arm is `.plain`, so not `Expired`, by `clientErrPlain_holds` + `apiErrAt_plain_status_excl` in k8s/etcd3).

### Handoff K10-32 (START HERE)

1. Branch `k12a/2026-11-29` at `b890a11ae0` + this notes commit; step (1) built. Lean not merged again.
2. Next: apply `/shared/tmp/k10/k10-32-step2-wip.patch`, lc.sh `-a` on ListDefs, getList, interpretListError,
   listReadError, syncPaginated; fix; commit.
3. Then `pagesOk`'s error-yield clause (`ListDefs.lean` ~505: `listErr c e` → `listErr c e ∗ (kClientErr e ∨
   (⌜o = none⌝ ∗ compRead rev0 Q) ∨ ⌜o ≠ none⌝ …)`: a later page reads at the pinned `R`, a paged list), its
   prover `pagedChunks` and its consumer `GetList`, then `GetList.spec`'s `listErr` arm; `call.specG`'s `EOther`
   `rawCompOk` (`σ.rev < 2^63` from the dist read updates' `kvRoom σ`); `compacted.spec`; `Serve.spec`'s conjunct;
   `srvAnsOk_of_serve` without `hcp` (K10-14/K10-16 texts).

## K10-33 (2026-11-30): plan steps (1)-(2) done (the list chain carries the compacted provenance to `GetList.spec`)

**Commit `2fa54e24c8`** (K10-32's patch, two fixes: `interpretListError`'s `obtain ⟨x, hx⟩`; `pagedChunks` drops
the new conjunct). Posts only:
- `readErrIs` (defs): gains `rangeErrSound`'s compacted half at `rev`. New `compRead rev Q` (= `∃ R σ crev, □ Q R σ ∗
  ⌜crev ≤ σ.rev ∧ rev ≤ σ.rev ∧ rangeRev(σ.rev, rev) < crev⌝`).
- `interpretListError.spec` post: before `listErrF c e`; after `listErrF c e ∗ ⌜e = err ∨ ∃ y, err = mkOk EtcdError #y ∧
  y.desc' = compactedDesc⌝`.
- `store.listReadError.spec` post, `listErr` arm: before `listErr c e`; after `listErr c e ∗ (kClientErr e ∨ compRead
  withRev Q)`.
Build: fk-lean1 at `2fa54e24c8`, 16 leaves (`/shared/tmp/k10/k10-33-leaves.txt`): exit 0, 13095 jobs, 271 s
(`/shared/tmp/k10/build-k10-33-a.log`).

**Commit `4000c15d1b`.** New `listErrSrc err rev lim Q := kClientErr err ∨ compRead rev Q ∨ ⌜0 < sint.Z lim⌝` (defs).
- `pagesOk` error clause: before `… ∨ listErr c e`; after `… ∨ (listErr c e ∗ listErrSrc e rev0 lim0 Q)`.
- `store.GetList.spec` post, error arm: before `listErr c err ∗ ∃ os rv cont rem, L.listAt …`; after `listErr c err ∗
  listErrSrc err (listRevL m recur lim n) lim Q ∗ ∃ …` (`lim` = `opts.Predicate'.Limit'`).
- `pagedChunks`' internal `pageInv` gains `0 < sint.Z lim0` (page 0 with more: `limN lim0 = 0` reads the whole scope),
  so a later page's error gives the third arm; page 0's gives `listReadError`'s two.
Consumers unchanged (`callG`, `StoreList` re-check: they drop the conjunct). Build of record: fk-lean1 at `4000c15d1b`,
the 16 leaves of every changed file (`/shared/tmp/k10/k10-33-leaves-b.txt`: incl. `k8s.all.TopLevelRobustness`,
`k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`): exit 0, 13095 jobs, 258 s
(`/shared/tmp/k10/build-k10-33-b.log`).

### Handoff K10-33 (START HERE)

1. Branch `k12a/2026-11-29` at `4000c15d1b` + notes. Lean not merged again.
2. Next, step (3): in `call.specG`'s `EOther` list arm (`callG.lean` ~656, `icases Hres with (⟨#Herr, -⟩ | …)`: keep
   the `listErrSrc` conjunct) prove `rawCompOk x y.Raw'` (K10-14's text): `kClientErr` → `.plain` view (not `Expired`:
   `clientErrPlain_holds` + `apiErrAt_plain_status_excl`); `compRead R0 QL` with `R0 = listRevL …`: if `R0 = 0`,
   `rangeRev(σ.rev, 0) = σ.rev` contradicts `< crev ≤ σ.rev` given `σ.rev < 2^63` (from `QL`'s `kvRoom σ`, `CallD.lean`
   172-243), else `R0 ≠ 0` gives `pastReadL` (Exact, `n ≠ 0`) or `0 < Limit`; `0 < Limit` → `pinnedReadL`. The other
   `EOther` arms (unary) are `.plain`. Then `compacted.spec`, `Serve.spec`'s conjunct, `srvAnsOk_of_serve` without `hcp`.

## K10-34 (2026-11-30): step 3 not started in Lean; STOP: (e) as planned is false (the far op cannot know `Compacted`)

Nothing in Lean changed (branch at `69ed34e0dd` + this note). Reading for step 3 found that its last piece cannot be
done in the planned form, and that the planned `rawCompOk`/`compacted.spec` (K10-14) would not serve the far op even
if proved. A design decision is needed before (a)-(d) are worth doing, since it changes what `rawCompOk` must say.

### The finding: `o.Compacted` is fixed at the op's return, before `compacted` runs

- `remote`'s op contract (`Net/Proof/.../lib/remote/Defs.lean` 976) asks the op to return `v` with `∃ o, S.ovAt v o ∗
  Φ o`; the encoder's (`Defs.lean` 890) is `{{ S.ovAt v o }} EncOut v {{ b ↦* encOut o }}`: `o` (with its flag) is
  chosen when the op returns. The store's op is `k8s.Serve(s, in)` (`examples/k8s/dist/store.go` 86); `compacted`
  runs later, inside `EncStoreOut` (`storecodec.go` 209). So the far prover must give, at the op's return, the exact
  `b` with `storeSvc.ovAt`'s `{{ True }} compacted #y.Raw' {{ RET #b; True }}` (`StoreWire.lean` 321).
- K10-14's `compacted.spec`, `{{ rawCompOk x r }} compacted #r {{ b, RET #b; ⌜b = true → past ∨ pinned⌝ ∗ … }}`,
  gives `b` only by running `compacted`; two triples of one expression give no pure fact without running it. So
  `srvAnsOk_of_serve` cannot drop `hcp` while `rawCompOk` leaves `compacted`'s answer open, and the far op (K12b) has no
  way to pick `o.Compacted` at all, `hcp` or not: this gap is K12b's as much as K10's (it exists for a watch too, where
  `hcp` is trivial because `pinnedReadL x = true`).

### What would work (proposal for the coordinator)

`rawCompOk` as a **view** that fixes `compacted`'s answer (as `apierrors.IsResourceExpired.spec` already does: its post
is `b = match w with | .status st _ => decide (st.Reason' = "Expired") | .plain => false` for every view `w`):

    def rawCompOk (x : Input) (r : Raw) (b : Bool) : IProp GF :=   -- b: what compacted(r) returns
      ⌜b = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗
      ⌜x.Kind' ≠ W64 5 → r.Events' = slice.nil⌝ ∗
      (⌜r.Err' = interface.nil ∧ b = false⌝ ∨ ∃ w, apiErrAt r.Err' w ∗ ⌜x.Kind' ≠ W64 5 → b = expiredV w⌝) ∗
      (watch: a view of r.Events'' Error events fixing the rest of b)
    compacted.spec : {{ rawCompOk x r b }} compacted #r {{ RET #b; True }}        (deterministic)
    Serve.spec's post: ∃ b, rawCompOk x y.Raw' b

Then the far op takes `o := SOut.ofOut y b`, `ovAt`'s triple from `compacted.spec` (`rawCompOk` persistent), and
`srvAnsOk_of_serve` takes `rawCompOk x y.Raw' o.Compacted` instead of `hcp` (its first conjunct). This is a post of
`Serve.spec`/`call.specG` only (no premise), but it is a different statement from the one approved in K10-14/K10-17.

### Also found (each a sub-task of step 3, whichever form is chosen)

1. **Unary `EOther` arms (b):** `errIs err otherL` carries only `notTooLarge err` (`∃ w, apiErrAt err w` with *any*
   view, `.status` included), so `call`'s four unary arms (Create ~757, Delete ~835, GuaranteedUpdate ~975, Get ~1040)
   do not know their error is `.plain`. Needed: a lemma `unkErr_plain` (`unkErr c err ⊢ apiErrAt err .plain` for the
   driver, the body of `clientErr_notTooLarge`), and each arm's `Hy` existential (`∃ y, (… ∗ errIs err0 y ∗ …) ∗ (⌜y =
   otherL⌝ ∨ …)`) gaining `apiErrAt err0 .plain` in its `y = otherL` branch, carried to the post. Not only the
   `unkErr` branch: check whether `respIs_call`'s branch can produce `otherL`.
2. **Non-`EOther` answers:** `Serve.spec`'s conjunct covers every answer, so the `rawOk` disjunct's `Raw`s (a
   `*StorageError`, the invalid and too-large `*StatusError`s, the rejection sentinels, an object with `Err = nil`)
   need a view too (`IsResourceExpired`'s precondition is `apiErrOk`; a `*StorageError` is not checked to be `.plain`;
   `compacted`'s typed-nil switch covers only nil pointers).
3. **Watch:** `Serve.spec` says nothing of a watch's `Raw.Events'`; `runWatchD.spec` would have to give the Error
   events' view (`*metav1.Status` reasons) for `b`.
4. **(a), the list arm:** as K10-33 planned (`listErrSrc`: `kClientErr` → `.plain` via (1)'s lemma; `compRead` at
   `R0 = 0` contradicts `kvRoom σ` from `QL`; `R0 ≠ 0` → `pastReadL`; `0 < Limit` → `pinnedReadL`), but its `.status`
   branch must now also fix `b = expiredV w` (true for `listErr`'s 410 view), which it does.

### Handoff K10-34 (START HERE)

1. Branch `k12a/2026-11-29` at `69ed34e0dd` + this note; no Lean change, no build.
2. HARD STOP (design step false in Lean): (e) `srvAnsOk_of_serve` without `hcp` and K12b's far op both need
   `compacted`'s answer fixed by `Serve.spec`'s post, not bounded by a triple. Coordinator: approve the view form above
   (posts of `Serve.spec`, `call.specG`/`call.spec`/`callD.spec`, `runWatchD.spec`; `compacted.spec` new; no premise),
   or another way to fix `b` at the op's return (e.g. a Go change making the op return `StoreOut`: a fork change).
3. After the decision: sub-tasks 1, 4, 2, 3 above in that order, then `compacted.spec`, `Serve.spec`, `srvAnsOk_of_serve`.

## K10-35 (2026-11-30): the decided view form started; sub-task 1's lemmas done; posts not yet changed (context)

Decided by etcd-grove-03 (2026-11-30): K10-34's view form (ledger, "2026-11-30: `compacted.spec` returns the flag
`Serve.spec`'s post fixes"). **Commit `627ef2c844`** (`etcd3/Calls.lean`, defs; new declarations only):
- `clientErr_plain`, `kClientErr_plain`, `unkErr_plain` (`c.S = driverSpec`): the client's / driver's unknown-outcome
  errors have the `.plain` view (so, by `apiErrAt_plain_agree`, no `.status` view: `IsResourceExpired` answers false).
- `expiredV w` (`IsResourceExpired.spec`'s answer on a view), `errCompOk err b := ⌜err = nil ∧ b = false⌝ ∨ ∃ w,
  apiErrAt err w ∗ ⌜b = expiredV w⌝` (persistent; `rawCompOk`'s error half), `errCompOk_plain`.

Findings (for the next agent):
- **`respIs_call` never gives `otherL`**: `outOf` maps only `.err .rvSetOnCreate` to `otherL`, which `NoOddErr` excludes.
  So the unary arms' `otherL` comes only from `unkErr` (`.plain` by `unkErr_plain`); `respIs`'s errors are in the
  `rawOk` disjunct (sub-task 2: views of `RawRel`'s error kinds).
- **The list arm's `compRead` at `R0 = 0` cannot be closed in `callG`**: `call.specG`'s `QL` hypothesis gives `kvWf …`,
  not `σ.rev < 2^63` (`kvRoom` is in `dist/CallD.lean`'s `QL`). Plan (no premise): `call.specG`'s post carries, in the
  list error arm, `b = true → past ∨ pinned` OR `∃ R σ, □ QL R σ ∗ ⌜2^63 ≤ σ.rev⌝` (from `compRead (W64 0)`:
  `rangeRev (W64 σ.rev) 0 = W64 σ.rev` and `sint.Z (W64 σ.rev) < crev ≤ σ.rev`), and `callD` closes it with its
  `kvRoom`. (Alternative: an internal premise `∀ R σ, QL R σ ⊢ ⌜σ.rev < 2^63⌝` on `call.specG`, discharged by
  `callD` and `call`; only if `call.lean`'s `QL` gives it.) `R0 ≠ 0`: `R0 = n`; Exact → `pastReadL x n`
  (`pastReadPubL`'s list arm, `n` the parsed `MinRV`, `n ≠ 0`); legacy → `0 < Limit` → `pinnedReadL`. `0 < Limit` arm →
  `pinnedReadL`. `kClientErr` → `kClientErr_plain` → `b = false`. The 410 view of `listErr` gives `b = true`.
- `compacted`'s type switch needs: a `.status` view's pointer is non-null (`l ↦□`); a typed-nil `*StorageError`/
  `*StatusError` with a `.plain` view returns `false = expiredV .plain` (no contradiction needed).

Build of record: fk-lean1 at `627ef2c844`, the 11 leaves of `Calls.lean` (`/shared/tmp/k10/k10-35-leaves.txt`: incl.
`k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`): see
`/shared/tmp/k10/build-k10-35-a.log`: exit 0, 13079 jobs, 106 s.

### Handoff K10-35 (START HERE)

1. Branch `k12a/2026-11-29` at `627ef2c844` + notes. Lean not merged. Posts unchanged so far.
2. Next, in order: (a) `call.specG`'s post gains a conjunct `∃ b, errCompOk y.Raw'.Err' b ∗ (⌜b = true → past ∨
   pinned⌝ ∨ [list only] ∃ R σ, □ QL R σ ∗ ⌜2^63 ≤ σ.rev⌝)` (and `x.Kind' ≠ 5 → Events = nil` is already there):
   unary `otherL` arms (`callG.lean` ~771/848/986/1050: `unkErr_plain` before `unkErr_errIs`, `errCompOk_plain`); list
   arm (~656: keep `listErrSrc` from `Hres`); `rawOk` arms (sub-task 2: lemma `rawOk x y ⊢ errCompOk y.Raw'.Err' false`
   per `RawRel` kind: `respRep`'s `.deep (.storageErr …)` → `.plain` view of a `*StorageError` (check `storageErrTyOk`:
   it has `Unwrap`, second `.plain` disjunct), `tooLargeE` → `.status` with reason `Timeout`, sentinels → plain leaf,
   `Err = nil`). (b) `callD.spec` resolves the list disjunct with `kvRoom`. (c) watch: `runWatchD.spec`'s Error events
   (sub-task 3). (d) `rawCompOk`, `compacted.spec`, `Serve.spec`, `srvAnsOk_of_serve`.

## K10-36 (2026-11-30): `callCompOk` and the list arm's lemma done; `call.specG` not yet changed (context)

Decided by etcd-grove-03 (2026-11-30): the list arm's revision-0 case is the post-only disjunct `∃ R σ, □ QL R σ ∗
⌜2^63 ≤ σ.rev⌝`, which `callD` closes with its `QL`'s `kvRoom`. **Commit `ec9cc6dbae`** (`etcd3/Calls.lean`, new
declarations only; imports `ExportL` now; checked with `-a`):
- `callCompOk x QL y := ∃ b, errCompOk y.Raw'.Err' b ∗ (⌜b = true → pastReadPubL x ∨ pinnedReadL x⌝ ∨ ⌜x.Kind' = 4⌝ ∗
  ∃ R σ, □ QL R σ ∗ ⌜2^63 ≤ σ.rev⌝)` (persistent): the conjunct `call.specG`'s post gains. `callCompOk_plain`.
- `listErr_comp c hc x h4 n hn QL y : listErr c y.Raw'.Err' ∗ listErrSrc y.Raw'.Err' (listRevL (matchOptL x) …
  n) x.Limit' QL ⊢ callCompOk x QL y` (the whole list error arm; via `listRev_ne0_prov`, `compRead0_big`; the
  `kClientErr` source picks the `.plain` view, `b = false`, so no exclusion lemma needed).
- `outOf_ne_otherL : NoOddErr r → outOf r ≠ otherL`.

### Handoff K10-36 (START HERE)

1. Branch `k12a/2026-11-29` at `ec9cc6dbae` + this note. Lean not merged. No spec changed yet; no build of record
   since K10-35's (the commit adds declarations only; its importers were not rebuilt).
2. Next, (a) `call.specG` (`Spec/.../etcd3/callG.lean`): post `threadTok ∗ (…as now…) ∗ callCompOk x QL y`. Proof
   (`Proof/.../etcd3/callG.lean`), the plan:
   - add `(wp_Unwrap : storage.StorageError.Unwrap.spec)` last to `call.wp_proofG` (rerun `etc/gen-link.py` for
     etcd3's Link with the manifest; `storage.StorageError.wp_Unwrap` is already in it); `public import
     ...etcd3.correctness.ErrViews`.
   - lemma `rawOk_callCompOk wp_Unwrap : rawOk x y ⊢ callCompOk x QL y`: `RawRel → flatE rr.err` (split `RawRel`),
     `.deep d` → `deepRO_plain wp_Unwrap` → `callCompOk_plain`; `.tooLarge` → `tooLargeErrIs`'s status view,
     reason `Timeout`, `expiredV = false`.
   - `call_post` gains a hypothesis `(⌜y ≠ otherL⌝ ∨ errCompOk y'.Raw'.Err' false)` (put it before the rawOk one) and
     concludes `(…) ∗ callCompOk x QL y'` (`rawOk` case: `rawOk_callCompOk`; `otherL` cases: the new hypothesis).
   - the four unary `ihave Hy` statements: first disjunct gains `∗ (⌜y ≠ otherL⌝ ∨ errCompOk err0 false)`; unkErr
     branch: `errCompOk_plain` ∘ `unkErr_plain c hc err0`; respIs branch: a wrapper of `respIs_call` adding
     `⌜outOf r ≠ otherL⌝` (`outOf_ne_otherL hodd`). `call_tail`: icases `#Hoc`; error branch frames `Hoc`; object
     branch `errCompOk` of `nil`.
   - list arms: error (~656) keep `listErrSrc` (`⟨#Herr, #Hsrc, -⟩`), `listErr_comp … hn` (`y.Raw'.Err' = err0` by
     the setRaw); `list_tl`/`list_ok`: split off `callCompOk` from the final `rawOk` (`rawOk_callCompOk`).
   (b) `call.spec` (in process) and `callD.spec`: pass/close the disjunct (`callD`: `kvRoom` gives `σ.rev < 2^63`);
   (c) `runWatchD`'s Error events; (d) `rawCompOk`, `compacted.spec`, `Serve.spec`, `srvAnsOk_of_serve`.

## K10-37 (2026-11-30): `call.specG`'s post gains `callCompOk`, proved and linked (context)

**Commit `67f1fac657`**, following K10-36's plan:
- `call.specG` (`Spec/.../etcd3/callG.lean`): post `threadTok ∗ (…as before…) ∗ callCompOk x QL y`.
- `call.wp_proofG` takes `wp_Unwrap : storage.StorageError.Unwrap.spec` last (`etc/link-lean-first-k8setcd3.txt`'s
  `etcd3_call+G` line gains `StorageError__Unwrap`; Link regenerated with `LAKE_OPTS=--packages=/shared/tmp/manifest-f5be.json`).
- New private lemmas in `Proof/.../etcd3/callG.lean`: `rawRel_flatE` (a `RawRel` error is `flatE`),
  `errRep_errCompOk` (a flat error answers `false`: `.plain` by `deepRO_plain`, or the too-large status of reason
  `Timeout`), `rawOk_callCompOk`, `tooLarge_callCompOk`, `callCompOk_nil`, `respIs_callC` (`respIs_call` plus
  `⌜outOf r ≠ otherL⌝`). `call_post` takes `⌜y ≠ otherL⌝ ∨ errCompOk y'.Raw'.Err' false` and gives `callCompOk`.
- `call.spec`/`callD.spec` unchanged: their instances (`call.lean`, `callD.lean`) now weaken (`iintro %Φ Hpre HΦ`,
  `iapply wp_callG … $$ Hpre`, drop the conjunct). Passing it through is (b).
- Build of record: fk-lean1, `fklean1-check.sh` of the 11 leaves `etc/importers.py --leaves` lists for callG/Calls/call/callD (incl. `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`): 13079 jobs, exit 0 (log `/shared/tmp/k10/build1.log`).

### Handoff K10-37 (START HERE)

1. Branch `k12a/2026-11-29` at `67f1fac657` + this note. Lean not merged. `call.specG` gives `callCompOk x QL y`.
2. Next, (b) `call.spec` and `callD.spec`: add `∗ callCompOk x QL y` to their posts (instances: `iexact` the third
   conjunct instead of `-`); for `callD`, close the list-at-0 disjunct (`x.Kind' = 4 ∗ ∃ R σ, □ QL R σ ∗ ⌜2^63 ≤
   σ.rev⌝`) with its `QL`'s `kvRoom` (`σ.rev < 2^63`), giving the provenance form without it; then follow the
   callers (`etc/importers.py --uses call.spec`/`callD.spec`) whose `icases` of the post may need a pattern change.
   (c) `runWatchD`'s Error events; (d) `rawCompOk`, `compacted.spec`, `Serve.spec`, `srvAnsOk_of_serve`.

## K10-38 (2026-11-30): (b) and (c) done and built; (d) not started (context)

**Commit `e0d7c26d17`** ((b)): `call.spec`'s post gains `∗ callCompOk x QL y` (passed through from `call.specG`);
`callD.spec`'s post gains `∗ callCompP x y` (new in `etcd3/Calls.lean`: `∃ b, errCompOk y.Raw'.Err' b ∗ ⌜b = true →
pastReadPubL x ∨ pinnedReadL x⌝`, persistent), from `callCompOk` by `callCompOk_room`. **Form decided** (internal
spec, its one caller in the branch discharges it): `callD.spec` takes `(∀ R σ, QL R σ ⊢ ⌜σ.rev < 2 ^ 63⌝)` (the brief's
"its QL's kvRoom": `callD.spec`'s `QL` is generic, so the bound is a premise); `Serve` discharges it from
`plainLD_pure`/`listQD_pure` (`hQLr0`, and inline at the list site). Callers' `icases` (`Apply`, `Serve`: 20 sites)
drop the conjunct (`⟨Htt, Hy, -⟩`) for now; (d) picks it up in `Serve`.

**Commit `ca890594dd`** ((c)): `runWatchD.spec`'s post gains `∗ ⌜y.Raw'.Err' = GoInterface.nil⌝ ∗ ∃ b, evsComp
y.Raw'.Events' b`. New in `Calls.lean`: `evCompAt v b` (one `watch.Event`: not Error → `false`; a `deepRO` `*Obj` →
`false`; an Error event's `*metav1.Status` at `p ↦□ st` → `decide (st.Reason' = "Expired")`), `evsComp sl b` (`sl ↦*□
vs`, a `bs` with `[∗list] evCompAt`, `b = bs.any id`), `evRep_comp`, `evsRO_comp` (from `runWatch.spec`'s `evsRO`).
`Serve`'s watch arm binds them (`%Hre, #Hcmp`), unused yet.

Builds of record: fk-lean1, the 11 leaves (`TopLevelRobustness`, `etcd3.Results`, `RunStoreLinked`, `StoreDoOk`, ...):
at `e0d7c26d17` exit 0, 13079 jobs (`/shared/tmp/k10/build-k10-38-b.log`); at `ca890594dd` exit 0, 13079 jobs
(`/shared/tmp/k10/build-k10-38-c.log`).

### Handoff K10-38 (START HERE)

1. Branch `k12a/2026-11-29` at `ca890594dd` + notes. Lean not merged. (b), (c) done; (d) not started.
2. (d), the plan: `rawCompOk x r b := ⌜b = true → pastReadPubL x ∨ pinnedReadL x⌝ ∗ ((⌜r.Err' = nil⌝ ∗ evsComp r.Events'
   b) ∨ (errCompOk r.Err' b ∗ ⌜r.Events' = slice.nil⌝))` (compacted returns before the events on a typed-nil error, so
   the two halves are exclusive; persistent). Unary arms: `callCompP` + Events nil (`x.Kind' ≠ 5`: from `call`'s post
   in the `otherL` arm; in the `rawOk` arm check `rawOk` gives `Events' = nil` for a non-watch). Watch: `pinnedReadL x
   = true` gives the provenance, `Hre`/`Hcmp` the rest.
3. `compacted.spec : {{ isPkgInit … ∗ rawCompOk x r b }} compacted #r {{ RET #b; True }}` (new Spec/Proof for
   `examples/k8s/dist/storecodec.go:36`: the type switch (a `.status` view's pointer is non-null; typed-nil with
   `.plain` → `false = expiredV .plain`), `IsResourceExpired.spec`, the loop over `r.Events'` with `evsComp`'s list).
4. `Serve.spec`'s post `∗ ∃ b, rawCompOk x y.Raw' b`; `srvAnsOk_of_serve` (`dist/StoreDo.lean` 142) takes
   `rawCompOk x y.Raw' o.Compacted` instead of `hcp`; follow its callers. Then "K10 complete" and K12b's S6 notes.

## K10-39 (2026-11-30): (d) stopped. The plan's `compacted.spec` is not provable over `rawComp` as planned

**Finding (design step false in Lean; a hard stop, not a soundness finding).** `compacted`'s type switch
(`storecodec.go:37-45`) does `v := raw.Err.(*storage.StorageError)` and then `v == nil`. In the model the interface
is `GoInterface.ok ⟨ty, v⟩` with `v : val` untyped: when `ii.ty = *StorageError`, the WP needs `ii.v = #l` (`GoAlloc`
of the asserted value, then the pointer comparison), and nothing in `errCompOk` gives it. The `.status` view gives
`err = mkOk *StatusError #l` (with `l ↦□`, so `l ≠ null`: `typedPointsto_not_null`); the `.plain` view excludes
`*StatusError` (`typeSetContains … APIStatus = false`, against `apierrors.statusErrorPtr_apiStatus`) but **not**
`*StorageError`: `plainLeaf` excludes it (its `Unwrap`, `storageErrTyOk`), the wrapper disjunct admits it (it has
`Unwrap() error` and no `Status()`), with `ii.v` unconstrained. And a `*StorageError` does reach a unary `Raw` (a
Get's "not found", `errIs`'s `storageErrIs`). So `rawCompOk`'s raw half, as the K10-38 plan writes it, is too weak.

**Proposed fix (internal defs only; the coordinator decides).** Add the missing fact to the raw half, not to
`errCompOk` (whose ~20 construction sites in `callG.lean`/`Calls.lean` would all have to supply it):
`rawComp r b := (⌜r.Err' = nil⌝ ∗ evsComp r.Events' b) ∨ (errCompOk r.Err' b ∗ ⌜errPtrVal r.Err' ∧ r.Events' =
slice.nil⌝)`, with `errPtrVal err := ∀ ii, err = .ok ii → ii.ty = seTy → ∃ l : Loc, ii.v = #l`. `Serve` proves
`errPtrVal` in its unary arms from what `call`'s post already holds on the error (`errIs`: `storageErrIs` gives the
`*StorageError` as a pointer, `ErrOther` gives `ii.ty ≠ seTy`; the unknown-outcome/client errors are `ErrOther`-like,
`clientErr_other`). To check first: that every unary arm of `Serve` has `errIs` (or `rawOk`'s `errRep`, whose
`.other` case says only `≠ nil`, so `errIs` is the one to use) on `y.Raw'.Err'`. If an arm has neither, the fact must
come from `call.spec`'s post (an internal spec: a stronger post, allowed).

**Also for K12b (S6):** `apierrors.IsResourceExpired` is names-only (`Code/k8s_io/apimachinery/pkg/api/errors.toml`
does not translate it) and its spec is a named hypothesis with no proof (`?` in `etc/link-lean-first-k8scache.txt`).
`compacted.wp_proof` takes it as a hypothesis, so the dist top-level would carry it. The way out is the one
`IsTimeout` took (prove-k8s2): add `IsResourceExpired` to the toml's `translate` and prove it over
`reasonAndCodeForError` (its body is `ReasonForError(err) == metav1.StatusReasonExpired`); a retranslation, so a
separate step, but the proof should be as short as `IsTimeout.wp_proof`.

**WIP**, not committed (it does not prove): `/shared/tmp/k10/k10-39-wip.patch` (`git apply` on `c7a788e242`):
`rawComp`/`rawCompOk` in `Calls.lean` (checked), `Spec/.../k8s/dist/compacted.lean` (checked, imports `dist.Base` and
`etcd3.Calls`), and `Proof/.../k8s/dist/compacted.lean` up to `wp_auto` (stuck on the type switch's match on
`r.Err'`, as above). No build of record this round (nothing committed but notes).

### Handoff K10-39 (START HERE)

1. Branch `k12a/2026-11-29` at `c7a788e242` + these notes. Lean not merged. (d) not done.
2. Decide the fix above (`errPtrVal` in `rawComp`'s error half). Then: apply the WIP patch, add `errPtrVal` to
   `rawComp`, prove `compacted.wp_proof`: case on `Hr` (Err nil / error half) and `errCompOk` (nil / `.status` /
   `.plain`); in each, `rw` the `r.Err'` match away (`.status`: `err = mkOk *StatusError #l`, `l ≠ null`; `.plain`:
   `ii.ty ≠ *StatusError` by `statusErrorPtr_apiStatus`, `ii.ty = seTy → ii.v = #l` by `errPtrVal`); the
   `IsResourceExpired` call takes `apiErrAt_ok`, and its `□ ∀ w` at the view gives `b' = b`; the events loop is
   `WellFormed.lean`'s `slice.forRange` pattern (`unfold slice.forRange`, `wp_for` with an invariant "no event
   before `j` answered `true`", `evsComp`'s `bs`), on `slice.nil` on the error half.
3. Then items 3-4 of K10-38's handoff (`Serve.spec`'s post, `srvAnsOk_of_serve`), and the Link entry
   (`wp_compacted` taking `IsResourceExpired.spec` as a hypothesis, in a linking module, e.g. beside `wp_RunStore`).

## K10-40 (2026-11-30): (d) step (1) done: `compacted.wp_proof` proved; (2)-(4) not started (context)

**Commit `ca7d6d21d3`**: `rawComp`'s error half is `errCompOk r.Err' b ∗ ⌜errPtrVal r.Err' ∧ r.Events' = slice.nil⌝`
with `errPtrVal err := ∀ ii, err = .ok ii → ii.ty = seTy → ∃ l : Loc, ii.v = #l` (`etcd3/Calls.lean`, decided by
etcd-grove-03); `Spec/.../k8s/dist/compacted.lean` (over `rawComp r b`, as K10-39's WIP) and
`Proof/.../k8s/dist/compacted.lean`: `compacted.wp_proof (wp_IsResourceExpired : apierrors.IsResourceExpired.spec)`,
no `sorry`, checked with `etc/lean-check.py -a` (0 errors, 0 warnings). The proof: the error half's facts first
(`hT`: nil → `b = false`; a `*StatusError` holds a non-null pointer; a `*StorageError`'s view is `.plain`, so `b =
false`); the type switch per `ii.ty`; the rest (`IsResourceExpired`, whose `□ ∀ w` at the view gives `b' = b`, then
the loop over the nil events) is the local macro `compacted_tail`, used three times; the events loop of the no-error
half is `WellFormed.lean`'s pattern (invariant `(bs.take j).any id = false`). Notes for the next proof: `by omega`
inside this proof made a kernel "application type mismatch" in an abstracted auxiliary proof (replaced by direct
terms); `wp_load` does not find a field of a `↦□` struct (`iStructNamedSuffix` first, then `wp_auto` loads it); the
`rw [hii]` of `r.Err'` fails where the term came from a spec's argument (`simp only [hii]` works). Imports added:
`GeneratedProof...meta.v1.chunk3` (Status's field instances), `Proof.k8s_io...errors.Checks` (defs:
`statusErrorPtr_apiStatus`). Nothing imports `compacted` yet, so no leaf changed; no build of record this round.

### Handoff K10-40 (START HERE)

1. Branch `k12a/2026-11-29` at `ca7d6d21d3` + these notes. Lean not merged. (d): (1) done; (2)-(4) remain.
2. (2) `Serve.spec`'s post gains `∗ ∃ b, rawCompOk x y.Raw' b`: unary arms from `callCompP` (K10-38) plus
   `errPtrVal y.Raw'.Err'` from `errIs` (`storageErrIs` gives the pointer, `ErrOther` gives `ty ≠ seTy`; if an arm
   lacks `errIs`, strengthen `call.spec`'s post, internal) and `Events' = nil`; watch arm from `Hre`/`Hcmp`
   (`pinnedReadL x = true`).
3. (3) `srvAnsOk_of_serve` (`dist/StoreDo.lean` ~142) takes `rawCompOk x y.Raw' o.Compacted` instead of `hcp`; callers.
4. (4) `wp_compacted` in a linking module (beside `wp_RunStore`), taking `IsResourceExpired.spec` as a named
   hypothesis. Then the build of record over `etc/importers.py --leaves` (with `k8s.all.TopLevelRobustness`,
   `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, `k8s.dist.StoreDoOk`), STATUS entry, "K10 complete (but for
   IsResourceExpired's proof)".

## K10-41 (2026-11-30): (d) done: K10 complete (but for IsResourceExpired's proof)

**Commits** (on `37d59d129a`): `31a64392d2` `Serve.spec`'s post gains `∃ b, rawCompOk x y.Raw' b` (after
`OutRevsBelow`); `call.specG`'s and `callD.spec`'s posts gain `⌜errPtrVal y.Raw'.Err' ∧ y.Raw'.Events' = slice.nil⌝`
(internal; `call.spec` unchanged, its proof drops the conjunct); new in `etcd3/Calls.lean`: `errPtrVal_nil`,
`errPtrVal_mkOk`, `errIs_ptrVal` (`drvInit ∗ errIs err y ⊢ ⌜errPtrVal err⌝`: storage errors, a too-large error and
the sentinels are pointers, `EOther`'s type is not `*StorageError`), `rawCompOk_of_callCompP` (unary arms),
`rawCompOk_watch` (watch arm: `Raw.Err' = nil`, `evsComp`, `pinnedReadL` on `Kind 5`). `4c486a24b1`
`srvAnsOk_of_serve` takes `rawCompOk x y.Raw' o.Compacted` (after `OutRevsBelow`) instead of `hcp` (no callers yet).
`44d29a6f1c` `k8s_dist.wp_compacted (wp_IsResourceExpired : apierrors.IsResourceExpired.spec) : compacted.spec` in
`dist/RunStoreLinked.lean`. Posts only (and one internal lemma's premise); no exported premise, top-level statement,
axiom, `sorry` or trusted text changed.

**Build of record** (fk-lean1, `/shared/tmp/fklean1-check.sh` at `44d29a6f1c`, the 11 leaves of `etc/importers.py
--leaves` over the changed files, including `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`,
`k8s.dist.StoreDoOk`): 13082 jobs, exit 0, no `sorry` warning; log `/shared/tmp/k10/k1041-build.log`.

### Handoff K10-41 (START HERE)

1. Branch `k12a/2026-11-29` at `44d29a6f1c` + these notes. Lean not merged. K10's step (d) is done.
2. K10 is complete but for `apierrors.IsResourceExpired`'s proof (names-only, its spec a hypothesis of
   `wp_compacted`): translate and prove it as `IsTimeout` was, then discharge the hypothesis.
3. Proof tips from this round: `iframe`/`iexact` do not unify `{otherL with Raw' := r}` with its literal form (they do
   not unfold `otherL`); derive what depends only on `y.Raw'` before `setRaw_of_plain'` substitutes `y`
   (`ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp` before `icases Hy`). `ipersist` failed on `errIs` (no
   `UpdateIntoPersistently` instance found): re-derive the persistent fact instead.

### K10 complete (but for IsResourceExpired's proof): what K12b's S6 takes from K10

- From `Serve.spec`'s post at the far side's output `y`: the step at the committed `oc`, `ioOk`, the 200-event cap,
  `WFailed`, `OutRevsBelow (2 ^ 61)`, `∃ b, rawCompOk x y.Raw' b`, the cache wand.
- `compacted.spec` at `y.Raw'` and `b` (via `k8s_dist.wp_compacted`, which takes `IsResourceExpired.spec` as a named
  hypothesis: the store node's proof takes it on too, until `apierrors.IsResourceExpired` is translated and proved)
  returns `b`; the far op's model answer is `o := SOut.ofOut y b` (so `o.Compacted = b`).
- `srvOk := srvAnsOk c g0`: `srvAnsOk_of_serve c g0 x oc o y rfl` turns the post's conjuncts (with `rawCompOk x
  y.Raw' o.Compacted`) into `srvAnsOk c g0 x oc o`; `factsOf x o := ∃ oc, srvAnsOk c g0 x oc o` and `Hunk` from
  `srvAnsOk_unk` (`dist/StoreDo.lean` ~261-380, as K10-29 set up).

## K10-42 (2026-11-30): `IsResourceExpired` translated; its proof stopped (hard stop: `ReasonForError`)

**Commit** `a3583caa53`: `Code/k8s_io/apimachinery/pkg/api/errors.toml`'s `translate` gains `"IsResourceExpired"`;
`etc/goose.py --project k8s-apiserver --perennial /shared/perennial-f5be43244` regenerated `errors.lean` with
`IsResourceExpired.impl` and its `Assumptions` unfold field, nothing else; `--check --project k8s-apiserver` passes.

**Stop.** The body is `return ReasonForError(err) == metav1.StatusReasonExpired` (`errors.go:588-590`), not a
`reasonAndCodeForError` call as `IsTimeout`'s is, and `ReasonForError` (`errors.go:810-815`: the `APIStatus` assertion
or `errors.As`, then `status.Status().Reason`, else `""`) is names-only. Proving `IsResourceExpired.spec` without an
axiom or a new named hypothesis needs `"ReasonForError"` in the `translate` list too: a translation diff beyond the
brief's (`IsResourceExpired` only), so a hard stop. Measured (not committed): adding it gives `ReasonForError.impl`
(the same shape as `reasonAndCodeForError.impl`, one result) and its unfold field, nothing else
(`/shared/tmp/k10/reasonforerror.diff`).

**Build** (fk-lean1, `/shared/tmp/fklean1-check.sh` at `d06199a1f5`): `Code.k8s_io.apimachinery.pkg.api.errors`, `Spec...errors.IsResourceExpired`, `Proof...errors.IsTimeout`: exit 0 (55s); log `/shared/tmp/k10/k1042-build1.log`. Not the full leaves set of `errors.lean`'s importers (the translation only adds a definition and an `Assumptions` field, which no module instantiates); the next round's build of record covers them. No trust change: no axiom, `sorry` or opaque added or removed.

### Handoff K10-42 (START HERE)

1. Branch `k12a/2026-11-29` at `a3583caa53` + these notes. Lean not merged.
2. On approval of `ReasonForError`'s translation: add it to `errors.toml` (after `"IsResourceExpired"`), regenerate
   as above, `--check`. Then a `Spec/.../ReasonForError.lean` (as `reasonAndCodeForError.spec`, the reason only:
   `□ ∀ w, apiErrAt err w -∗ ⌜r = match w with | .status st _ => st.Reason' | .plain => go!""⌝`, precondition
   `err = nil ∨ apiErrOk err`, the form `IsResourceExpired.spec` has) and its proof copying
   `Proof/.../errors/reasonAndCodeForError.lean`'s; `IsResourceExpired.wp_proof` over it (as `IsTimeout`'s first arm);
   check how `reasonAndCodeForError.spec` handles `err = nil` (`IsResourceExpired.spec` allows it).
3. Link: `k8s.etcd3`/`cache`/`dist` Links (`etc/gen-link.py`, list `etc/link-lean-first-k8scache.txt` line
   `errors_IsResourceExpired: ?` → its callees) so the cache Link's `h_errors_IsResourceExpired` goes too; then
   `wp_compacted` in `dist/RunStoreLinked.lean` takes `apierrors.wp_IsResourceExpired` instead of the hypothesis.
   No axiom is removed (it was a hypothesis), so no TCB baseline change is expected; `etc/tcb-report.py --check` anyway.

## K10-43 (2026-11-30): `ReasonForError` translated and proved; `IsResourceExpired` proved; `wp_compacted` without hypothesis

**Commits.** `364963bcd4`: `errors.toml`'s `translate` gains `"ReasonForError"` (decided by etcd-grove-03);
`etc/goose.py --project k8s-apiserver --perennial /shared/perennial-f5be43244` regenerated `errors.lean`: the diff is
`ReasonForError.impl` and its `Assumptions` unfold field only, byte-identical to K10-42's trial
(`/shared/tmp/k10/reasonforerror.diff`; this run's `/shared/tmp/k10/k1043-trans.diff`); `--check --project
k8s-apiserver` passes. `91af408202`: `Spec/.../errors/ReasonForError.lean` (the reason only, `reasonAndCodeForError.spec`'s
form; precondition `⌜err = nil⌝ ∨ apiErrOk err`, `nil` being a `.plain` error, `plainLeaf`) and its proof (`reasonAndCodeForError`'s,
the nil disjunct turned into `apiErrOk`). `521403865d`: `IsResourceExpired.wp_proof` over `ReasonForError.spec` (spec file
untouched; its header still calls it "a named hypothesis": a comment to refresh). `263bbc802d`: `k8s_dist.wp_compacted
[HasExt reflectExt]` in `RunStoreLinked` links `IsResourceExpired.wp_proof (ReasonForError.wp_proof errors.AsNoMatch.wp_proof)`
by hand, no hypothesis. All four files `lean-check -a`: 0 errors (fk-lean1).

**Not committed** (context stop): the cache Link: `etc/link-lean-first-k8scache.txt` (`errors_ReasonForError: errors_AsNoMatch`,
`errors_IsResourceExpired: errors_ReasonForError`, the `?` line dropped) and `etc/gen-link.py --k8scache`'s output (drops
`h_errors_IsResourceExpired`; `isExpiredError`, `ListPager.list`/`ListWithAlloc`, `Reflector.list` gain `[HasExt reflectExt]`;
no other Link or Results names them): `/shared/tmp/k10/k10-43-cachelink.patch`, generated and `gen-link`-consistent, NOT compiled.
`tier-check --check` and every `etc/api/*.txt` `--check` pass.

**Not done:** build of record; `etc/tcb-report.py` (k8s, clientgo-cache, clientgo-informers collections). Expected: no
axiom/sorry/opaque change (a hypothesis left, nothing axiomatic added).

### Handoff K10-43 (START HERE)

1. Branch `k12a/2026-11-29` at `263bbc802d` + these notes. Lean not merged.
2. `git apply /shared/tmp/k10/k10-43-cachelink.patch` (or rerun the list edit + `etc/gen-link.py --k8scache`); commit once built.
3. Build of record on fk-lean1 over `etc/importers.py --leaves` of `Code/k8s_io/apimachinery/pkg/api/errors.lean` and the
   changed files (incl. `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, cache Link/Results).
4. `etc/tcb-report.py --collection etc/tcb-collections/{k8s,clientgo-cache,clientgo-informers}.txt --check` on fk-lean1; expect no change.
5. Optional: refresh `Spec/.../errors/IsResourceExpired.lean`'s header comment (not its statement).

## K10-44 (2026-11-30): K10 complete

**Commit.** `a8c4f7a488`: K10-43's cache Link patch (`/shared/tmp/k10/k10-43-cachelink.patch`) applied as generated:
`etc/link-lean-first-k8scache.txt` and `Proof/k8s_io/client_go/tools/cache/Link.lean` (`h_errors_IsResourceExpired` gone;
`isExpiredError`, `ListPager.list`/`ListWithAlloc`, `Reflector.list` gain `[HasExt reflectExt]`); the header comment of
`Spec/.../errors/IsResourceExpired.lean` refreshed (proved, no longer a named hypothesis; comment only, statement untouched).

**Build of record** (fk-lean1, branch at `a8c4f7a488`): `etc/importers.py --leaves --git a3583caa53~1` (132 leaves: K10-42/43's
files, incl. `k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.dist.RunStoreLinked`, the cache `Results`) plus the cache
`Link`: 16298 jobs, exit 0 (513 s; log `~/eg/logs/k12a_2026-11-29-20261130-065940.log`). `etc/tcb-report.py` needs every root
built, so then all `etc/proof_roots.py` roots (258): 28019 jobs, exit 0 (1318 s).

**TCB** (`LAKE_OPTS=--packages=.lake/package-overrides.json`, on fk-lean1): `--collection etc/tcb-collections/<c>.txt --check`
matches the baseline for `k8s` (54 axioms, 0 sorries, 26 opaques), `clientgo-cache` (3, 0, 0), `clientgo-informers` (8, 0, 0).
No baseline updated; no axiom, `sorry`, opaque, top-level statement or exported premise changed.

**K10 is complete**: `compacted`'s answer is proved end to end (`Serve.spec` → `wp_compacted` over `IsResourceExpired.wp_proof`
and `ReasonForError.wp_proof`), no hypothesis left in `RunStoreLinked` or the cache Link.
