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
