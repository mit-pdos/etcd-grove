# B1 with (W-real)'s `obsInW` deletion: group (a), the 17 client-side dist axioms (2026-12-05)

Non-author review (`axiom` skill), branch `b1rev-a/2026-12-05` off `origin/imgrow3/2026-12-05` @ `6df362412f`.
The change under review is `notes/etcd-dist-d6.md` §13.4 (B1: `kbIcLaw` becomes a witness-preserving update over
`obsInX`; `certK`, `certK_get` restated), §13.3 ((W-real): `obsInW` deleted, the commit specs' posts return `W ∗ Qw`)
and §13.8, reviewed as one change. I read the texts in the tree (`storage/backend/InvBackend.lean:1714` `obsIn`,
`:1959` `kbStepI`, `:1971` `obsInW`, `:1982` `kbIcLaw`, `:2015` `cmtInvKc`, `:2026` `cmtInvM`, `:2049` `certK`,
`:2112` `isBackendX`, `:2138` `isBackend`; paths under `Proof/go_etcd_io/etcd/server/v3/` unless they say
otherwise) and the Go at the etcd pin `d60ae0595` (`etc/goose.py`, project `etcd`; `server/storage/backend/batch_tx.go`
is byte-identical to `.lake/go-src/etcd`'s).

**Axioms** (`etc/tcb-baseline.txt:101-118`; files under `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`):
`etcd_dist.Watch_dist.wp_proof` and `RequestProgress_dist.wp_proof` (`WatchDist.lean:150`, `:173`), and the 15
`etcd_dist.authd.*_dist.wp_proof`: `Auth_AuthEnable`, `Auth_RoleAdd`, `Auth_RoleGrantPermission`, `Auth_UserAdd`,
`Auth_UserGrantRole`, `KV_DeleteOn`, `KV_GetOn`, `KV_PutOn`, `Lease_GrantOn`, `Lease_LeasesOn`, `Lease_RevokeOn`,
`Lease_TimeToLiveOn`, `New_user`, `Txn_CommitOn`, `WatchOn` (each `<Name>Dist.lean`, statement in the `Spec/` twin).

**Verdict: sound.** No counterexample program. B1 together with the `obsInW` deletion changes what these 17 axioms
say only through a predicate that their Go code never reaches: some other machine's mvcc store's `ForceCommit`
triple. Their claims are uniform in `isBackend`'s text (argument below), so they stay as true of the Go as they were.
One condition: the argument breaks if a later change lets one of these axioms give out, rather than echo, a
backend-side fact (see "What would break it").

## The shared path, verified

Followed by hand through the definitions (no build). All 17 statements reach `isBackend` only through
`isNewClient` (`client/v3/InvClientNewResult.lean:170`):

- `watchClientAt` (`.../dist/WatchClientDist.lean:42`: Watch, RequestProgress, WatchOn), `kvClientAt`
  (`KVClientDist.lean:47`) and through it `userClientAt` (`AuthViewDist.lean:263`: KV_*On, Txn_CommitOn),
  `authClientAt` (`AuthViewDist.lean:269`: Auth_*), `view.leaseClientAt` (`ClientViewDist.lean:47`) and through it
  `leaseUserAt` (`AuthViewDist.lean:278`: Lease_*On). Each is `isNewClient cl eps V ∗ …`. `New_user_dist`
  has `isNewClient cl eps V` directly, in its **post** (`Spec/.../NewUserDist.lean:55`). The other 16 have it in the
  pre only (no post of theirs names `isNewClient`, `WEnv` facts or any client predicate).
- `isNewClient` > `isClientWatcherCore {V.atEps eps with …} w` (`client/v3/InvWatcherCore.lean:40`) >
  `sync.isMutex (w.mu) (watcherMu V' w callSl)`: **lock invariant 1**, the watcher's.
- `watcherMu` (`client/v3/InvWatch.lean:1514`): `∃ m M`, `[∗map] … ∃ G, … wgsGuard V' G callSl`.
- `wgsGuard` (`InvWatch.lean:1485`): `□ (watchSrvFacts V' -∗ isWGS V' G callSl)`, with `watchSrvFacts V'` on the
  **wand's left side** and again on its right (`isWGS`, `:1458`, holds `watchSrvFacts V`).
- `watchSrvFacts` (`:738`) > `watchConnFacts` (`:629`) > `□ ∀ i, ⌜i < V.nm⌝ -∗ watchMemberFacts (V.atIdx i)` (a pure
  premise) > `watchMemberFacts` (`:544`) > `srvKVFacts` (`:418`): `∃ on γr, srvKVCoreM on V.R.E γr ∗ …`.
- `srvKVCoreM` (`etcdserver/ReadOn.lean:470`): `false` is `srvKVInvs` (`etcdserver/InvApplier.lean:448`), `true` is
  inline; both hold `□ srvApi.kvStoreInvG E.kv E.γ …` (`etcdserver/KVStoreCore.lean:103`) > `isMvcc kv γ`.
- `isMvcc` (`Spec/.../storage/mvcc/Api.lean:199`, `@[no_expose]`): `□ ((isMvccPlain … ∗ …) ∨ isMvccWatchable …)`,
  both arms holding `isStore s γ` (`storage/mvcc/InvStore.lean:5319`).
- `isStore` > `sync.isRWMutexGuard (muAddr s) (muInv s γ)`: **lock invariant 2**, mvcc's `s.mu`.
- `muInv` (`:5019`) > `fieldShare s γ q.half` (`:4741`): `∃ p o, fieldShareAt s (γ.withPhys p) q o` > `□ physOk`
  (`:4705`) > `∃ Ph Dep, isKeyBackendG o.b … (storeReq γ) …`.
- `isKeyBackendG` (`:1942`): `□ ∀ X Y, {{ RT ∗ WT ∗ X ∗ Req X Y }} ForceCommit {{ RT ∗ Y }}`: `Req` sits in a
  **triple's precondition** (a wand's left side).
- `storeReq γ = kbReq γ.kb` (`:2354`, `:2396`): at `kb = none` a plain wand; at `some d`, `bkReq` (`:2344`):
  `□ (X -∗ Y) ∨ ∃ W Pk, backend.isBackend γB P W Pk b ∗ backend.commitReq …`. This is the only mention of
  `isBackend` in mvcc's `InvStore.lean`, and the other backend names it uses are ghost resources (`bView`,
  `dlsOwn`, `fkdOwn`, …), none of which contains `cmtInvKc`.
- `isBackend` (`InvBackend.lean:2138`) = `isBackendX … (∃ md, cmtInvM γ P W Pk md ∗ bModeTag γ md.tagOf)`. In crash
  mode that is `cmtInvKc` (`:2015`), which holds `kbIcLaw γ P W Pk IC`. Under the old text, that law has `obsInW` on its
  wand's left.

So, compared with §13.7's chain: confirmed, with three refinements. (i) There are **two** lock invariants
(the watcher's `w.mu` and mvcc's `s.mu`), not one. (ii) There is a wand's left side the scan does not name: the
`ForceCommit` triple's pre, and for the watcher path also `wgsGuard`'s left. (iii) There is an escape: `isBackend`
is in one disjunct of `bkReq`, under `∃ W Pk`, under the existential physical names `p` (whose `kb` can be `none`),
and under `∃ md`.

### 1. Where the changed text sits

From the axiom down to `kbIcLaw`: in the **pre** (16 axioms) or the **post** (`New_user_dist`). Then under:

- two lock invariants (`w.mu`'s `watcherMu`, `s.mu`'s `muInv`);
- one or two wands' left sides: the `ForceCommit` triple's pre always, plus `wgsGuard`'s left for the left copy of
  `watchSrvFacts`. B1's own `obsInX`, and the old `obsInW`, sit on a third left side, `kbIcLaw`'s;
- existentials: `∃ m M G`, `∃ on γr`, `∃ p o`, `∃ Ph Dep`, `∃ W Pk`, `∃ md`;
- disjunctions: `isMvcc`'s plain/watchable, `kbReq`'s `none`/`some`, `bkReq`'s plain-wand arm;
- persistence modalities throughout (`□`, `isMvcc`, `physOk`, `isBackendX`).

### 2. Direction

B1 makes `kbIcLaw` weaker (old ⊢ new: §13.4's monotonicity argument checks out. From `obsInX S X` the old law gives
`□ IC S` via `obsIn_eq`'s right-to-left, and `obsInX` is returned unchanged by `persistent_entails_left`). Deleting
the `obsInW` disjunct alone also weakens it. So `cmtInvKc`, and with it `isBackend`, gets weaker. Along the path:

- the triple's pre flips the direction: `ForceCommit`'s triple, then `isKeyBackendG`, `physOk` and `muInv` get stronger;
- the two lock invariants and `wgsGuard` (both sides) make the result **non-monotone** for every one of the 17.

No monotonicity argument settles these axioms; the argument below does not use one.

### 3. Truth of the claim against the Go

**The argument (parametricity plus distance).** The Go each axiom describes is client code: `clientv3`'s `New`,
`kv`, `authClient`, `lessor`, `watcher` methods and grpc-go's model, over the net extension. It runs on the client's
machine. A server's backend is on another machine, and the client only exchanges bytes with it. Along this path,
no client line:

- calls `ForceCommit`;
- takes an mvcc store's `s.mu`;
- reads a bbolt transaction.

What these axioms do with the `isBackend`-carrying resources, read from their texts and docstrings:

- *The 13 calls that do not lock `w.mu`* (Auth_*, KV_*On, Lease_*On, Txn_CommitOn): they hold `isNewClient`
  persistently and use its `KV`/`Auth`/`Lease` fields only. The watcher's lock and everything under it are inert.
- *Watch, RequestProgress, WatchOn*: they lock `w.mu` (`client/v3/watch.go:335-350`, `:416-428`), may insert a
  new stream (`w.streams[ctxKey] = wgs`, `:346`, `:424`), and unlock. On unlock they must give back `watcherMu V'`,
  so for a new stream a guard `□ (watchSrvFacts V' -∗ isWGS V' G)`. Inside `isWGS`, the `watchSrvFacts V'` the
  guard returns is the one presented on its left. The rest of `isWGS` (fields, channels, `respcE`) names no backend
  predicate beyond what `watchSrvFacts` carries. So the obligation is the same formula under any meaning of
  `isBackend`. The guards already in the map are moved, never opened, by these axioms.
- *New_user*: `New` makes the watcher with an empty map (`watch.go:256-259`, `streams: make(...)`; `client.go:464`),
  so the lock is allocated at `watcherMu V'` with `M = ∅`, where `[∗map]` is `emp`. Its post `isNewClient cl eps V`,
  for every `V`, owes nothing under `isBackend` either.

So a proof of any of the 17 statements (the in-process proof plus the table facts each docstring argues from) can be
written without ever unfolding `isBackend`. Replace `isBackend` by any predicate whatsoever and the same proof goes
through. Its truth therefore does not depend on `kbIcLaw`'s text, old or new.

The docstrings' truth arguments are also untouched:

- Watch_dist's encapsulation case (`V.addrs = eps`) and its true case for auth-off views (the stream answered by the
  server's own `Watch` handler meeting `watchSpec`) rest on the server's proofs, under whatever definitions the tree
  has. Neither rests on a law of `kbIcLaw`.
- The KV/Auth/Lease/Txn contracts are the in-process contracts with the registration replaced by the view's
  address facts. They name no backend predicate.

**Crash ordering and commit points (checked, at the pin).** The change moves proof steps on the server. It does not
change which Go behaviours the 17 claims describe. I checked that the moved steps match Go's order, because a
mismatch would make a server proof unsound under the same definitions these axioms name:

- *B1's update runs at bbolt's commit point.* That point is `batch_tx.go:291` (`t.tx.Commit()`). At the pin it is
  reached:
  - from `batchTxBuffered.commit` (`:374-379`), which holds `readTx.Lock()` (`:376`) around `unsafeCommit`;
  - after the pre-commit hook (`:384`, the consistent index written into the same bbolt transaction);
  - after the old read transaction is retired (`:388-398`).

  Every committer holds the batch lock: `Commit`/`CommitAndStop` `:262-273`, `:362-372`; `ForceCommit`
  `backend.go:380`; the timer `backend.go:466-475`; the writer's `Unlock` `:328-359`. So the hook's index and the
  data reach the file together. A crash before `:291` leaves the previous committed file (fallback `Dl`); a crash
  after leaves the new one. `kbStepI`'s case split (`if S = Dn then Dl else Dn`) matches. The certificate is
  persistent and the update hands `obsInX` back unchanged, so deriving it by an update at that point changes no
  crash state.
- *(W-real)'s real move at the commit point, not at the write-back.* Between the write-back's `readTx.Unlock()`
  (`:334`) and the commit's `readTx.Lock()` (`:376`), a non-mvcc reader can start through `ReadTx()` or
  `ConcurrentReadTx()` (`backend.go:299`, `:304-308`, under `readTx.RLock`). It sees the old bbolt transaction with
  the new read buffer, so it still sees an entry deleted in this session. This is the window
  etcd-io/etcd#17119's comment describes; the pin has that PR's forced commit (`:355-357`).
  - mvcc's own readers cannot start there when the session has changes: `End` holds `revMu` from `:213` to `:218`,
    over `tx.Unlock()` at `:216` (`mvcc/kvstore_txn.go`), and `store.Read` takes `revMu.RLock()` before the
    transaction (`:46-58`).
  - The lessor's and auth's deletes go through the same session, and their readers do not take `revMu`.
  - So §13.3's finding stands: the write-back placement would claim a view those readers do not have. The decided
    placement is inside `readTx.Lock()` (`:376-378`): `ReadTx()`-mode readers (who hold `readTx.RLock` until their
    end) are drained by the `Lock`, new readers wait, and the next one begins on the new transaction (`:404`). Moving
    the view there is invisible to every reader.
- **A correction to §13.3's citation.** At the pin, `:391` is the rollback goroutine. `readTx.reset()` is `:397`.
  And `reset` does **not** drain `ConcurrentReadTx` readers: they keep reading the old bbolt transaction
  (`txWg`, `:391-396` waits for them before the rollback, concurrently with the commit). §13.3 itself goes on to say
  that those readers read the old version, which is right. Only "with the readers drained by `readTx.reset()` at
  `:391`" should read "the shared-`ReadTx` readers drained by `readTx.Lock()` at `:376`; concurrent readers keep the
  old transaction until they finish (`:391-396`)". Nothing in the 17 axioms depends on this.

**The counterexample attempts** (the skill's step 3), all failed:

1. *Extract a backend fact from an axiom.* Take `New_user_dist`'s `isNewClient cl eps V` at a chosen `V`, insert a
   guard with `Watch_dist`, then later present `watchSrvFacts V'` to get `isWGS`. Fails: what comes out is what was
   presented (`watchSrvFacts V'` is echoed), plus client-side channel invariants. No axiom of the 17 gives out a
   fact under `isBackend` that the caller did not supply, so a weaker `isBackend` lets no program prove more.
2. *Use the direction flip.* A weaker `isBackend` makes the `ForceCommit` triple inside the pre stronger. That
   strengthens what the axioms **ask** (the caller must supply a stronger `isMvcc`), not what they give. Fails.
3. *Cross-world.* The new `kbIcLaw` is an update (`|={⊤ ∖ ↑γ.db.ns ∖ ↑cmtN}=>`) over owned resources (`W`, `Pk`, the
   view fractions in `obsInX`), not an entailment from bare persistent points-to to a pure fact about an opaque
   function. The crossWorld shape does not apply, and these axioms never apply the law anyway.
4. *A client panic that depends on server state.* The client's Go panics, if any, depend on its own state and on the
   bytes it receives. The change alters no byte a server sends (it is proof-only), and these axioms' posts read no
   backend predicate. Fails.

## Spot checks (two of the 17)

Chosen to cover the two structurally different cases. `Watch_dist` is the deepest and most mixed occurrence: it
writes into the watcher's lock, and `watchSrvFacts` sits on both sides of the guard it adds.
(`RequestProgress_dist` and `WatchOn_dist` have the same shape.) `New_user_dist` is the only one of the 17 with
the occurrence in a **post**, quantified over every `V`. The other 14 are the plain read-only-pre case, covered by
the shared argument.

### `etcd_dist.Watch_dist.wp_proof` (`.../dist/WatchDist.lean:150`; statement `Spec/.../WatchDist.lean:64-82`)

1. **Where.** Pre, `watchClientAt cl w eps V Γ` (`:70`).
   - Then the shared path: lock invariant `w.mu` > `[∗map]` > `wgsGuard`, with two copies of `watchSrvFacts V'`, one
     on the guard's left (1 wand) and one in `isWGS` (0 wands).
   - Then lock invariant `s.mu` > `∃ p o` > the `ForceCommit` pre (1 wand) > `bkReq`'s `∃ W Pk` arm > `∃ md` >
     `cmtInvKc.kbIcLaw` (old: `obsInW` on its left, one more wand).
   - In total, `kbIcLaw` is under 1 or 2 wands' left sides and 2 lock invariants, all existential. The post (`isSpsc`
     of `watchStateElemP Γ.kv …`, `spscConsumer`, `monoListIdxOwn`) names none of it.
2. **Direction.** Non-monotone (two lock invariants, and the guard's two sides).
3. **True of the Go.**
   - `watcher.Watch` (`client/v3/watch.go:304-350`) locks `w.mu` (`:335`) and returns early if the map is nil
     (`:338`). Otherwise it takes or makes the stream of `ctxKey` (`:343-346`, `newWatcherGRPCStream` `:281`), unlocks
     (`:350`) and sends the request.
   - The proof obligation at `:350` is `watcherMu V'` with the new guard. Its content is the formula
     `□ (watchSrvFacts V' -∗ isWGS V' G)`, whose `watchSrvFacts` is the presented one, the same whatever `isBackend`
     means.
   - The responses the post describes are the server handler's (`watchSpec` at `Γ.kv`), produced by server proofs and
     not by any client line.
   - Unchanged by the change: **true**.

### `etcd_dist.authd.New_user_dist.wp_proof` (`.../dist/NewUserDist.lean:51`; statement `Spec/.../NewUserDist.lean:44-59`)

1. **Where.** Post, success arm: `isNewClient cl eps V` (`:55`), for every `V : WEnv GF` (universal, chosen by the
   caller).
   - Then the shared path from `isNewClient`: lock invariant `w.mu`, `wgsGuard`'s two sides, lock invariant `s.mu`,
     the `ForceCommit` pre, `bkReq`'s `∃ W Pk` arm, `∃ md`.
   - Overall, inside the post, `kbIcLaw` is under 1 or 2 wands' left sides and 2 lock invariants.
   - The pre (`clientCfgOk`, `membersAt`, …) does not reach `isBackend`.
2. **Direction.** Non-monotone (an `isMutex` in a post: the axiom asserts the lock exists with that invariant, which
   is a claim in both directions for later lockers).
3. **True of the Go.**
   - `New` (`client/v3/client.go:86`) > `newClient` (`:366`) > `client.Watcher = NewWatcher(client)` (`:464`) >
     `NewWatchFromWatchClient` (`watch.go:256`), whose `streams: make(map[string]*watchGRPCStream)` (`:259`) is empty.
   - The mutex is first used after this, so its invariant can be allocated at `watcherMu V'` with `M = ∅`, for any
     `V`. `[∗map]` over `∅` is `emp`, so no `wgsGuard`, `watchSrvFacts` or `isBackend` is owed.
   - Every later locker of `w.mu` (the watch calls, `Close`) is under the shared argument: guards are added as
     echoes, never opened against a response. (The file headers' four re-review triggers are not touched by this
     change.)
   - Unchanged by the change: **true**.

## What would break it (re-review triggers for this group)

- An axiom of the 17 (or a new one that locks `w.mu` or takes `isNewClient`) whose post gives out a fact under
  `isBackend`, `cmtInvKc` or `kbIcLaw` that the caller did not supply, e.g. a post that opens `isMvcc` or
  `physOk`.
- A client predicate (`isNewClient`, `watchSrvFacts`, `srvKVFacts`) restated so that a client-side proof must
  *produce* a backend fact rather than carry one.
- The Watch axioms' own triggers (`WatchDist.lean`'s header, (1)-(4)).

Not reviewed here: the other 10 axioms of the 27 (groups (b)-(d): `auth.NewAuthStore`, `monitorStorageVersion`,
`leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`, `Serve_dist`, the four `bootstrap` axioms), B2/B3,
`kvBk`'s change, and whether the server can prove B1's law (`kbIcLaw_srvICF`). An aside, not examined further
because it does not touch these 17: an entry whose apply spans several batch sessions (a conf change's member
writes) could have a timer commit between two of its sessions, after the post-lock hook moved the consistent index.
That is a server-side question for 13.5's `pending` reasoning, outside the Key bucket's image.

This report only: per the review's instructions, no `notes/audit.md` row and no `README.md` index row were added.
