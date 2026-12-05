# C1: the auth-on client predicates carry the client's token binding (draft text, not in Lean)

#84 part 2, groups A/O. Decided by coordinator-E (#84 7439488860): yes, subject to a fresh axiom review
by someone who did not write it, of the exact text below. Background: `notes/p2-AO.md`, "AO0 findings",
(b) C1.

**The gap.**
* `userClientAt` (and `authClientAt`, `leaseUserAt`, and `WatchOn_dist`'s inline client) carry the
  client's configuration `cfg`, but nothing ties the connection's tokens to `cfg`'s user.
* `New_user_dist`'s post dropped `clientTokAt` on purpose ("the contracts read the principal from
  `cfg`"), and `newClient.spec` dropped the `clientTokAt cl addrs (fun _ => False)` that `NewClients.spec`
  proves.
* So no proof of a reading contract can derive its `userOk (principalOf cfg) hm.username` from its
  premises. The 14 reading axioms are only sound because they are axioms.

**The change.**
* `New_user_dist`'s post gains the client's token binding at the log: every token the client sends was
  issued, by the log, to `cfg.Username'`.
* The client predicates carry that binding, so a reading contract's proof can get its principal from it.

**Reviewed.** The independent review SURVIVES, with five fixes, all applied below
(`notes/axiom-review/p2-AO-C1.md`; Go evidence `examples/axiomcx/tokidx`):
1. the refresh triggers;
2. the simple-token tie;
3. `tokLogD`'s index `≥ 1`;
4. R1 restated, because `WithRoot`'s index-0 tokens are in no log entry;
5. the review write-up.

Nothing here is in Lean. The text enters in one commit, after the review, with ledger entries first
(`notes/specs-only/ledger.md`), since it edits `Spec/` files.

## 0. Can C1 be done without touching `auth/`? Yes.

| What | Its home | `auth/`? |
|---|---|---|
| `clientTokAt`, `attemptTokOk` | `Proof/go_etcd_io/etcd/client/v3/InvClientAuth.lean:663`, `:506` | no; used, not edited |
| `tokLogD`, `authnEntry`, `tokIdxOf`, `idxStrict`, `tokLogD_agree` | today only `notes/p2-spike/SpikeAO.lean` | new module, see below |
| `userClientAt`, `authClientAt`, `leaseUserAt` | `Proof/.../examples/etcd/dist/AuthViewDist.lean:263-281` (defs tier) | no |
| `watchUserAt` (new) | `AuthViewDist.lean` | no |
| `New_user_dist.spec` | `Spec/.../examples/etcd/dist/NewUserDist.lean` | no |
| `WatchOn_dist.spec` | `Spec/.../examples/etcd/dist/WatchOnDist.lean` | no |
| `newClient.spec`, `userCli` | `Spec/.../dist/client/newClient.lean`, `Proof/.../dist/client/AuthLeaseDefs.lean:75` | no |

* **`tokLogD`'s home.** It names only the log (`EntryModel`, `monoListLbOwn` of the requested log's
  name), `apply.AuthenticateModel`, `auth.simpleTok` and `auth.tokShape`, so it reads `auth/`'s
  definitions without editing them. Proposed: a new defs module
  `Proof/go_etcd_io/etcd/server/v3/etcdserver/TokLog.lean`, the spike's text moved there unchanged,
  importable by `AuthViewDist` and later by R1's proof (M1/M2, which is in `auth/` and the apply).
* **What does need `auth/`.** R1 (restated after the review: `tokIssued (Γ.au mid) t u ∗ ⌜tokIdxPos t⌝ ⊢
  tokLogD Γ.kv.rlog t u`), i.e. M1 and M2.
  That is the proof of the strengthened `New_user_dist` (and of the readers), not C1's statement change.
  It waits on the N3 lead, as decided.

## 1. The new vocabulary (moved from the spike, unchanged)

```lean
/-- Entry `m` of the requested log is an `Authenticate` of `am` (`kvEntryOn`'s decoding). -/
def authnEntry [GooseExts] (m : EntryModel) (am : apply.AuthenticateModel) : Prop :=
  m.typ = W32 0 ∧ m.data ≠ [] ∧ ∃ rq, apply.irrDecode m.data = some rq ∧ rq.authenticate = some am

/-- The index every member's apply gives entry `m`'s token: the consistent index the `Authenticate`
apply reads is the previous entry's (Go: `applyEntryNormal`'s deferred `SetConsistentIndex`,
`server.go:1984-1992`, and the hook `server.go:2491-2497`; in the model, M1). -/
def tokIdxOf (m : EntryModel) : w64 := W64 (uint.Z m.index - 1)

/-- Indices strictly increasing along a requested log, none `0` (what `srvIdxOkW` gives of raft's). -/
def idxStrict (L : List EntryModel) : Prop :=
  (∀ m ∈ L, 1 ≤ uint.Z m.index) ∧
    ∀ (i j : Nat) (m m' : EntryModel), L[i]? = some m → L[j]? = some m' → i < j →
      uint.Z m.index < uint.Z m'.index

/-- **The token `t` is `u`'s by the log** (persistent): a requested prefix `L` of the log `γl` has an
`Authenticate` of `u` whose prefix and entry index make `t`. Over the cluster's names only. -/
def tokLogD (γl : GName) (t u : GoString) : IProp GF :=
  iprop(∃ (L : List EntryModel) (i : Nat) (m : EntryModel) (am : apply.AuthenticateModel),
    monoListLbOwn γl L ∗
    ⌜idxStrict L ∧ L[i]? = some m ∧ authnEntry m am ∧ am.name = u ∧ auth.tokShape t ∧
      1 ≤ uint.Z (tokIdxOf m) ∧ t = auth.simpleTok am.simpleToken (tokIdxOf m)⌝)

/-- **A token whose index is a log entry's** (pure): the simple shape at an index `≥ 1`. Index `0` is
`authStore.WithRoot`'s internal root token (`server/auth/store.go:1181-1210`), which no log entry
issues. -/
def tokIdxPos (t : GoString) : Prop :=
  ∃ (pre : GoString) (idx : w64), t = auth.simpleTok pre idx ∧ auth.tokPrefixOk pre ∧ 1 ≤ uint.Z idx

theorem tokLogD_agree (γl : GName) (t u u' : GoString) :
    tokLogD (GF := GF) γl t u ∗ tokLogD γl t u' ⊢ ⌜u = u'⌝   -- proved in the spike

theorem tokIdxPos_of_tokLogD (γl : GName) (t u : GoString) :
    tokLogD (GF := GF) γl t u ⊢ ⌜tokIdxPos t⌝                  -- from the new conjunct
```

The new conjunct `1 ≤ uint.Z (tokIdxOf m)` (review fix 3):
* **Why it is needed.** Without it, an entry at index 1 would give index `0`, `WithRoot`'s index, and an
  entry at index 0 would wrap.
* **Why it costs nothing in etcd.** Index 1 is always a bootstrap configuration change, never an
  `Authenticate`.
* **The alternative** was to strengthen `idxStrict` to entry indices `≥ 2`. It was not taken: that would
  change `idxStrict`'s meaning for its other uses.

Plus one abbreviation, in `AuthViewDist.lean`:

```lean
/-- **The client `cl`'s calls carry only tokens the log issued to `cfg`'s user** (persistent): its KV,
Auth, Watcher and Lease stubs over one connection (`clientTokAt`) whose attempts carry such a token or
the context's own. -/
def userTokAt (cl : Loc) (eps : List GoString) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  clientTokAt cl eps (fun t => tokLogD Γ.kv.rlog t cfg.Username')
```

And a lemma, in `InvClientAuth.lean` (or beside `userTokAt` if `InvClientAuth` stays untouched):
`clientTokAt_mono : (∀ t, P t ⊢ P' t) → clientTokAt cl eps P ⊢ clientTokAt cl eps P'`, from
`attemptTokOk`'s monotonicity under `□`. This is for the anonymous client (`P := False`).

## 2. `New_user_dist`'s post (the only strengthening)

Before (`Spec/.../dist/NewUserDist.lean`):

```lean
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientF cl go!"cfg" ↦□ cfg ∗
          ∃ (mid : w64) (rev : w64), servedBy eps Γ mid ∗
            (auth.passwordChecked (.on (Γ.au mid)) cfg.Username' rev GoInterface.nil ∨
              auth.enabledVerdict (.on (Γ.au mid)) false)) ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}
```

After:

```lean
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientF cl go!"cfg" ↦□ cfg ∗
          userTokAt cl eps Γ cfg ∗
          ∃ (mid : w64) (rev : w64), servedBy eps Γ mid ∗
            (auth.passwordChecked (.on (Γ.au mid)) cfg.Username' rev GoInterface.nil ∨
              auth.enabledVerdict (.on (Γ.au mid)) false)) ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}
```

The docstring's "`clientTokAt` dropped from the post: the contracts read the principal from `cfg`"
becomes (review fixes 1 and 2):

> `clientTokAt` at the log's binding (`userTokAt`): every token the client sends was issued by an
> `Authenticate` entry of the log to `cfg.Username'`. The client gets every token it sends from `getToken`,
> which authenticates `c.Username` (`client.go:285-307`; `cfg.Token = []` by `clientCfgOk`, so never a
> preset token). It calls `getToken` at `New`, at every stream's start (`retry_interceptor.go:123`), and
> on a refresh after `ErrInvalidAuthToken`, `ErrAuthOldRevision` or `ErrUserEmpty`
> (`retry_interceptor.go:162-166`, `shouldRefreshToken`).
>
> **Simple tokens only.** The binding is the simple provider's (`<prefix>.<index>`, `auth.simpleTok`).
> * Every server configuration under `examples/` sets `AuthToken: "simple"`
>   (`examples/lib/etcdstart/common.go:115`, `examples/lib/etcdstart/auth.go:39`,
>   `examples/etcd/dist/server/server.go:133`).
> * The view's member names (`etcdAddrAt`, `membersAt`) come only from the `Serve` axioms, whose members
>   are those servers.
>
> So no premise is needed.

**Why it is true of etcd (for the reviewer to attack).** `New` sends only tokens `getToken` received from
`Auth.Authenticate` at some endpoint. Its refresh path calls `getToken` again; `cfg.Token` is `[]`, by
`clientCfgOk`.
* A success at member `mid`:
  * `EtcdServer.Authenticate` draws `simpleToken` at `mid` and proposes the `Authenticate` request
    through raft.
  * `mid`'s apply of that entry checks the password and assigns `<simpleToken>.<ci>` to `am.name`
    (`tokenSimple.assign`), where `ci` is the consistent index when the apply reads it: the previous
    entry's index (`server.go:1984-1992`, `:2491-2497`, `apply/backend.go:158`).
  * The answer carries that token. The entry is in the committed log, so it is in the requested log's
    prefix (`monoListLbOwn Γ.kv.rlog L`).
  * `am.name = cfg.Username'`: `getToken` sends `cfg.Username'`, and the apply assigns the token to
    the request's name.
* What the review settled (`notes/axiom-review/p2-AO-C1.md`):
  * **Simple tokens only:** the tie is in the docstring, with no premise (fix 2).
  * **`tokIdxOf`'s off-by-one.** Measured on the pinned fork: the token index is the applied index minus
    one, after plain entries, a conf change, and an auth disable and re-enable (`examples/axiomcx/tokidx`).
    Snapshot restore and v2-only entries remain M1's proof obligations.
  * **Refreshes:** they all go through `getToken` (fix 1).
  * **Failed proposals** (a duplicate prefix, a timeout) return no token.
  * **`WithRoot`'s index-0 root token** never reaches a client. It exists only in the server's own
    contexts: lease revocation, `etcdserver/server.go:886`, and the health checks,
    `etcdhttp/health.go:222`, `:434`. But it is in the provider's table, hence fix 4.

The proof of this post (replacing the axiom) needs R1 at every member, so it waits on M1/M2. Until
then `New_user_dist` stays an interim axiom with the stronger post.

### Correction: bind to the principal (pending OK 7440309631)

AO2 group 1 found that §1's `userTokAt` is too weak for the readers by one case (`notes/p2-AO.md`, "AO2 group 1").
* It binds a client's tokens to `cfg.Username'`, but the readers need `userOk (principalOf cfg) hm.username`.
* `principalOf cfg` is `none` when the password is empty. So a client with a user name and an empty password
  could, by `userTokAt`, carry a token bound to that name, and `userOk none Username'` is false.

Corrected text (asked of coordinator-E, #84 7440309631; **pending OK 7440309631**):

```lean
def userTokAt (cl : Loc) (eps : List GoString) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  clientTokAt cl eps (fun t => ∃ u, ⌜principalOf cfg = some u⌝ ∗ tokLogD Γ.kv.rlog t u)
```

* **Still true of etcd.**
  * A client with a principal (both user name and password non-empty) has `principalOf cfg = some
    cfg.Username'`, the user `getToken` authenticates. Its tokens are bound as before.
  * A client without one sends no token: `New` creates the token bundle only when both are non-empty
    (`client/v3/client.go:409-413`). That is the review's attack 7 (`notes/axiom-review/p2-AO-C1.md`). So the
    predicate holds of every token it sends, because there is none (`clientTokAt_mono` from `False`, as
    before).
* **`New_user_dist`'s post above** is unchanged in text: it names `userTokAt`, whose definition this corrects.
* **In Lean:** the `_D` lemmas are already stated at this form. In `dist/AuthOnView.lean`, `userTokP γl P t`
  is the predicate at `P := principalOf cfg`, and `tokAttV` is `attemptTokOk_elim`'s two cases at it.

## 3. The client predicates (weakenings for the readers: they gain a premise)

`AuthViewDist.lean`, before:

```lean
def userClientAt [NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(kvClientAt cl api eps V Γ ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝)

def authClientAt [NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(isNewClient cl eps V ∗ clientNoProxy cl ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝ ∗
    clientF cl go!"Auth" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap : GoInterface) ∗
    membersAt (Gg := hG.goose_globalGS) eps Γ)

def leaseUserAt [NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(view.leaseClientAt cl lp ep V Γ mid ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝)
```

After (each gains `userTokAt`; the lease client's endpoints are `[ep]`, `view.leaseClientAt`'s
`isNewClient cl [ep] V`):

```lean
def userClientAt [NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(kvClientAt cl api eps V Γ ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝ ∗
    userTokAt cl eps Γ cfg)

def authClientAt [NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(isNewClient cl eps V ∗ clientNoProxy cl ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝ ∗
    clientF cl go!"Auth" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap : GoInterface) ∗
    membersAt (Gg := hG.goose_globalGS) eps Γ ∗ userTokAt cl eps Γ cfg)

def leaseUserAt [NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(view.leaseClientAt cl lp ep V Γ mid ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝ ∗
    userTokAt cl [ep] Γ cfg)
```

**The watch client** (new, `AuthViewDist.lean`). `WatchOn_dist` today takes, inline,
`watchClientAt cl w eps V Γ ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝`. C1 names it:

```lean
/-- **An auth-on watch client of the view**: `watchClientAt`'s (its `Watcher` the `*watcher` `w`), its
configuration `cfg` (no preset token), its tokens the log's for `cfg`'s user. -/
def watchUserAt [NetProtoGS] (cl w : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(watchClientAt cl w eps V Γ ∗ clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝ ∗
    userTokAt cl eps Γ cfg)
```

and `WatchOn_dist.spec`'s precondition, before:

```lean
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ watchClientAt cl w eps V Γ ∗
      clientF cl go!"cfg" ↦□ cfg ∗ ⌜cfg.Token' = []⌝ ∗ watchFloorsD eps Γ γR L₀ ∗
```

after:

```lean
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ watchUserAt cl w eps V Γ cfg ∗
      watchFloorsD eps Γ γR L₀ ∗
```

`Watch_dist` and `RequestProgress_dist` (auth-off, no `Γ.auth` guard) keep `watchClientAt`.

**The anonymous client.** `newClient.spec`'s success arm regains what `NewClients.spec` already proves:
before, `isNewClient cl addrs V ∗ clientNoProxy cl ∗ ∃ cfg, …`; after,
`isNewClient cl addrs V ∗ clientTokAt cl addrs (fun _ => iprop(False)) ∗ clientNoProxy cl ∗ ∃ cfg, …`.
`newClient.wp_proof` keeps `NewClients`' conjunct instead of dropping it. `anonCli_of_new` and the
`*_of_userCli` lemmas carry it to `userTokAt` by `clientTokAt_mono` (`False ⊢ tokLogD …`).

**`userCli`** (`AuthLeaseDefs.lean:75`, `newUserClient`'s result) gains `userTokAt cl [addr] Γ cfg`. Its
`Γ` becomes a parameter, so `userCli cl addr V cfg` becomes `userCli cl addr V Γ cfg`, and
`newUserClient.spec`'s post (a `Spec/` file, ledgered) names it. `newUserClient.wp_proof` takes it from
the new `New_user_dist` post.

**What stays the same.** The text of the 13 reading specs that name `userClientAt`, `authClientAt` or
`leaseUserAt`, and of `SetUp.spec_dist` and `Work.spec_dist`. Their meaning changes through the
definitions: a stronger premise.
* `Work.spec_dist` calls `WatchOn_dist` with `watchClientAt`, and gets `watchUserAt` from it plus
  `userClientAt`'s `userTokAt` (same `cl`, same `[a]`): a small lemma `watchUserAt_of`, no spec change.

## 4. The 14 reading axioms: how each gets the fact

C1 only adds a premise to each, so as axioms they become weaker and soundness is preserved. The table says
how each one's **proof** (AO2 onward, once R1 holds) gets `userOk (principalOf cfg) hm.username`, or its
member-local form. The same chain runs in every row:

1. **The attempt.** The call's attempt runs on the connection `conn` of `userTokAt`'s `clientTokAt`.
   The contract's predicate names the client's stub (`KV`, `Auth`, `Lease` or `Watcher`) as a read-only
   field `↦□`, and `clientTokAt` names the same field. Agreement of the persistent points-to gives the
   same stub, so the stub is over `conn` (`kvObjAtC` / `authObjAtC` / `lessorRemoteAtC` /
   `watcherConnAt`).
2. **The token.** `attemptTokOk conn (tokLogD Γ.kv.rlog · cfg.Username')`, after
   `attemptTokOk_elim` (timeless), gives one of two things:
   * the attempt carries a token `t` with `□ tokLogD Γ.kv.rlog t cfg.Username'`; or
   * it carries the context's own metadata, which the contract's `outTokOk (principalOf cfg) om` premise
     (`outTokOkS` for the watch) makes carry no issued token. That premise is unchanged.
3. **The server's binding.** Member `mid`'s header binding `hdrBoundT T (.on (Γ.au mid)) tok hm`, with
   `□ (T -∗ False)`, gives one of two things:
   * the empty user; or
   * `auth.tokOk (.on (Γ.au mid)) t' hm.username`, so `tokIssued (Γ.au mid) t' hm.username`.
4. **R1 at `mid`.** This is the member fact from `Serve_dist.specOn`, M1 plus M2, restated by review
   fix 4: `tokIssued (Γ.au mid) t' u ∗ ⌜tokIdxPos t'⌝ ⊢ tokLogD Γ.kv.rlog t' u`.
   * Its premise comes from the client's side: `t' = t`, and `tokIdxPos t` follows from the client's
     `tokLogD Γ.kv.rlog t cfg.Username'` (`tokIdxPos_of_tokLogD`).
   * Without the premise, R1 is false at a member: `WithRoot` puts `<prefix>.0` for `root` in the
     provider's table, with no log entry.
5. **Agreement.** `tokLogD_agree` with `t' = t`, so `hm.username = cfg.Username'`. Then `userOk`
   follows; `principalOf cfg = some cfg.Username'` or `none` with the empty user
   (`spikeAO.userOk_of_attempt`, proved).

| # | Axiom | Client predicate | Stub (step 1) | The fact it needs, where |
|---|---|---|---|---|
| 1 | `Auth_UserAdd_dist` | `authClientAt` | `Auth`/`authObjAtC` | `userOk` in `histAu`'s grant and `adminRepliedD` |
| 2 | `Auth_RoleAdd_dist` | `authClientAt` | `Auth` | same |
| 3 | `Auth_UserGrantRole_dist` | `authClientAt` | `Auth` | same |
| 4 | `Auth_RoleGrantPermission_dist` | `authClientAt` | `Auth` | same |
| 5 | `Auth_AuthEnable_dist` | `authClientAt` | `Auth` | same |
| 6 | `KV_PutOn_dist` | `userClientAt` | `KV`/`kvObjAtC` | `writeAuD`'s grant and `writeCheckedD`'s `userOk` (with C2 (i) for `srvReqLogLb`) |
| 7 | `KV_DeleteOn_dist` | `userClientAt` | `KV` | same |
| 8 | `KV_GetOn_dist` | `userClientAt` | `KV` | `readCheckedD`'s `readAuthedD` at `principalOf cfg` |
| 9 | `Txn_CommitOn_dist` | `userClientAt` | `KV` | `txnReadCheckedD` and `writeCheckedD` |
| 10 | `Lease_GrantOn_dist` | `leaseUserAt` | `Lease`/`lessorRemoteAtC`, eps `[ep]` | `writeAuD` and `leaseCheckD (Γ.au mid) (principalOf cfg)`: the member's own check, steps 3–5 at that member |
| 11 | `Lease_RevokeOn_dist` | `leaseUserAt` | `Lease` | `writeCheckedD [ep]` and `leaseCheckD` |
| 12 | `Lease_LeasesOn_dist` | `leaseUserAt` | `Lease` | `leaseCheckD` |
| 13 | `Lease_TimeToLiveOn_dist` | `leaseUserAt` | `Lease` | `leaseCheckD` and `principalOf cfg = some info.Username'` (`info` from step 3's `tokOk`) |
| 14 | `WatchOn_dist` | `watchUserAt` (new) | `Watcher`/`watcherConnAt` | `watchCheckedD`'s per-event `userOk` at `principalOf cfg` |

Lease rows 10–13 use the `Lease` stub, which `clientTokAt` ties to the connection like the others
(`lessorRemoteAtC lp conn eps`, S4 D-i).

## 5. The callers that change (proof work; no other statement changes)

* `NewUserDist` axiom: text only, at the new post.
* `newClient.wp_proof`: keep `NewClients`' `clientTokAt`.
* `newUserClient.wp_proof`: carry `userTokAt` into `userCli`.
* `AuthLeaseDefs` (`userCli`, `userClientAt_of_userCli`, `leaseUserAt_of_userCli`) and `AuthLeaseRunLemmas`
  (`anonCli_of_new`, `authClientAt_of_userCli`): frame `userTokAt`; `clientTokAt_mono` for the
  anonymous client.
* The `dist/client/*` runs (`RunAuth`, `RunAuthLease`, `principalOp`, `barrier`, `foreign`, `grantPut`,
  `ownLease`, `absent`, `noAuth`): they obtain their client predicates through the lemmas above, so the
  changes are mechanical.
* `authwork/{SetUpDist, WorkCallsDist, WorkDist}`: `watchUserAt_of` where `WatchOn_dist` is called.

Ledger entries (before the `Spec/` edits):
* `NewUserDist` (strengthened post);
* `WatchOnDist` (premise named, `watchUserAt`);
* `newClient` (post regains `clientTokAt`);
* `client/newUserClient` (`userCli` gains `Γ` and the binding);
* one for the meaning change of the 13 specs through `AuthViewDist`'s definitions.

Estimate: about 1 session-day after the review (in `notes/p2-AO.md`'s table), plus the `TokLog.lean` move.

## 6. The simple-token tie, per deployment (coordinator-E's condition, #84 7439829191)

Coordinator-E OK'd C1's text on one condition: every example whose top-level result reaches
`New_user_dist` must run servers whose simple token provider is fixed by the program itself, or else be
rejected by `WellFormed`.

**Which results reach it.** `etc/importers.py --uses New_user_dist` finds one linked user,
`dist/client/PrincipalsLinked.lean`. Of the top-level modules, only two import it:
* `examples/etcd/dist/TopLevelRobustness.lean`;
* `examples/k8s/dist/TopLevelRobustness.lean`.

The collections agree: `etcd-dist.txt`, `etcd-safe-criterion.txt` and `k8s-dist.txt` list the axiom.
`etcd-dist.txt`'s other root, `etcd/dist/kvremote`, does not import `PrincipalsLinked`.

| Example | Top-level theorem | Server program (members) | `AuthToken` | `WellFormed` |
|---|---|---|---|---|
| `examples/etcd/dist` | `etcd_safe_nocrash` (`Proof/.../etcd/dist/TopLevelRobustness.lean:200`; statement `Spec/.../etcd/dist/TopLevelRobustness.lean`) | `server.MainDeployment(d, i)` (`TopLevelDefs.lean:203`, `machines` `:235`) → `MainDeploymentLogger` (`examples/etcd/dist/server/server.go:93`) → `MainLogger` (`:166`) → `etcdserver.NewServer(serverConfig(c, lg))` → `serverConfig` (`:102-137`) | **literal** `AuthToken: "simple"` (`server.go:133`, `TokenTTL: 300` at `:134`), set with auth on or off; no deployment field, flag or environment variable reaches it | n/a (`d.Token` is the cluster token, `InitialClusterToken`, `server.go:118`; `deployment.go:400` checks only its length) |
| `examples/k8s/dist` | `k8s_safe_nocrash` (`Proof/.../k8s/dist/TopLevelRobustness.lean:25`; statement `k8s_robust_nocrash.spec`, `Spec/.../k8s/dist/TopLevelRobustness.lean:115`) | the same program: each member runs `server.MainDeployment(d.Cluster, i)` after `server`'s initialization (`Proof/.../k8s/dist/TopLevelDefs.lean:112`) | **literal**, the same line (`server.go:133`) | n/a |

**Result.** Both deployments fix the simple provider by a literal in the members' own program, so no case
is neither a literal nor rejected by `WellFormed`. No `WellFormed` change and no JWT disjunct is needed.

**Other servers in these deployments.** None serves etcd's gRPC API:
* the orchestrators and client machines run clients;
* k8s's API servers are etcd clients;
* the view's member addresses (`etcdAddrAt`, `membersAt`) come only from the `Serve` axioms, at these
  members.

**Other literals, for completeness** (not these deployments' members): `examples/lib/etcdstart/common.go:115`
and `auth.go:39`, `examples/etcd/auth/authkv.go:93`, `examples/etcd/auth3/auth3.go:73` and
`examples/specreq/etcdserverboot/boot.go:46` also set `"simple"`. No Go file anywhere under `examples/`
(tests included) sets `AuthToken` to anything else; the only other matches are comments.

**Re-check when** a new top-level result's closure reaches `New_user_dist` (its server program gets a row
here), or `serverConfig` changes.
