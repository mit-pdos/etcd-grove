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
* **What does need `auth/`.** R1 (`tokIssued (Γ.au mid) t u ⊢ tokLogD Γ.kv.rlog t u`), i.e. M1 and M2.
  That is the proof of the strengthened `New_user_dist` (and of the readers), not C1's statement change.
  It waits on the N3 lead, as decided.

## 1. The new vocabulary (moved from the spike, unchanged)

```lean
/-- Entry `m` of the requested log is an `Authenticate` of `am` (`kvEntryOn`'s decoding). -/
def authnEntry [GooseExts] (m : EntryModel) (am : apply.AuthenticateModel) : Prop :=
  m.typ = W32 0 ∧ m.data ≠ [] ∧ ∃ rq, apply.irrDecode m.data = some rq ∧ rq.authenticate = some am

/-- The index every member's apply gives entry `m`'s token: the consistent index the `Authenticate`
apply reads is the previous entry's (Go: `applyEntryNormal`'s deferred `SetConsistentIndex`,
`server.go:1975-1983`, and the hook `server.go:2483-2489`; in the model, M1). -/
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
      t = auth.simpleTok am.simpleToken (tokIdxOf m)⌝)

theorem tokLogD_agree (γl : GName) (t u u' : GoString) :
    tokLogD (GF := GF) γl t u ∗ tokLogD γl t u' ⊢ ⌜u = u'⌝   -- proved in the spike
```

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
becomes: "`clientTokAt` at the log's binding (`userTokAt`): every token the client sends, `getToken`'s
first and every refresh after `ErrInvalidAuthToken`/`ErrAuthOldRevision`, was issued by an
`Authenticate` entry of the log to `cfg.Username'`."

**Why it is true of etcd (for the reviewer to attack).** `New` sends only tokens `getToken` received from
`Auth.Authenticate` at some endpoint. Its refresh path calls `getToken` again; `cfg.Token` is `[]`, by
`clientCfgOk`.
* A success at member `mid`:
  * `EtcdServer.Authenticate` draws `simpleToken` at `mid` and proposes the `Authenticate` request
    through raft.
  * `mid`'s apply of that entry checks the password and assigns `<simpleToken>.<ci>` to `am.name`
    (`tokenSimple.assign`), where `ci` is the consistent index when the apply reads it: the previous
    entry's index (`server.go:1975-1983`, `:2483-2489`, `apply/backend.go:158`).
  * The answer carries that token. The entry is in the committed log, so it is in the requested log's
    prefix (`monoListLbOwn Γ.kv.rlog L`).
  * `am.name = cfg.Username'`: `getToken` sends `cfg.Username'`, and the apply assigns the token to
    the request's name.
* Points the review must check:
  * **Only the simple token provider.** A JWT token's string is not `<prefix>.<index>`.
    * `tokShape` and `tokLogD` exclude it, so the post would be false for a JWT cluster.
    * The deployments run `etcdstart`'s configuration, which sets `AuthToken: "simple"`
      (`examples/lib/etcdstart/common.go:115`, `auth.go:39`), and `Γ.au mid`'s mode is `.on`, the simple
      provider's model (`auth.simpleTok`).
    * Is that tie explicit enough, or does the post need a premise saying the cluster uses simple tokens?
  * **`tokIdxOf`'s off-by-one.** Is it the previous entry's index for every path that moves `ci`
    (conf changes, v2-only entries, snapshot restore)? That is M1's open item in `notes/p2-AO.md`.
  * **Refreshes:** a token from a later `Authenticate` at a different member gets the same argument.
  * **Proposals that fail:** a duplicate prefix, or a timeout. No token comes back, so there is nothing
    to bind.

The proof of this post (replacing the axiom) needs R1 at every member, so it waits on M1/M2. Until
then `New_user_dist` stays an interim axiom with the stronger post.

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
4. **R1 at `mid`.** This is the member fact from `Serve_dist.specOn`, M1 plus M2:
   `tokIssued (Γ.au mid) t' u ⊢ tokLogD Γ.kv.rlog t' u`.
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
