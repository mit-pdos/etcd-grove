# Axiom review: #84 part 2 AO3, `etcdSvc`'s auth-on arm defined (`df11a127bb`)

**Under review**: branch `p2-AO3/2026-12-05` at `df11a127bb` (`notes/p2-AO3.md`). The commit defines
`etcdSvc`'s auth-on arm, `etcdSvcOn Γ mid` (`S2Interim.lean`): AO2's fifteen entries (`SvcOnDefs.lean`),
with `Lease/LeaseTimeToLive` left on `etcdSvcRest`. No axiom's text changes. What changes is the meaning of
every axiom that reads the table at an auth-on view:

- `Serve_dist` claims that an auth-on member serves these entries;
- `ServeDistCanonical`'s conditions L and C3 rest on what the table holds;
- the 13 client `*On_dist`/`Auth*_dist` axioms, `New_user_dist` and `Watch_dist`/`RequestProgress_dist`
  are now about callers of defined entries.

**Reviewer.** An independent review run by the coordinator, with a Go counterexample; it is relayed here.
The checks against the pin and against the member specs (§2, §3) and the counterexample's copy
(`examples/axiomcx/authnotenabled`) were done by the AO3 worker on 2026-12-05.

**Verdict: REFUTED** (the `Auth/Authenticate` entry; every other part survives). The fix the coordinator
first asked for needs a `Spec/` change (§3). **Interim (b) is applied instead** (§3.1): `Authenticate` at auth on
is routed back to `etcdSvcRest`, so `etcdSvcOn` defines 14 entries. (a), the entry that carries
`CheckPassword`'s verdict, is the proposed follow-up (§3.2); its ledger entries are not yet written.

## 1. The refutation

The entry `df11a127bb` gives `Auth/Authenticate` at an auth-on view is:

```lean
fun _ m Φ Ψe => iprop(authon.etcdAuthenticateSpecV Γ m Φ ∗ □ ∀ d, Ψe d)
-- etcdAuthenticateSpecV Γ m Φ := ∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t
```

So a success gives the token's binding in `Γ.kv`'s log, and **every error is allowed with no content**.

`New_user_dist`'s success post is
`∃ mid rev, servedBy eps Γ mid ∗ (passwordChecked (.on (Γ.au mid)) cfg.Username' rev nil ∨
enabledVerdict (.on (Γ.au mid)) false)`. Both disjuncts need a recorded state of the authority `Γ.au mid`.

clientv3's `getToken` treats `ErrAuthNotEnabled` as a success with no token (`client/v3/client.go:297-301`
at the pin `d60ae05955`). The counterexample is a program that:

1. picks an auth-on view with an empty auth history of its own;
2. sets the address fact;
3. serves `Authenticate` only, always answering `rpctypes.ErrGRPCAuthNotEnabled`.

That server meets the entry: its only answer is an error, and an error needs only `□ ∀ d, Ψe d`. Under the
table, `New_user_dist` is what a proof of `New` over the entry would establish. But `New` succeeds in Go,
and the post's lookup in the empty history is `False`. So `if err == nil { panic(...) }` after `New` is
"proved" unreachable, yet it panics.

The Go half is `examples/axiomcx/authnotenabled/authnotenabled_test.go`. It passes as a negative test: it
checks that `New` with a user name succeeds against such a fake server (`go test` with `examples/go.mod`:
ok).

## 2. The four questions

1. **Fake servers, per entry: survive, except `Authenticate`.** For each of the 12 other unary entries:
   - A success's content is bound to names a program does not choose: `Γ.kv`'s log and state, `Γ.ls mid`,
     `Γ.au mid`, reached only through `memberWV`/`memberUpOnL`, which only the member's construction
     gives.
   - The error arms of the client axioms that read these entries are pure, `⌜err ≠ nil ∧ resp = null⌝`
     (re-confirmed, item 2, below).
   - So a fake server can make a call fail, which the axioms allow, but cannot make a success the post
     cannot back.

   For `Watch` (`etcdWatchSvcOn`): a response is `etcdWatchDnVOn`, a member's `watchDnT` under
   `watchSrvAtVOn`, which holds `memberWV` at `Γ`'s names. A fake cannot produce one, and the create
   carries `□ authPubLbM (.on (Γ.au mid)) c.bound`.

   **`Authenticate` fails** (§1): its error is not uninformative to the client, because `getToken` turns
   one error into a success.

2. **The 12 client axioms survive by truth.** Their posts are true of a call answered by the entry's
   member:
   - KV `Put`/`Get`/`Delete`/`Txn`, Lease `Grant`/`Revoke`/`Leases`, and the five Auth admin methods.
   - `Lease/LeaseTimeToLive` is still on `etcdSvcRest`.

   **Item (2) re-confirmed.** Read on 2026-12-05: none of the 12 has error-arm content. Each error arm is
   `⌜err ≠ nil ∧ resp = null⌝`. `Watch_dist`'s `RequestProgress` arm is `statusErrOk err`, about the
   client's own status value, not a server state. In clientv3 at the pin, the only path that turns a
   server error into a success is `getToken`'s `ErrAuthNotEnabled`. The others:
   - `retry_interceptor.go:163-170`: a token refresh calls `getToken`, then retries the original call,
     so the call's own result is still the server's.
   - `kv.go:181`: `RangeStream`'s EOF.
   - `lease.go:485`: the keep-alive loop.

   None of these makes a success out of a server's error. (Missed here: `streamClientInterceptor`'s `getToken`
   before every stream open; §5 item 2.)

3. **`ServeDistCanonical`'s L and C3 survive.**
   - The defined auth-on entries read `Γ.ls mid` (the lease entries) and `Γ.au mid` (all of them) only
     at `Γ.auth = true`. Condition L already requires the lessor tie there.
   - C3's reply bound is premised at auth on (`Γ.auth = true → grpcRepliesFit`), so it covers the new
     entries' replies.
   - The docstrings' "`etcdSvcRest` has no law" is now stale (§4), but the conditions' substance holds.

4. **`WatchDist`'s trigger (2) has fired for auth-on views** and needs step O4's recheck.
   - `Watch_dist`/`RequestProgress_dist`'s argument ("the entry is `etcdSvcRest`'s at auth on") no
     longer applies.
   - With the entry defined, a program serving its own `Watch` handler at a member address must serve
     the auth-on entry bound to `Γ` and `Γ.au mid`.
   - The auth-off argument of `p2-watch-c.md` is expected to carry over; O4 checks it (plan in
     `notes/p2-AO.md`, group 5).

**Also:**

- **`Serve_dist` is true of Go, modulo the named member facts.** AO2's `_M` lemmas prove each entry's
  server side from the member's specs plus hypotheses not yet discharged:
  - `memberWV`'s TLS and R1;
  - the names ties;
  - the C2 laws `Serve_dist.kvWriteC2.law` and `leaseWriteC2.law`;
  - `Serve_dist.authnPos.law`, waiting on the N3 lead.

  `notes/p2-AO3.md` lists them. They are hypotheses, not axioms. Each is believed true of etcd at the pin,
  and none is false that the review found.
- **The TTL routing is consistent.** `Lease/LeaseTimeToLive` stays `etcdSvcRest`'s (no law), as its wire
  model awaits a separate check. `LeaseTimeToLiveOnDist`'s "no law" text stays true.

## 3. The fix, and why it is blocked on a `Spec/` change

The coordinator's fix, to be applied once the member's spec carries what it needs:

- The entry's **success** also gives `∃ rev, passwordChecked (.on (Γ.au mid)) m.1 rev nil`. This is bound
  to `Γ.au mid`, which a fake cannot choose.
- **`ErrAuthNotEnabled`** (its own error description) carries `enabledVerdict (.on (Γ.au mid)) false`.
- Other errors stay uninformative.
- `etcdAuthenticateSpecV_M` is re-proved, and a `_D` gives `New_user_dist`'s full post (both disjuncts).

**True of etcd at the pin `d60ae05955`** (checked in the translated checkout):

- `server/etcdserver/v3_server.go:870`: `EtcdServer.Authenticate`. At `:886` it calls
  `s.AuthStore().CheckPassword(...)` before proposing; at `:888-895` it returns that error.
- `server/auth/store.go:365-367`: `CheckPassword` returns `ErrAuthNotEnabled` when `!as.IsAuthEnabled()`.
- `server/etcdserver/api/v3rpc/auth.go:59-63`: `togRPCError` maps it to `rpctypes.ErrGRPCAuthNotEnabled`
  (`api/v3rpc/rpctypes/error.go:72`, `FailedPrecondition`).

So both facts hold of the real member: a successful `Authenticate` passed `CheckPassword`, and
`ErrAuthNotEnabled` means its auth store was off.

**Not given by the member's specs.** The proof chain drops both facts:

- `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Authenticate.lean`: the success post is only
  `auth.tokIssued γa c.token name`, with no `passwordChecked`. The error post is `applyErrIs err ∗
  ⌜resp = null ∧ err ≠ nil⌝`, with nothing for `ErrAuthNotEnabled`.
- `Spec/.../auth/authStore__CheckPassword.lean`: its post `passwordChecked M username rev err` has, in its
  error arm (`auth/Reads.lean:73`), only `∃ e, authErrOf e err`. There is no `enabledVerdict M false` when
  `err` is `ErrAuthNotEnabled`. (Its nil arm does give `enabledVerdict M true ∗ …`.)
- The registration's contract, `client/v3/AuthnSpec.lean:49`'s `etcdAuthenticateSpecW γa m Φ := ∀ t,
  tokIssued γa t m.1 -∗ Φ t` (a `GrpcSpec`, no error continuation), and AO2's strengthened `…WL`, carry
  neither fact.

**The `Spec/` changes needed**, for coordinator-E. Each takes a ledger entry first.

1. `passwordChecked`'s error arm (or `CheckPassword.spec`) gives
   `err = ErrAuthNotEnabled → enabledVerdict M false`.
2. `EtcdServer.Authenticate.spec`'s success gains `∃ rev, passwordChecked (.on γa) name rev nil`, and its
   error arm carries (1)'s fact.
3. The handler contract (`etcdAuthenticateSpecW`/`…WL`, `etcd_authenticateHandlerOk`) moves to the
   error-carrying (`Ψe`/description) form, as the other auth-on entries' contracts did in AO2, with the
   re-proofs of the `Authenticate` chain and its registration.

### 3.1 Interim (b), applied (2026-12-05, coordinator's choice)

`S2Interim.lean`'s `etcdSvcOn` routes `/etcdserverpb.Auth/Authenticate` to `etcdSvcRest Γ mid name`, as
`Lease/LeaseTimeToLive` is. The table now has 14 defined entries (13 unary, `Watch`) and 2 names on
`etcdSvcRest`. Why this removes the refutation:

- `etcdSvcRest` has no law, so no proof learns the entry. A program can prove `grpcServes` for its server
  only by registering nothing under the name, and no client proof can call it.
- So `New_user_dist` is again an axiom over an undefined entry, its reviewed status before AO3
  (`f7-rerev-a.md`). The counterexample program can no longer establish the address fact for its fake
  server.

What else changed:

- `etcdSvcOn`'s, `etcdSvc`'s and `etcdSvcRest`'s docstrings and the file header now say 14 entries plus 2
  routed.
- The entry `authon.etcdAuthenticateSpecV` and its lemmas stay, unused by the table:
  - `_M` and `_D` in `AuthOnAuthn.lean`, the definition in `SvcOnDefs.lean` (its docstring says why);
  - `Serve_dist.authnPos.law`;
  - the Authenticate wire parts.

The full VM build, heapfree and gates-p2 pass.

### 3.2 Follow-up (a): the three changes, drafted (ledger entries not yet written)

The draft wording follows the coordinator's brief. `authNotEnabledDesc` is a new name for the gRPC status
message clientv3 matches: `rpctypes.ErrGRPCAuthNotEnabled`'s, `"etcdserver: authentication is not
enabled"`, at `api/v3rpc/rpctypes/error.go:72`.

**(a1) `passwordChecked`'s error arm** (`Proof/go_etcd_io/etcd/server/v3/auth/Reads.lean:73`). This is
`authStore.CheckPassword.spec`'s vocabulary, so its meaning is the spec's.

Before:

```lean
def passwordChecked (M : AuthMode) (username : GoString) (rev : w64) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err ≠ GoInterface.nil⌝ ∗ ∃ e : AuthErr, authErrOf e err) ∨
    (⌜err = GoInterface.nil⌝ ∗ enabledVerdict M true ∗
    ∃ v : BkView, authViewSnap M v ∗
      ⌜uint.nat rev = v.atAuth.revision ∧ (v.atUsers.users.lookup username).isSome⌝))
```

After (only the error arm changes):

```lean
  iprop((⌜err ≠ GoInterface.nil⌝ ∗ ∃ e : AuthErr, authErrOf e err ∗
      (⌜e = .authNotEnabled⌝ -∗ enabledVerdict M false)) ∨
    …)
```

`store.go:365-367` returns `ErrAuthNotEnabled` exactly when `!as.IsAuthEnabled()`, read under the same
lock as `enabledRd`. `CheckPassword`'s proof gets the verdict from the same read that gives `enabledVerdict
M true` on the nil arm. Every other proof that reads `passwordChecked`'s error arm only drops the new
conjunct.

**(a2) `EtcdServer.Authenticate.spec`** (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Authenticate.lean`).

Before, the post's last conjunct:

```lean
      ((⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
          EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name) ∨
       ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }}
```

After:

```lean
      ((⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
          EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name ∗
          ∃ rev, auth.passwordChecked (.on γa) name rev GoInterface.nil) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗
          (auth.authErrOf .authNotEnabled err -∗ auth.enabledVerdict (.on γa) false))) }}
```

`v3_server.go:886-895` calls `CheckPassword` before proposing and returns its error unchanged, so both
arms come from (a1)'s post at that call. `applyErrIs err` stays as it is.

**(a3) The handler contract and the entry** (`client/v3/AuthnSpec.lean:49`, `AuthnServedOn.lean`'s
`etcd_authenticateHandlerOk`, `SvcOnDefs.lean`'s `etcdAuthenticateSpecV`).

Before:

```lean
def etcdAuthenticateSpecW (γa : auth.AuthNames) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun m Φ => iprop(∀ t, auth.tokIssued γa t m.1 -∗ Φ t)
-- registered as GrpcSpec.md (etcdAuthenticateSpec γa): every error allowed, □ ∀ d, Ψe d
def etcdAuthenticateSpecV (Γ : DistView) := fun m Φ => iprop(∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t)
-- table arm: fun _ m Φ Ψe => iprop(etcdAuthenticateSpecV Γ m Φ ∗ □ ∀ d, Ψe d)
```

After (the member's contract in the metadata form, as the AO2 entries are):

```lean
def etcdAuthenticateSpecWMd (γa : auth.AuthNames) : GrpcMd → GoString × GoString →
    (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψe => iprop(
    (∀ t, auth.tokIssued γa t m.1 -∗ (∃ rev, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗ Φ t) ∗
    □ (∀ d, ⌜d ≠ authNotEnabledDesc⌝ -∗ Ψe d) ∗
    □ (auth.enabledVerdict (.on γa) false -∗ Ψe authNotEnabledDesc))
def etcdAuthenticateSpecV (Γ : DistView) (mid : w64) := fun _ m Φ Ψe => iprop(
    (∀ t, tokLogD Γ.kv.rlog t m.1 -∗ (∃ rev, auth.passwordChecked (.on (Γ.au mid)) m.1 rev GoInterface.nil) -∗ Φ t) ∗
    □ (∀ d, ⌜d ≠ authNotEnabledDesc⌝ -∗ Ψe d) ∗
    □ (auth.enabledVerdict (.on (Γ.au mid)) false -∗ Ψe authNotEnabledDesc))
-- table arm: authon.etcdAuthenticateSpecV Γ mid
```

What (a3) costs in proofs:

- `etcd_authenticateHandlerOk` is re-proved at `etcdAuthenticateSpecWMd`. It needs `v3rpc`'s `togRPCError`
  to map `auth.ErrAuthNotEnabled` to the status with `authNotEnabledDesc` (`auth.go:59-63`), and any other
  error to some description.
- `etcdAuthenticateSpecV_M` is re-proved at `Γ.au mid = γa`, and `Serve_dist.authnPos.law` is restated at
  the new contract.
- A new `_D` gives `New_user_dist`'s post:
  - success: `tokLogD` and `passwordChecked … nil`, the left disjunct;
  - `ErrAuthNotEnabled`'s description: `enabledVerdict … false`, the right disjunct, which `getToken` turns
    into a success.

  The client axiom's statement is unchanged.

The fake server of §1 then fails: its error is at `authNotEnabledDesc`, whose `Ψe` needs `enabledVerdict
(.on (Γ.au mid)) false`, a recorded state of a name the program does not choose.

Open for (a)'s review: whether a member at `Γ.au mid` can answer `ErrAuthNotEnabled` at an auth-on view
(an `AuthDisable` was applied). This is true of etcd, and (a2) then gives the verdict honestly.
`New_user_dist`'s right disjunct exists for exactly this case.

## 4. Stale docstrings (trusted text; proposed, not edited)

1. **Line 38 of 13 axiom files** in `Proof/.../examples/etcd/dist/`: `KVPutOnDist`, `KVGetOnDist`,
   `KVDeleteOnDist`, `TxnCommitOnDist`, `LeaseGrantOnDist`, `LeaseRevokeOnDist`, `LeaseLeasesOnDist`,
   `NewUserDist`, `AuthUserAddDist`, `AuthUserGrantRoleDist`, `AuthRoleAddDist`,
   `AuthRoleGrantPermissionDist`, `AuthAuthEnableDist`. Current:

   > … where no proof establishes the protocols of any bytes and `etcdSvc`'s entry is `etcdSvcRest`'s,
   > with no law.

   Proposed for the twelve with defined entries:

   > … where no proof establishes the protocols of any bytes. Since #84 part 2 AO3 `etcdSvc`'s auth-on
   > entry for this method is defined (`etcdSvcOn`, `SvcOnDefs.lean`), and AO2's `_D` lemma derives this
   > axiom's post from it (`notes/p2-AO.md`); what is missing is the client side's proof over the transport
   > (`Invoke` over the net extension, reading the entry off the address's table).

   For `NewUserDist`, after §3.2's follow-up (a) (under interim (b) its current text is true again, and it
   stays):

   > … Since #84 part 2 AO3 the auth-on `Authenticate` entry is defined (`etcdAuthenticateSpecV`): a
   > success gives the token's `tokLogD` and the member's `passwordChecked` at `Γ.au mid`, and
   > `ErrAuthNotEnabled` (which `getToken` turns into a success) gives `enabledVerdict … false` at
   > `Γ.au mid`; `etcdAuthenticateSpecV_D` derives this axiom's post (`notes/axiom-review/p2-AO3.md`).

   `LeaseTimeToLiveOnDist`'s text (line 38) stays true.

2. **`WatchDist.lean` line 54.** Current:

   > For an auth-on view the entry is still `etcdSvcRest`'s and the argument above stands.

   Proposed:

   > For an auth-on view the entry is defined since #84 part 2 AO3 (`authon.etcdWatchSvcOn Γ mid`, over
   > `watchSrvAtVOn`: the member's `watchDnT` at `memberWV`'s names, the create's
   > `authPubLbM (.on (Γ.au mid))`), binding the handler to `Γ` and `Γ.au mid` as the auth-off entry does;
   > the argument below applies to it, rechecked at step O4 (`notes/axiom-review/p2-AO3.md` §2.4).

3. **`WatchDist.lean` line 94.** Current:

   > (since #84 part 2 W (c), 2026-12-05, an auth-off view's is defined, `etcdWatchSvc`, per stream: …)

   Proposed:

   > (since #84 part 2 W (c), 2026-12-05, an auth-off view's is defined, `etcdWatchSvc`, and since AO3 an
   > auth-on view's, `authon.etcdWatchSvcOn`, per stream: …)

   The rest of the sentence is unchanged.

4. **`Spec/.../ServeDistCanonical.lean` lines 44 and 46** (condition L). Current:

   > `etcdSvcRest` has no law … a law for `etcdSvcRest`

   Proposed:

   > `etcdSvcRest` (since AO3 only an auth-on view's `LeaseTimeToLive` and `Authenticate`) has no law, and the defined auth-on entries (`etcdSvcOn`, #84 part 2 AO3) read
   > `Γ.ls mid`/`Γ.au mid` only at `Γ.auth = true`, where the tie is required … a law for `etcdSvcRest`
   > at auth off, an auth-on entry read at `Γ.auth = false`

5. **`Spec/.../ServeDistCanonical.lean` line 83** (C3). Current:

   > and on `etcdSvcRest` having no law; a law for an auth-off Maintenance or Auth method must be
   > re-checked against this bound.

   Proposed:

   > and on every defined entry's replies being covered: the auth-on entries (`etcdSvcOn`, AO3) are
   > served at `Γ.auth = true`, where `grpcRepliesFit` is premised; `etcdSvcRest`'s methods have no law,
   > and a law for an auth-off Maintenance or Auth method must be re-checked against this bound.

`ServeDist.lean:60` and `NewServerDistCanonical.lean:257` mention `etcdSvcRest` as history or a plan.
They stay true.

## 5. Re-review of (b) (`b19ef05b23`; 2026-12-05, narrow fresh review)

**Verdict: SURVIVES on all three points.** The reviewer's Go check is copied to
`examples/axiomcx/authnounimpl`. It runs a fake server that serves other auth-on names (`KV.Range` answering
`ErrAuthNotEnabled`, `Auth.UserAdd`) but not `Authenticate`. `New` with a user name then fails with
`Unimplemented: unknown method Authenticate`. With `examples/go.mod` the test passes.

1. **`New` against a fake server fails.**
   - Under `clientCfgOk`, `New` issues exactly one RPC, `getToken`'s `Authenticate`
     (`client/v3/client.go:297`). `NewClient` dials lazily, `autoSync` returns at once, `checkVersion` is
     skipped, and there is no health check.
   - With `Authenticate` at `etcdSvcRest` (no law), a program proving `grpcServes` for its server must leave
     the method unregistered.
   - `unknownStreamDesc = null` closes `UnknownServiceHandler`, so the call gets `Unimplemented`.
   - clientv3 neither maps `Unimplemented` to `ErrAuthNotEnabled` nor retries it, so `New` fails. That is
     `New_user_dist`'s error arm, which allows it.
2. **Sweep of error-to-success conversions.** `getToken`'s `ErrAuthNotEnabled` is clientv3's only
   conversion of an error into a success. It is reached three ways:
   - `New`;
   - `refreshToken`, which then retries the original call, so the call's own result is still the server's;
   - `streamClientInterceptor`, before every stream open: `WatchOn_dist`'s `Watch`.

   **The stream path is new to this review**: §2 above, and the first review, missed it. Its two cases:
   - A fake server gives `Unimplemented`, then `isHaltErr`, then a canceled response.
   - A real member with auth not yet enabled gives an anonymous stream, which `watchCheckedD`'s `""` user
     allows.

   Everywhere else errors stay errors (`toErr` is never `nil`, ...).
3. **What (b) leaves open.**
   - The 14 entries' `_M` lemmas do not depend on `Authenticate`.
   - The `_D` lemmas take `tokAttV`, whose log arm needs `tokLogD`. Only the `Authenticate` entry supplies
     `tokLogD`, and the table no longer uses it. So **retiring the client axioms over the entries is blocked
     on follow-up (a)** (§3.2).
   - `Serve_dist.authnPos.law` is currently unused.
