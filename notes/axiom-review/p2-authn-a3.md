# Axiom review: #84 part 2 (a3), `etcdSvcOn`'s `Auth/Authenticate` entry defined (`notes/p2-authn.md` §9)

(Go files are stored with a `.txt` suffix under `p2-authn-a3-gotest/`; rename to run.)

**Under review**: branch `p2-a3/2026-12-06` at `dc97469ef8`, the drafted text of `notes/p2-authn.md` §9.3 (not
yet applied in the tree): `etcdSvcOn`'s `/etcdserverpb.Auth/Authenticate` arm moves from `etcdSvcRest` to
`.unary ⟨authenticateReqWire, authenticateRespWire, authon.etcdAuthenticateSpecV Γ mid, false⟩`, with

```lean
etcdAuthenticateSpecV Γ mid := fun _md m Φ Ψe => iprop(
  (□ ∀ d, (⌜d = authNotEnabledDesc⌝ -∗ auth.enabledVerdict (.on (Γ.au mid)) false) -∗ Ψe d) ∗
  ∀ t, tokLogD Γ.kv.rlog t m.1 -∗ (∃ rev, auth.passwordChecked (.on (Γ.au mid)) m.1 rev GoInterface.nil) -∗ Φ t)
```

No axiom's text changes; `Serve_dist.wp_proof` (`Spec/.../dist/ServeDist.lean`) and every client axiom that reads
`etcdSvc` at an auth-on view change meaning. Go: the etcd fork at the pin `a86c6b486` (`etc/goose.py`, the
`examples/go.mod` replaces), from the module cache; go1.27.3.

**Reviewer**: fresh, non-author (no Lean was built or run; the Lean half of §4 is argued from the definitions,
not built).

**Verdict**: the entry's three claims about a real member are **true of Go** (claims 1-3 below, with a real
3-member cluster test). But the change **re-opens AO3's refutation** (`notes/axiom-review/p2-AO3.md` §1):
the error clause that was added to close it is dead at the gRPC layer. `handlerErrOut` asks a handler for
`Ψe m` only when `m ∈ handlerDescs = [futureRevDesc, compactedDesc]`, and `authNotEnabledDesc` is not in
that list. So a fake server that registers only `Authenticate` and always answers `ErrGRPCAuthNotEnabled`
meets the entry without supplying `enabledVerdict`. `New_user_dist`, which is unchanged, then succeeds with a
post that is `False` at a view the fake chose. **REFUTED as drafted** (§4). Fix options are in §5.

## 1. The plain verdict: `authNotEnabledDesc` only with `enabledVerdict (.on γa) false`. TRUE of a real member, but vacuously so

`enabledVerdict (.on γa) false` is `∃ i st, authStateAt γa i st ∗ ⌜st.enabled = false⌝`
(`auth/Model.lean:989`), where `authStateAt` is `monoListIdxOwn γa.hist i st` (`:639`).

**Where the description comes from (the pin).**
- The string `"etcdserver: authentication is not enabled"` occurs once in server and api:
  - `rpctypes.ErrGRPCAuthNotEnabled = status.Error(codes.FailedPrecondition, …)` (`api/v3rpc/rpctypes/error.go:72`);
  - it is reached only through `toGRPCErrorMap[auth.ErrAuthNotEnabled]` (`server/etcdserver/api/v3rpc/util.go:88`).
- `auth.ErrAuthNotEnabled`'s own message is `"auth: authentication is not enabled"` (`auth/store.go:60`). So the
  `codes.Unknown` fallback (`util.go:101-103`) of it, or of an error wrapping it, never yields the exact
  description. No other server error has that message.
- `togRPCError` passes `context.Canceled`/`DeadlineExceeded` (and wraps of them) through unchanged. Their
  descriptions are grpc's context messages.
- The unary interceptor (`interceptor.go:47-76`) returns `ErrGRPCNotCapable`, `ErrGRPCNotSupportedForLearner`,
  `ErrGRPCInvalidClientAPIVersion` and `ErrGRPCNoLeader`. None of them has this description.

**The sources of `auth.ErrAuthNotEnabled` on `Authenticate`'s path.**
- `CheckPassword` returns it if `!as.IsAuthEnabled()` (`store.go:366-367`). This is `EtcdServer.Authenticate`'s
  front check, in every iteration of the retry loop (`v3_server.go:885-896`).
- The apply-time `authStore.Authenticate` returns it if `!as.IsAuthEnabled()` (`store.go:338-339`), called from
  `applierV3backend.Authenticate` (`apply/backend.go:157-159`) and returned through `raftRequest`
  (`v3_server.go:910-912`). This is the race the review asked about: an `AuthDisable` applied between the front
  `CheckPassword` and the apply of the `InternalAuthenticateRequest`.
- `as.enabled` is written only by `AuthEnable` (`:294`), `AuthDisable` (`:321`, after the commit), `Recover`
  and `NewAuthStore`, each the flag of a state the store passes through.

**Why the clause is vacuous for a real member.** Every auth-on member's history starts at
`[auth.bootState]` with `bootState = ⟨false, 0, ∅, ∅, ∅⟩` (`auth/Steps.lean:103`; `dist/MemberNames.lean:41`,
`MemberLessor.lean:65`; `Serve_dist`'s docstring: `authNamesFreshD` needs the history at `[bootState]`; a
restart re-serving the same `Γ.au mid` is outside the no-crash line). So index 0 is always a disabled
recorded state, and the server can always supply `enabledVerdict (.on (Γ.au mid)) false`, whatever the
current flag is. The obligation is true, and it says nothing about the member's current state. The race
case is therefore covered without (a4)/(a5) being needed for truth.

**Converse** (the review's §9.5 item 4): after `AuthDisable` and a re-`AuthEnable`, a success's
`passwordChecked … nil` asserts `enabledVerdict … true` at some recorded state and the user in a snapshot.
That is the final iteration's `CheckPassword`, which read `as.enabled = true` (§2).

**Measured** (`p2-authn-a3-gotest/authn`, `authn_output.txt`):
- the run: a 3-member embedded cluster, simple tokens, auth on, 12 goroutines calling `Authenticate` at all
  three members over raw gRPC, while auth is disabled and re-enabled 8 times;
- 17971 calls, of which 13500 errors had the description `authNotEnabledDesc` (code `FailedPrecondition`);
- the only other error description was `etcdserver: authentication failed, invalid user ID or password`
  (650 calls, `InvalidArgument`);
- every member's WAL fold starts with auth disabled;
- 59 `Authenticate` entries were applied with auth disabled: the apply-path `ErrAuthNotEnabled` race occurs,
  and its answer has the same description.

## 2. `passwordChecked (.on γa) m.1 rev nil` on success: TRUE

`passwordChecked M u rev nil` (`auth/Reads.lean:73`) is `enabledVerdict M true ∗ ∃ v, authViewSnap M v ∗
⌜rev = v.atAuth.revision ∧ u ∈ v.atUsers.users⌝`.

`EtcdServer.Authenticate` returns success only after the last loop iteration (`v3_server.go:885-921`):
- `CheckPassword(r.Name, r.Password)` returned `nil`: `IsAuthEnabled()` was true, and the user was present in
  the locked read transaction, whose auth revision is `checkedRevision` (`store.go:365-397`);
- then `raftRequest` succeeded, and `checkedRevision == s.AuthStore().Revision()`.

The name checked is `r.Name`, which is the entry's `m.1`. The entry claims only `∃ rev`, so the OCC retry is
not needed for it.

**Measured**:
- every success's entry was applied with auth enabled (the WAL fold);
- no wrong-password call (every 7th call) succeeded: of 3821 successes, 0 had a wrong password.

The model side, that the flag and the read-transaction view are recorded states, is (a1)'s `authnStoreOk`, as
reviewed (`passwordChecked`'s 2026-11-16 fix). It was not re-reviewed here.

## 3. `tokLogD Γ.kv.rlog t m.1` on success: TRUE for simple tokens (the deployment's provider)

`tokLogD` (`etcdserver/TokLog.lean:78`) holds when a prefix of the requested log has an entry `m`, decoded as
an `InternalRaftRequest.Authenticate` of user `u`, at an index `≥ 2`, with
`t = am.simpleToken ++ "." ++ decimal(m.index − 1)` and `tokShape t`.

Go:
- the front end proposes `InternalAuthenticateRequest{Name: r.Name, SimpleToken: GenTokenPrefix()}`
  (`v3_server.go:898-910`; 16 letters, `simple_token.go:110-123`);
- the applying member computes the token as `fmt.Sprintf("%s.%d", prefix, ConsistentIndex())`
  (`backend.go:158`, `simple_token.go:215-227`);
- `ConsistentIndex()` during that apply is the previous entry's index, because:
  - every applied normal entry's deferred `SetConsistentIndex` raises it (`server.go:1984-1992`);
  - so does every conf change (`:2056`);
  - `GetUser` uses a read transaction (`schema/auth_users.go:25-30`), so the post-lock hook (`:2491-2497`)
    does not fire inside the apply;
  - entries at or below the consistent index are not applied (`:1946-1952`), and their waiters are never
    triggered (`:2007-2013`).
- The reply is the member's own apply's result for its own request id (`s.w.Trigger(id, ar)`).
- Index 1 of a new cluster is a bootstrap conf change, so the entry's index is at least 2.

The deployment uses simple tokens (`examples/etcd/dist/server/server.go:133`, `AuthToken: "simple"`). With
JWT, `tokShape` would be false and the claim would fail. That configuration is outside the deployment.

**Measured**: every one of 3821 tokens `<pre>.<N>` had, at index `N+1` in **all three** members' WALs, an
`Authenticate` entry of `alice` with `SimpleToken = <pre>`. This held with concurrent proposals from all
members, `AuthDisable`/`AuthEnable` entries and wrong-password calls interleaved. (The earlier single-member
measurement is `examples/axiomcx/tokidx`.)

What is not Go evidence: that the member's ghost requested log holds the entry (`memberWV`/R1,
`Serve_dist.authnPos.law`, still a hypothesis on the N3 lead, as for the other auth-on entries).

## 4. Refutation attempt: the AO3 fake server returns

**The gap.** The run contract a registered unary handler meets (`grpcServesEnt` → `grpcRunOkMd`,
`google_golang_org/grpc/InvGrpcBase.lean:1179-1189`) ends with `handlerErrOut Ψe err` (`:182-184`):

```lean
handlerErrOut Ψe err := ∃ m, descIs err m ∗ (⌜err ≠ nil ∧ m ∈ handlerDescs⌝ -∗ Ψe m)
handlerDescs := [futureRevDesc, compactedDesc]          -- InvGrpcBase.lean:169-170
```

`authNotEnabledDesc ∉ handlerDescs`. So a handler whose error has that description owes nothing about `Ψe`, and
the entry's clause `(⌜d = authNotEnabledDesc⌝ -∗ enabledVerdict …) -∗ Ψe d` is never used, by any server. The
client side agrees: grpc relays `Ψe d` to a caller only for `d ∈ handlerDescs` (`InvGrpcCallLib.lean:169,1120`;
`InvGrpc.lean:879`). §9.3's step "the entry's `□` clause at `m` then gives `handlerErrOut Ψe err`" is
provable, but only because the clause is not needed. §9.2's `_D` reading, that a `getToken` matching the
description "gives the right disjunct", cannot be obtained by any client proof over the table.

**The program** (the shape of `notes/axiom-review/p2-AO3.md` §1):
1. Allocate an auth history `γh` with authority `[]` and pick an auth-on view `Γ`:
   - `Γ.auth = true`;
   - `Γ.au mid := {hist := γh, cur := enc mid, …}`, injective through a field `enabledVerdict` does not read,
     so `New_user_dist`'s distinct-names premise holds.
2. `etcdAddr_set` (`S2Interim.lean:583`, no premise on `Γ`) mints `etcdAddrAt a Γ 0`, hence `membersAt [a] Γ`.
3. Serve on `a` a `grpc.Server` that registers only `Auth/Authenticate`. Its handler always returns
   `rpctypes.ErrGRPCAuthNotEnabled`.
   - `grpcServesEnt` lets every other entry go unregistered ("An entry `gs` does not register gets grpc's
     `Unimplemented`", `InvGrpcRun.lean:150-153`).
   - Before (a3), `Authenticate` was `etcdSvcRest`'s (no law), so this registration could not be proved
     (AO3 §3.1). After (a3), the handler meets the entry:
     - the success arm is never taken;
     - the error has `descIs err authNotEnabledDesc` and `srvErrOk` (a status error), and `handlerErrOut` is
       vacuous.
4. `clientv3.New({Endpoints: [a], Username: "alice", …})`. `New_user_dist` gives, on `err = nil`,
   `∃ mid rev, servedBy … ∗ (passwordChecked (.on (Γ.au mid)) … ∨ enabledVerdict (.on (Γ.au mid)) false)`.
   Both disjuncts need `monoListIdxOwn γh i st`, which contradicts the authority `[]`. So the post is `False`,
   and `if err == nil { panic("unreachable") }` is "proved" not to panic.
5. In Go, `New` succeeds: `getToken` maps the description to `rpctypes.ErrAuthNotEnabled` and returns `nil`
   (`client/v3/client.go:299-301`). `p2-authn-a3-gotest/fake` (a copy of `examples/axiomcx/authnotenabled`) passes:
   `fake_output.txt` shows "New succeeded against a fake server answering ErrAuthNotEnabled".

**Status**: the Go half is reproduced. The Lean half was not built under this review's constraints (no
Lake). It is AO3's construction, which the coordinator accepted on 2026-12-05. The one thing (a3) changes is
the `Authenticate` registration, now provable as argued in step 3.

**Through real etcd only** (the coordinator's item 4): no attack was found.
- (A) is always witnessed by the boot state.
- (B) and the token binding hold on every run measured.
- The posts of the client axioms that read the entry (`New_user_dist`) do not exceed it for a real member.

## 5. Polarity (§9.4), checked

- **`Serve_dist`**: the table sits in the precondition as `etcdAddrAtW`, a persistent fact minted for any `Γ`.
  `Serve_dist`'s content is that the real member's chain meets `grpcServes` of it, so the entry is the server's
  obligation. Inside `grpcRunOkMd`, `grpcSpecAt Spec … Φ Ψe` is given to the handler, and the handler must
  produce `Φ m'` or `handlerErrOut Ψe`. Hence:
  - claims (1) `tokLogD` and (2) `passwordChecked` are new claims about real etcd (true, §2-§3);
  - claim (3), the `enabledVerdict` on `authNotEnabledDesc`, is **no claim**, by §4's gating, and would be true
    anyway (§1);
  - (4), other errors: no claim.
- **The client axioms** take `membersAt`/`etcdAddrAt` in their preconditions, so each claims less, as §9.4 says.
  But that classification assumes only `Serve_dist` can back an address fact at an auth-on view (condition C).
  The generic grpc serve backs one for any program whose handlers meet the table. Condition C therefore holds
  only while every client axiom's post is implied by what the entries actually convey through grpc. For
  `New_user_dist`'s `enabledVerdict` disjunct, that fails (§4).
- **`servedBy` in posts**: as §9.4 says, a copy of the precondition's address fact; no new claim.

## 6. Fixes (not applied)

1. **Keep interim (b)**: `Authenticate` stays `etcdSvcRest`'s until the clause can bind. The rest of (a3) (the
   handler proof, `_M`, §9.1's lemma) can still land, unused by the table.
2. **Make the description relayed**: add `authNotEnabledDesc` to `handlerDescs`. This is a trusted grpc-side
   change, and it needs its own review against 7c-1b's finding (`notes/audit.md`, `grpc.ClientConn.Invoke`):
   no context or per-RPC-credential error on the client may carry the description (etcd's token bundle and the
   retry interceptor's `getToken`). It also makes every other auth-on entry's handler owe `Ψe authNotEnabledDesc`.
   The entries of the form `(□ ∀ d, Ψe d) ∗ …` are unaffected, but the KV and lease entries need checking.
3. Alternatively, drop or weaken `New_user_dist`'s `enabledVerdict` disjunct to something a fake's own view
   satisfies. This weakens a reviewed axiom's post. Check its users.

Whichever is chosen, re-run `p2-authn-a3-gotest/fake` as the negative test, and update `examples/axiomcx/authnotenabled`'s
docstring, which today says the interim (b) form is not refutable by it.

## Files

- `p2-authn-a3-gotest/authn/authn_test.go`: the real 3-member cluster test (claims 1-3); output `p2-authn-a3-gotest/authn_output.txt`.
- `p2-authn-a3-gotest/fake/fake_test.go`: the fake `Authenticate` server (§4's Go half); output `p2-authn-a3-gotest/fake_output.txt`.
- `p2-authn-a3-gotest/go.mod`: `examples/go.mod` with absolute local replaces. Run with
  `GOFLAGS=-mod=mod GOPROXY=off go test -v ./authn/ ./fake/`.
