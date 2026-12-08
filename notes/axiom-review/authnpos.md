# Review: authnPos (P1, P2, A′): the consistent index is positive at an `Authenticate`'s apply, and the reply's token says so (#84 part 2)

**Fresh non-author review, 2026-12-08.** Branch `p2-authnpos/2026-12-08`, three commits:
- `f4c497fb45`: the ledger entries P1, P2 and A′, with A′'s as-built note;
- `ba02a63f06`: P1 and P2;
- `7fa4533e19`: A′ and the proof of `Serve_dist.authnPos.law`.

The diff is `git diff f4c497fb45^ 7fa4533e19`. The later merge of `lean` (`319cd39dec`) is not reviewed. The ledger
entries are the last three of `notes/specs-only/ledger.md`, all dated "2026-12-07".

**Sources.**
- Go: etcd at the pin `a86c6b486`, the fork `upamanyus/etcd`, `etc/goose.py:609`. Read from the module cache copy
  `github.com/upamanyus/etcd/server/v3@v3.0.0-20261205215301-a86c6b48653c`.
- Lean: read only, at the worktree's `319cd39dec`. The definitions this review cites are the same as at
  `7fa4533e19`. No Lake or Lean was run, so this review does not check that the branch builds.
- Reach: found by hand, and by a textual closure of my own over `Proof/` and `Spec/`. The closure takes every `def`
  or `abbrev` that mentions a changed name, and repeats. It over-approximates through short names, and it misses
  names with non-ASCII letters (`resultΨM`), so every chain below was checked by reading. I then compared this with
  the coordinator's `nomention` report (full VM build at `319cd39dec`). §3 says which items came from where.

**Go check:** none new. `examples/axiomcx/tokidx/tokidx_test.go` already measures the fact at the pin: a simple
token's index is the `Authenticate` entry's index − 1. This review checks by reading that this index is ≥ 1 on
every boot path (§2).

**Verdict.**
- **`EtcdServer.Authenticate.spec`** (an exported proved result, `server_authenticate_on`, `Results.lean:2294`). Its
  success post gains `⌜auth.tokIdxPos c.token⌝`, so it **claims more**. **Survives**: it is proved, and true of Go
  (§2).
- **`EtcdServer.applyEntryNormal.spec` and `.specOn`** (the v3 arm's pre gains
  `ciEff + 1 = m.index ∧ 1 ≤ ciEff`), **`EtcdServer.apply.specAt`** (premise `f0 − 1 ≤ ciEff`) and
  **`EtcdServer.applyEntries.specBatchAt`** (premise `ai ≤ ciEff`). These are stronger premises, so all four
  **claim less**. Their only callers are proofs, and those discharge the premises from facts they already had (§4).
  There is no vacuity: the new premises are exactly what Go's state satisfies, and the callers already held them.
- **The defs** `authnCtx` (pre gains `1 ≤ idx`), `tokenProviderOkA/F/Ok` (the `assign` triple: a stronger pre and a
  stronger post), `auth.authenticated`, `apply.authnOut`, `authnAnsM` and `AdminReq.extraPre .authenticate`. No
  axiom has any of them in a post. Where an axiom reaches them, they sit inside a **premise** (a server fact). There:
  - `authnOut` is the wait registry's result predicate, so it is invariant there;
  - `authnCtx` and the `assign` triple are nested contracts, where the change is not comparable either way;
  - none of these axioms calls `Authenticate` or `assign`, or waits on an `Authenticate` id.

  So each such axiom **means the same in effect and survives** (§3 table). The one caveat is the `WithRoot`
  finding below. It is pre-existing in kind, but it is now explicit.
- **`tokIdxPos` moved** from `etcdserver/TokLog.lean` to `auth/Tokens.lean:55`, with the same body.
  `SvcOnDefs.lean`'s `R1At`, `hdrBindV` and `principalBindV` now name it `auth.tokIdxPos`. The meaning is the same
  (§5). Every axiom that reaches only `tokIdxPos` through `etcdSvcOn` is **unaffected**.
- **`Serve_dist.authnPos.law`** is now a theorem, `Serve_dist.authnPos_law_holds`. No linked result uses it yet. The
  proof is a `grpcHandlerOwnOkMd_spec_mono` at an identical spec, `client.etcdAuthenticateSpecWPMd` =
  `authon.etcdAuthenticateSpecWLMd` (§6).
- **Top-level statements** (`Spec/.../etcd/{all,dist}/TopLevelRobustness.lean`) reach none of the changed names.
- **No Go bug.** No unsound proof step. **One design finding, not blocking (F1, §7):** `authnCtx`'s new `1 ≤ idx`
  makes the provider's `assign` contract unusable for `authStore.WithRoot`, which calls `assign` at index 0
  (`store.go:1188`).

## 1. What changed

- **P1** (`Spec/.../EtcdServer__applyEntryNormal.lean:100-104`, `ModeSpecs.lean:88-92`). The v3 arm's pure part
  gains `⌜uint.Z (ciEff γ st.k) + 1 = uint.Z m.index ∧ 1 ≤ uint.Z (ciEff γ st.k)⌝`. The proof reads it (`Hcep`,
  `EtcdServer__applyEntryNormal.lean:1183`) and passes `Hcep.2` to `apply.adminExtra_authenticate`
  (`:1981`).
- **P2.**
  - `apply.specAt` gains `uint.Z (f0 - 1) ≤ uint.Z (ciEff γ st.k)`
    (`Spec/.../EtcdServer__apply.lean:98-99`).
  - `applyEntries.specBatchAt` gains `uint.Z ai ≤ uint.Z (ciEff γ st.k)`
    (`Spec/.../EtcdServer__applyEntries.lean:77`).
- **A′, in `auth/InvAuth.lean`.**
  - `authnCtx` (`:927-937`) gains `⌜1 ≤ uint.Z idx⌝`.
  - The `assign` success post in `tokenProviderOkA/F/Ok` (`:984`, `:1014`, `:1048`) gains `⌜tokIdxPos t⌝`.
  - `authenticated`'s success arm (`:3430-3434`) gains `⌜tokIdxPos tok⌝`.
- **A′, the chain from the store to the reply.** Each step gains the conjunct:
  - `apply.authnOut` (`apply/AuthStepsX.lean:1452-1458`);
  - `Authenticate.specX`: a premise `1 ≤ uint.Z x` (`:1470`);
  - `AdminReq.extraPre .authenticate`: `⌜1 ≤ uint.Z x⌝` (`AdminChain.lean:153`);
  - `authnAnsM` (`ReqOn.lean:310-320`) and `appliedOkM_authn`/`authnRaft_on` (`AuthnOn.lean`);
  - `EtcdServer.Authenticate.spec`'s post (`Spec/.../EtcdServer__Authenticate.lean:77-79`);
  - the handler's `authnAns` (`AuthnServedOn.lean:93`).

  The simple provider proves the new post from `authnCtx`'s bound (`tokenSimple_assign`, `TokenSimple.lean:391-436`).
  The nop provider proves it because its `assign` always fails.
- **A′, the client side** (`client/v3/AuthnSpec.lean:102-126`). New: `etcdAuthenticateSpecWPMd`/`PMd`, and
  `etcdAuthenticateSpecWMd_P` (WMd ⊢ WPMd, the continuation ignoring the index). The old `etcdAuthenticateSpecWMd`
  text is unchanged. `etcd_authenticateHandlerOkMd` is now derived from `…MdP` through `grpcHandlerOwnOkMd_spec_mono`.

The as-built note says the `assign` post gives only `tokIdxPos t`, not `t = simpleTok pre idx`. That claims less than
the entry's text, and authnPos needs no more. I agree.

## 2. The Go fact: the index `Authenticate` reads is ≥ 1

- The apply builds the context with `AuthenticateParamIndex = a.options.ConsistentIndex.ConsistentIndex()`
  (`etcdserver/apply/backend.go:157-158`).
- `authStore.Authenticate` passes it to `tokenProvider.assign` (`auth/store.go:337-362`).
- `tokenSimple.assign` makes `fmt.Sprintf("%s.%d", prefix, index)` (`auth/simple_token.go:215-227`).

So the token's index is the consistent index read during the apply.

**`ciEff + 1 = m.index` in the v3 arm.**
- `apply` (`server.go:1936-1952`) takes the v3 arm iff `e.Index > ConsistentIndex()`, and then sets the applying
  index.
- After each normal entry, the deferred `SetConsistentIndex(e.Index)` runs (`server.go:1984-1993`). For a conf change
  it is the tx hook (`server.go:2491-2497`, via `LockInsideApply`, `storage/schema/membership.go:59`,
  `backend/batch_tx.go:111-119`), or the direct set when validation fails (`server.go:2052-2057`).
- `Authenticate` writes nothing before it reads the index, so the hook has not moved it yet.
- So when the batch starts with `ci ≥ f0 − 1`, the first entry above `ci` is at `ci + 1`, and each later one is the
  previous index + 1.

`ConsistentIndex()` falls back to the backend's stored value when the in-memory one is 0 (`cindex.go:105-115`).
That fallback is the model's `ciEff` (`InvApply.lean:180`).

**`ci ≥ 1` at any normal entry's v3 apply.**
- **Fresh boot, single member or new cluster.** Raft's `StartNode` writes the members' `ConfChangeAddNode` entries
  at indices `1..n`. Applying index 1 runs `AddMember` → `MustSaveMemberToBackend` → `LockInsideApply` → hook, so
  `ci = 1`. A normal entry is at index ≥ `n + 1` ≥ 2, so `ci ≥ 1` there.
- **Joining member** (`existing` cluster, empty log, `RestartNode` with no peers). The leader sends either the
  cluster's entries from index 1, whose first is the boot `AddNode` (as above), or a snapshot at index ≥ 1 (next
  bullet).
- **Boot or recovery from a snapshot.** `SetBackend` resets the in-memory index to 0 (`cindex.go:152-158`). The next
  read returns the snapshot backend's stored index, which is the snapshot's index ≥ 1 (raft has no non-empty
  snapshot at 0). Entries ≤ it are `ApplyV2storeOnly`, which is not the v3 arm.
- **Restart.** The backend's stored index is ≥ 1 if anything was applied. Otherwise the WAL replays from index 1,
  which is the fresh case.

**Index 0 only from `WithRoot`.** `WithRoot`'s internal root token is the only index-0 token (`store.go:1181-1210`),
and no entry assigns it.

**How the proof models the cases** (`Proof/.../EtcdServer__apply.lean:650-668`):
- `hlow` and `hgt` give `ciEff = f0 − 1 + j = m.index − 1`.
- `hcpos`: suppose `ciEff = 0`. Then `m.index = 1`. `hiA`
  (`m.index = ai0 + |A ++ take j| + 1`) forces `ai0 = 0` and an empty applied prefix. Then `srv_first_entry`
  (`SrvRaftLog.lean:1138-1160`, from `srvRaftLogInv`, which is proved) says `m` is the boot `AddNode`, `typ = 1`,
  which contradicts `h0 : typ = 0`.
- A snapshot or restart start has `ai0 ≥ 1`, so `m.index ≥ 2` directly.
- A joining member's log is the cluster's from index 1: `srvRaftLogInv` is over the cluster's log
  (`γ.pre = []`).

So every case is modelled, and none is excluded by a new assumption.

## 3. Reach, per axiom

The changed definitions reach axioms in three ways:
- **(a) The store's contracts**, inside the server facts:
  - `isServerReadM` → `srvReadFieldsAtM` (`ReadOn.lean:70-98`) → `srvKVInvsU` → `srvKVInvs` (`KVApplyOn.lean:501-503`)
    → `authHistTie` (`:466-468`) → `auth.authInv` (`InvAuth.lean:1562`) → `tokenProviderOk` → the `assign` triple
    (pre `authnCtx`, post `tokIdxPos`);
  - also `srvKVInvsU` → `srvUberOn` → `isAuthStepsX` (`apply/AuthStepsX.lean:91-155`): `Authenticate`'s triple, with
    pre `authnCtx` and post `auth.authenticated`;
  - and `tokenProviderOkA` (`AuthSrv.lean:582`).
- **(b) The wait registry**, inside `isServerReqM`: `srvReqFieldsAtM` (`ReqOn.lean:571-574`) → `waitInvM` (`:548`) →
  `reqWaitRM` (`:542-545`) → `resultΨM` → `resultΨOn` (`:194-198`) → `resultIsWOn` (`:143-155`) → `authnArM`
  (`:107`) → `adminAuthnAr` (`:94-102`) → `apply.authnOut`. This is how `tokIdxPos` reaches the `isServerReqM`
  axioms. My closure missed this path (it drops `Ψ`), and I found it by hand.
- **(c) The table** `etcdSvcOn` (`SvcOnDefs.lean`): `R1At`, `hdrBindV` and `principalBindV` mention `tokIdxPos`,
  renamed only. The table's `Authenticate` entry `etcdAuthenticateSpecV` (`SvcOnDefs.lean:394-399`) and
  `client.etcdAuthenticateSpecWMd` (`AuthnSpec.lean:79-83`) are unchanged.

**How polarity works in a premise.**
- A Hoare triple that sits inside a premise is covariant in its post: a stronger post makes the premise stronger,
  so the axiom claims less. It is contravariant in its pre: a stronger pre makes the premise weaker, so the axiom
  claims more. The `assign` triple and `isAuthStepsX`'s `Authenticate` triple change both, so the premise is
  **incomparable** to the old one.
- The wait registry's predicate is both given (`Trigger`) and received (`Wait`), so it is **invariant**. A change
  matters only to an axiom that triggers or waits on an `Authenticate` id.
- No axiom below calls `Authenticate`, `assign` or `WithRoot`'s auth-on branch inside the code it states, and none
  triggers or waits on an `Authenticate` id. Their Go arguments never use these contracts, and the instances the top
  level supplies are the real server's: the simple and nop providers, which are proved to meet the new contract.
  So **same meaning in effect** for all of them.

| Axiom | Changed names reached (where) | Position | Verdict | Found by |
|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | (a) `authInv`, `tokenProviderOk(A)`, `authnCtx`, `authenticated`; (b) `authnOut`, `tokIdxPos` | pre: `isServerReqM`, `isServerReadM` (`Spec/.../EtcdServer__leaseTimeToLive.lean:144`), nested triples and the wait invariant | incomparable in form, same in effect; survives | me and the list |
| `EtcdServer.rangeStream.wp_proof` | same (`Spec/.../EtcdServer__rangeStream.lean:75`) | pre | same; survives | me and the list |
| `etcd_dist.Serve_dist.wp_proof` | same, via `memberUpL`/`memberUpOnL` → `isServerReadM` (member facts); (c) through `etcdAddrAtW` | pre (member facts); table premise: only the renamed `tokIdxPos` | same; survives | me and the list |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | same (`Spec/.../NewPeerHandlerDist.lean:88`, `isServerReqM`, `srvPeerServeOk` → `isServerReadM`) | pre | same; survives | me and the list |
| `auth.authStore.AuthInfoFromTLS.wp_proof` | (a) `authInv` directly (`Spec/.../authStore__AuthInfoFromTLS.lean:30`), and through it `tokenProviderOk`, `authnCtx`, `tokIdxPos` | pre; `AuthInfoFromTLS` reads the peer cert and never calls `assign` | same; survives | me and the list |
| `EtcdServer.monitorStorageVersion.wp_proof` | (b) `authnOut`, `tokIdxPos` (`isServerReqM`, `Spec/.../EtcdServer__monitorStorageVersion.lean:54`) | pre, the wait invariant; it waits only on its own non-`Authenticate` request, where `adminAuthnAr`'s left arm holds | same; survives | me and the list |
| `EtcdServer.monitorClusterVersions.wp_proof` | (b) through `srvMonitorPermitM` → `isServerReqM` | pre, the wait invariant; its requests are `ClusterVersionSet` | same; survives | list (my closure listed it; I traced the chain after) |
| `etcd_noRefusal` | (b) `isServerReqM` (`NoRefusal.lean:77`) | premise; the conclusion is about the listener's refusals | same; survives | me and the list |
| `etcd_noOtherRefusal` | (b) `isServerReqM` (`NoRefusal.lean:109`) | premise | same; survives | **me only.** Not in the list, probably because no root's trust base reaches it. The verdict is the same either way. |
| `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` | (b) `isServerReqM` (`Spec/.../peerMemberPromoteHandler__ServeHTTPRaft.lean:48`) | premise | same; survives | **me only** (as for `etcd_noOtherRefusal`) |
| `etcd_dist.Watch_dist`, `RequestProgress_dist`; `authd.{Auth_AuthEnable,Auth_RoleAdd,Auth_RoleGrantPermission,Auth_UserAdd,Auth_UserGrantRole,KV_DeleteOn,KV_GetOn,KV_PutOn,Lease_GrantOn,Lease_LeasesOn,Lease_RevokeOn,Lease_TimeToLiveOn,New_user,Txn_CommitOn,WatchOn}_dist` | (c) only: `tokIdxPos` through `etcdSvcOn` (`membersAt`/`etcdAddrAt`/`*ClientAt`) | premise (and `servedBy` re-exports, as in `c2-writegrant.md` §3) | same meaning: the text moved and did not change; unaffected | me and the list |
| `etcdhttp.versionHandler.wp_proofRaft` | my closure reached it only through a short-name suffix match (`memberAt`); not in the list | none found by reading | unaffected | me only, judged a false positive |
| `auth.NewAuthStore.wp_proof` | none: its post gives `isReqAuth`, `authApplyOk` (the `.off` `apply.isAuthStore`, `Contracts.lean:271`, with no `authenticated`/`authnCtx`), and its pre `tokenProviderOff` | none | unaffected | me |

`applyEntryNormal.spec(On)`, `apply.specAt`, `applyEntries.specBatchAt`, `authnAnsM` and `etcdAuthenticateSpecLMd`
reach no axiom. My closure found none, and neither did the list.

## 4. Callers of `apply` and `applyEntries`, and the discharge (P2)

- **Go.**
  - `applyEntries` has one caller, `applyAll` (`server.go:995`).
  - `apply` has one caller, `applyEntries` (`server.go:1244`).
- **Lean.**
  - `apply.specAt`/`spec` is used by `applyEntries.wp_proofBatch` (`EtcdServer__applyEntries.lean:202-204`). It
    passes `Hci` rewritten at `ai + 1 − 1 = ai`.
  - `applyEntries.specBatchAt` is used by `applyAll.wp_proofBatch` (`EtcdServer__applyAll.lean:192-198`). There
    `ai = |A| ≤ |ghostOf rp A| ≤ g − ai0 ≤ g ≤ ciEff`. These are `applyAll`'s existing premises:
    - `uint.Z ai = A.length`;
    - `uint.Z g ≤ uint.Z (ciEff γ st.k)` (`Spec/.../EtcdServer__applyAll.lean:76`);
    - `uint.Z g = ai0 + |ghostOf rp A|`;
    - `hGl` (`EtcdServer__applyAll.lean:133`), which gives `|ghostOf rp A| ≥ |A|`.
  - `SDRun.lean:46,52` only rewrite the specs' `match_1`.
  - `ApplyAllSnap.lean:47` uses `applyEntries.specNil` (the empty batch), which is unchanged.
  - `Results.lean:205` (`applyEntries_model`) and `:239` (`applied_log_at`) restate the specs. These are exported
    results that now claim less, by the same premises.
- **No vacuity.**
  - `loopOk γ st (f0 − 1)` (`InvApplier.lean:111`) is `st.p = max(ciEff, f0 − 1)`. With P2 it is `st.p = ciEff`,
    which is Go's state at a batch's start: the stored index is never behind the applied index.
  - `applyAll`'s premise already held `g ≤ ciEff ≤ g`, and the run's invariant held `ai ≤ ciEff`
    (`InvRunRes.lean:283-286`, as the ledger cites).
  - Inside `apply`, the loop invariant's
    `ciEff(st') = if j = 0 then ciEff st else max(ciEff st, f0 − 1 + j)` gives the lower bound at every entry.
    `apply`'s post gives `ciEff = max(ciEff₀, appliedi) ≥ appliedi`, so a chained call meets the premise again.
- **P1's proof is sound.** No new hypothesis is introduced: `Hfb`, `hiA`, `hgt` and `Hstj` are all from before. The
  ledger asked for a check of the joining-member and snapshot cases, and §2 shows both are covered.

So the spec edits do what the ledger entries say: P1 and P2 claim less, and A′'s post claims more. A′'s `assign`
post is weaker than the entry's text (`tokIdxPos`, not `= simpleTok pre idx`), which the as-built note records.

## 5. The rename

The old body in `TokLog.lean` was
`∃ pre idx, t = auth.simpleTok pre idx ∧ auth.tokPrefixOk pre ∧ 1 ≤ uint.Z idx`. The new body
(`auth/Tokens.lean:55-56`, namespace `Perennial.EtcdGrove.auth`) is the same, with names resolved in `auth`.

No unqualified `tokIdxPos` is left outside `auth/`. The four sites in the trusted `SvcOnDefs.lean` (`:63`, `:73`,
`:300`, and `R1At`'s docstring) read `auth.tokIdxPos`. **Exact.**

## 6. `Serve_dist.authnPos_law_holds`

The law's statement (`AuthOnKVLaws.lean:111-122`) has `client.etcd_authenticateHandlerOkMd`'s premises, the slot
written out, and the spec `authon.etcdAuthenticateSpecLMd`.

The proof (`AuthOnKVLawsLinked.lean:93-102`):
- unfolds `client.authnSlot` in `etcd_authenticateHandlerOkMdP`;
- applies `grpcHandlerOwnOkMd_spec_mono` with an `iexact` between `etcdAuthenticateSpecWLMd` and
  `etcdAuthenticateSpecWPMd`, whose texts are identical (`AuthOnAuthn.lean:69-73`, `AuthnSpec.lean:105-110`).

It is in a linking module, as the tiers require. No result consumes it yet.

## 7. Finding F1 (design, not blocking): the `assign` contract now excludes `WithRoot`'s call

`authStore.WithRoot` (`store.go:1181-1210`) calls `as.tokenProvider.assign` with
`AuthenticateParamIndex = uint64(0)`, for the internal root token used for lease revocation and health checks
(`server.go:886`, `etcdhttp/health.go:222,434`). With A′, `authnCtx` requires `1 ≤ idx`, so no caller can ever
use the `tokenProviderOk*` contract for that call.

Today nothing breaks: `WithRoot` is proved only in its auth-off branch (`auth/authStore__WithRoot.lean:27-39`), which
returns before `assign`. But the ledger's A′ decision names N3's milestone 4 as needing `WithRoot`'s index-0 token,
and M2 also edits this contract. Proving `WithRoot`'s auth-on branch will need an `assign` clause that admits index 0.

It also makes one fact explicit: the axioms' premise `authInv` holds the provider only as a contract, not pinned to
`*tokenSimple`, so the contract says nothing of `assign` at index 0. That was already so in practice under the old
text, since no caller holds `freshOk` for `<prefix>.0`.

**Concrete fix, for M2 or N3, not needed to land:**
1. Index `authnCtx` by its index (`authnCtx M ctx idx`).
2. Drop `⌜1 ≤ uint.Z idx⌝` from it.
3. Give `assign`'s success post `⌜1 ≤ uint.Z idx → tokIdxPos t⌝` (or the entry's original `t = simpleTok pre idx`).

`Authenticate.specX` already has `1 ≤ x`, so the chain above it is unchanged. At least, record in the ledger, under
A′'s entry or M2's, that `authnCtx`'s bound excludes `WithRoot`.

## 8. Go code

No bug found. `WithRoot`'s index-0 token is by design (`<prefix>.0` with a fresh random prefix each time), so it
cannot collide with an entry's token.
