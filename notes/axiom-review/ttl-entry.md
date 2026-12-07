# Review: TTL, `etcdSvcOn`'s `Lease/LeaseTimeToLive` entry, and the deletion of `etcdSvcRest` (#84 part 2)

**Fresh non-author review, 2026-12-07.** Branch `p2-ttl/2026-12-07` at `8b11cc53bb` (one commit on `912a619d26`:
`git diff 8b11cc53bb~1 8b11cc53bb`). The ledger entries are the last two of `notes/specs-only/ledger.md` (T1–T3).

**Sources.** Go: etcd at the pin `a86c6b486` (the fork `upamanyus/etcd`, module cache copy
`server/v3@v3.0.0-20261205215301-a86c6b48653c`), grpc-go v1.84.0, go1.27.3. Lean: read only, no Lake or Lean run.
**Go check:** `ttl-entry-gotest/` (`.go` files and `go.mod` stored with a `.txt` suffix, as the other reviews' tests;
drop it to run) (module `axrevttl`, f1's `go.mod` with the same pins), output in `ttl-entry-gotest/gocheck_output.txt`.
All three tests PASS.

**Verdict.**
- `Serve_dist.wp_proof` (auth on) claims more and **survives**. The new claim is that a real auth-on member's
  `LeaseTimeToLive` handler meets `etcdLeaseTTLSpecVOn`. It is true of the pin and is all proved below the axiom:
  `EtcdServer.LeaseTimeToLive.wp_proof` (over the proved `checkLeaseTimeToLiveKeys`), then `LeaseServer`, then
  `etcdLeaseTTLHandlerOkMd`, then `etcdLeaseTTLSpecVOn_M`. The Go check found no reply carrying a key the caller
  cannot read, out of 15,156 successes, 3 members and ~900 attach/detach races.
- `Lease_TimeToLiveOn_dist.wp_proof`: **unchanged** text (its docstring only). The new entry, through `_D`/`ttlPostD`,
  gives exactly its success post, less the heap and decode parts. The entry claims nothing that a server could not
  owe, and nothing of TTL or GrantedTTL.
- `grpc.ClientConn.Invoke.wp_proof` and `New_user_dist.wp_proof` (through `isNewClient`) claim more. A client can now
  call this method at an auth-on member and receive the entry's facts. That is true exactly when the server holding
  the address meets the entry, which is the previous item.
- Every other axiom is premise-only or unaffected (table below).
- The in-process strengthenings (`ttlAns`, `leaseTTLOut`, `etcdLeaseTTLSpecMdW`) are in proved specs only. No axiom
  states them.
- The deletion of `etcdSvcRest` leaves no reasoning hanging on its lawlessness (§4).
- No counterexample, no unsound claim, no Go bug.

## What changed

1. `etcdSvcOn Γ mid` (`S2Interim.lean:392`) maps `/etcdserverpb.Lease/LeaseTimeToLive` to
   `some (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, authon.etcdLeaseTTLSpecVOn Γ mid, false⟩)`. It used to be
   `etcdSvcRest Γ mid name`. The axiom `etcdSvcRest` is deleted, with its lines in `etc/tcb-baseline.txt`, four
   collections and `etc/heapfree-roots.txt`.
2. `authon.etcdLeaseTTLSpecVOn` (`SvcOnDefs.lean:341`) is heap-free:
   - `□ ∀ d, Ψe d` (errors carry nothing);
   - `∃ n m`, with `authPubLbM (.on (Γ.au mid)) n` and `lessorLb (Γ.ls mid) m`;
   - for every reply `r` with `r.id = req.1`:
     - the check `leaseCheckV … n`, with key verdict `leaseKeysVerdictFrom … m req.1 .read` when `Keys` is asked and
       `True` otherwise;
     - **new:** when `Keys` is asked, `leaseCheckV … n (fun info => [∗list] k ∈ r.keys, permVerdictFrom … n info k []
       .read nil)`;
     - then `Φ r`.
3. Proved specs strengthened by the same conjunct:
   - `v3rpc.ttlAns` and `v3rpc.leaseTTLOut` (`InvLeaseRead.lean`), as `leaseCheckFrom (srvTLSId s) E tok n …` over the
     owned keys `ks`;
   - `client.etcdLeaseTTLSpecMdW`, over `r.keys`.

   The conjunct was already in `EtcdServer.LeaseTimeToLive.spec`'s post; `ServerLeaseRead` dropped it ("F7 fork") and
   now passes it on. `LeaseServer`'s own `ErrLeaseNotFound` reply (`TTL -1`, no keys) builds the conjunct from the first
   check, weakened to the empty list. `leaseTTLOut_send` now freezes the reply at the same `kss` the check is over.
4. New lemmas in `AuthOnLease.lean`:
   - `etcdLeaseTTLSpecVOn_M`: under `memberWV`, at `E.authMode = .on (Γ.au mid)` and `γl = Γ.ls mid`, the entry gives
     the member's `MdW` at any `R`, the TTL row dropped;
   - `ttlPostD`;
   - `etcdLeaseTTLSpecVOn_D`.

## 1. `Serve_dist`: an auth-on member's `LeaseTimeToLive` meets the entry

**Polarity.** `Serve_dist`'s precondition holds `etcdAddrAtW a Γ wl mid` (`grpcAddrAt a (etcdSvcW …)`). At `Γ.auth =
true` that is `etcdSvcOn Γ mid`. Holding it obliges the axiom to serve the table: every call that meets an entry gets
the entry's continuation from the real handler. Before this change the method's entry was opaque with no law, so the
axiom said nothing usable about it. Now it says: with `Keys`, each returned key passed the member's check at the
caller's token, at an index `≥ n`, where `n` is the caller's lower bound on the member's published auth index.
**Claims more.**

**The Go** (`server/etcdserver/v3_server.go:699-757`, at the pin):

```go
if err := s.requireAuthInfo(ctx); err != nil { return nil, err }
if r.Keys { rev, err = s.checkLeaseTimeToLive(ctx, lease.LeaseID(r.ID)); if err != nil { return nil, err } }
resp, err := s.leaseTimeToLive(ctx, r)            // leader: own lessor; follower: leasehttp to the leader
if err != nil { return nil, err }
if r.Keys {
    if err := s.checkLeaseTimeToLiveKeys(ctx, resp.Keys); err != nil { return nil, err }
    if s.AuthStore().IsAuthEnabled() && rev != s.AuthStore().Revision() { return nil, auth.ErrAuthOldRevision }
}
return resp, nil
```

`checkLeaseTimeToLiveKeys` behaves as follows:
- auth disabled: `nil`, which is `leaseCheckV`'s `enabledVerdictFrom … n false` arm;
- otherwise it calls `AuthInfoFromCtx` again; a `nil` info gives `ErrUserEmpty`;
- an admin passes, which is the `adminVerdictFrom` arm;
- otherwise it checks `IsRangePermitted(info, key, []byte{})` for **every key it then returns**, which is the
  `[∗list] k ∈ r.keys, permVerdictFrom … k [] .read` arm.

The response checked is the one returned. `LeaseServer.LeaseTimeToLive` (`api/v3rpc/lease.go:62-76`) only fills the
header, or replaces an `ErrLeaseNotFound` by a fresh reply with `TTL -1` and no keys. The `[∗list]` over `[]` follows
from the first check's binding, which is what the proof does. The member-side states it reads all have index
`≥ n`, since `n` is a lower bound the caller already held on the member's published index, and that index only grows.

**The rest of the entry.**
- `r.id = req.1`: proved (`w.ID' = v.ID'`). The forward path rests on the existing axiom
  `EtcdServer.leaseTimeToLive.wp_proof`, unchanged here. Measured below on followers too.
- The first check (`leaseKeysVerdictFrom` at `m`): unchanged from the previous `MdW`.
- The `□ ∀ d, Ψe d` precondition: the member may fail with any error.

**Proof chain.** `Serve_dist`'s intended interpretation for each auth-on entry is the in-process handler spec. Here:
- `etcdLeaseTTLHandlerOkMd` proves the real handler meets `etcdLeaseTTLSpecMdW (srvTLSId s) (leaseTTLRow s γl) E γl`.
- `etcdLeaseTTLSpecVOn_M` turns a caller's entry into that `MdW` under `memberWV`, which `memberUpOnL` gives.
- It converts each `leaseCheckFrom` to `leaseCheckV` by `leaseCheckV_M`. That is the same conversion as
  `LeaseLeases`' entry, reviewed in AO2/AO3.
- What the axiom adds over the proofs is unchanged: the cross-machine transport.

So the new claim is the proved in-process one at the view's names.

**Condition C** (`ServeDist.lean`): a route that serves an auth-on `etcdSvc Γ mid` must tie `Γ.au mid`/`Γ.ls mid` to
the member. Nothing new here. The entry reads `Γ.au mid`/`Γ.ls mid` only inside `etcdSvcOn`, that is at
`Γ.auth = true`, as `LeaseLeases`' entry does. `grpc.Server.Serve` over this table would need a handler that proves
the `leaseCheckV` facts at `Γ.au mid`, and such facts are produced only from that auth store's ghost state.

**Reply size** (`grpcRepliesFit`, `ServeDistCanonical`'s C3): a `TimeToLive` reply with keys is at most the keys of
one lease, below the store's quota-bounded size. That is far below `grpcReplyMax`. Auth-on entries are served under
the premise `grpcRepliesFit`, so this is covered as C3 says.

## 2. `Lease_TimeToLiveOn_dist`: what the entry supports

The axiom's statement did not change; only its "why it is an axiom" sentence did. Its success post at
`leaseKeysFold gs false = b` holds these items. Each is matched against `ttlPostD Γ mid (principalOf cfg) n₀ m₀ (id, b) r`:

| axiom post | `ttlPostD` |
|---|---|
| `ID ↦□ id` | `r.id = req.1` (the heap cell is the client decode's, as for every entry) |
| `∃ n j, n₀ ≤ n ∧ m₀ ≤ j`, `authPubLbM n`, `lessorLb j` | the same, at `n = n₀`, `j = m₀` |
| `leaseCheckD … P n (if b then leaseKeysVerdictFrom … j id .read else ⌜P = some info.Username'⌝)` | the same. The `else` arm comes from `leaseCheckV … True` through `principal_of_bindV` (the token's binding fixes the principal) |
| `if b`: `Keys ↦□ ks`, `ks ↦*□ kbs`, `kb ↦*□ k` over `kss`, `leaseCheckD … P n ([∗list] k ∈ kss, permVerdictFrom …)` | `if req.2`: `leaseCheckD … P n ([∗list] k ∈ r.keys, …)`, from the entry's new conjunct by `leaseCheckD_of_V` |

So the entry gives every non-heap conjunct of the post, at `kss = r.keys`. The remaining steps are the client
library's, outside the entry:
- the decode, since `leaseTTLRespTree` carries the keys' contents since #81 (b);
- `req.2 = leaseKeysFold gs false`, from the options the client encodes.

The client library has to do these steps for any entry. The entry also claims nothing beyond the post. It drops the
TTL row (`R`), so nothing of `TTL` or `GrantedTTL` is promised. That matches the post's silence, which `f7-getOn-n1.md`
required: a `TTL = -1` claim would be false for an expired lease that is not yet revoked.

**Against a fake server.** In the model, the facts a client gets from the entry are the server's obligations. Only a
holder of `grpcAddrAt a (etcdSvc Γ mid)` answers calls at `a`: `Serve_dist`'s member, or a `grpc.Server.Serve` whose
handlers are proved to meet the entry. Every fact in the entry is either:
- pure: `r.id = req.1`, which a server proves of the reply it sends; or
- a persistent fact of the auth store's or the lessor's ghost state at `Γ.au mid`/`Γ.ls mid`.

A fake server therefore cannot make a client believe a false fact. If it is not the member, it holds none of the
member's ghost facts. It is refused by the `grpcAddrAt` exclusivity at a real member's address, or it serves its own
`Γ`, which Condition C covers. The error side gives the client nothing: `□ ∀ d, Ψe d` is the caller's own gift.

Out of the model, the same caveat applies as for every entry. A raw HTTP/2 peer writing bytes at the address is
excluded by `grpcCliPI`/`grpcSrvPI` staying opaque (C3; `f1-handlerdescs-ane.md` §1). Nothing in it is specific to
TTL.

## 3. Every other axiom that the names reach

**Rule** (as in F1's review). A mention in a precondition is a premise, and claims less. A precondition that holds a
triple, or an address fact that obliges serving, flips the polarity inside. The entry, `MdW`, `leaseTTLOut` and
`ttlAns` all became **stronger**: more facts are given to `Φ`. Each axiom below is placed in its column by where that
mention sits.

| axiom | where the changed name sits | polarity | effect |
|---|---|---|---|
| `etcd_dist.Serve_dist.wp_proof` (auth-on half) | pre `etcdAddrAtW`: `etcdSvcOn`'s TTL entry, served | positive | **claims more**: §1, true |
| `grpc.ClientConn.Invoke.wp_proof` | generic over the dialed address's table; with the entry defined, an `Invoke` of this method relays the entry's `Φ` | positive (relay) | **claims more**: true given that the server meets the entry (§1) |
| `etcd_dist.authd.New_user_dist.wp_proof` | post `isNewClient` (the attempt contract over `Invoke`); pre `membersAt` | post: positive; pre: negative | **claims more** through `Invoke`, as above, true |
| `grpc.Server.Serve.wp_proof` | generic over a table; nothing in it names etcd's | n/a | none: a program serving `etcdSvcOn` through it must prove its handlers meet the entry |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | pre `leaseUserAt` (`membersAt`/`etcdAddrAt`); post unchanged | negative | none. Its justification now goes through the defined entry (§2) |
| `etcd_dist.authd.{Auth_AuthEnable, Auth_RoleAdd, Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole, KV_DeleteOn, KV_GetOn, KV_PutOn, Lease_GrantOn, Lease_LeasesOn, Lease_RevokeOn, Txn_CommitOn, WatchOn}_dist.wp_proof`, `etcd_dist.{Watch_dist, RequestProgress_dist}.wp_proof` | pre only (`userClientAt`/`leaseUserAt`/`membersAt`/`watchClientAt`) | negative | none |
| `etcd_dist.Serve_dist.wp_proof` (auth-off half), `NewPeerHandler_dist.wp_proof` | `etcdSvc` at `Γ.auth = false` never reaches `etcdSvcOn` | n/a | none |
| `EtcdServer.leaseTimeToLive.wp_proof` | names none of the changed definitions; text unchanged | n/a | none |

The in-process names reach no axiom statement. `leaseTTLOut` appears only in `v3rpc.LeaseServer.LeaseTimeToLive.spec`,
which is proved. `ttlAns` appears only in proofs and `InvLeaseRead`. `etcdLeaseTTLSpecMdW`/`etcdLeaseTTLSpecMd` appear
in these places:
- `LeaseReadServed`, `etcdstart.etcdLeaseServedOn` and the `authlease` example's specs, all proved;
- `Lease_TimeToLiveOn_dist`'s docstring, not its statement.

`Serve_dist.specCanon` (`ServeDistCanonical.lean`) and `serve_dist`'s draft (`ServeK.lean`) are definitions that no
axiom asserts. When one of them is asserted, it claims what `Serve_dist` claims here.

## 4. `etcdSvcRest` gone: nothing rested on its lawlessness

Every remaining mention is history:
- `grep etcdSvcRest` finds only "until …"/"gone" sentences: `S2Interim.lean` (header, the comment at its former place,
  the `etcdSvcOn` and `etcdSvc` docstrings), `ServeDist.lean` (both copies, the auth-off no-refusal argument: "either
  way no proof calls it"), `WatchDist.lean`, the two `*Dist.lean` "why it is an axiom" sentences, `heapfree-roots.txt`;
- an old test comment in `p2-authn-a3-gotest/`.

Two docstrings did reason from the lawlessness:
- **`ServeDistCanonical`'s Condition L** used "`etcdSvcRest` has no law" as one of its legs: no axiom reads `Γ.ls` at
  auth off and lease mode `.none`. The leg is replaced, correctly. The table has no lawless entry, and the auth-on
  entries, `LeaseTimeToLive`'s included, read `Γ.ls mid`/`Γ.au mid` only under `Γ.auth = true`, where the tie is
  required. `etcdSvc` (`S2Interim.lean:448`) takes `etcdSvcOn` only on the `Γ.auth = true` branch, so the leg holds.
  The "re-review this gate" list drops "a law for `etcdSvcRest`", which can no longer happen.
- **C3** (`specCanon`'s guard comment) drops "`etcdSvcRest`'s methods have no law". The remaining argument is that
  auth-on entries are served where `grpcRepliesFit` is premised, and it covers the new entry (§1).

The auth-off argument in `Serve_dist`'s docstring, that no proof can call `AuthEnable` at an auth-off view, never
depended on `etcdSvcRest` since W (c): that view's Auth names map to `none`.

`etcdSvcOn` now has 15 rows (KV 4, Lease 4, Watch 1, Auth 6), so its docstrings' "fifteen entries" is now exact.

## Go check

`ttl-entry-gotest/ttl/ttl_test.go.txt`, run as `GOFLAGS=-mod=mod go test -count=1 -race -v ./ttl/` in a module made
from `go.mod.txt`/`go.sum`. The setup is a real 3-member embed cluster at the pin with simple tokens, auth enabled, and
`root` plus `alice`, who has read on `[a/, a0)` only.

- **`TestTTLStatic`**, on each member (one leader, which answers from its own lessor; two followers, which forward over
  leasehttp and re-check):
  - lease `{a/1, a/2}`, alice, `Keys`: OK, keys `[a/1 a/2]`;
  - without `Keys`: OK, no keys;
  - lease `{a/3, b/1}`, alice, `Keys`: `PermissionDenied`;
  - the same without `Keys`: OK, no keys;
  - an unknown lease with `Keys`: OK, `TTL -1`, no keys (`LeaseServer`'s own reply);
  - root: OK, `[a/3 b/1]` (admin arm);
  - no token: `InvalidArgument: user name is empty`, with or without `Keys`;
  - bad token: `Unauthenticated`.

  The reply ID is always the request's.
- **`TestTTLRace`**: root attaches `b/x` to alice's lease and detaches it, ~900 times in 8 s, while 4 goroutines per
  member ask for the keys as alice. Result: 15,156 OK replies, **0 with an unreadable key**, 0 wrong IDs, and 30,346
  `PermissionDenied`. Both arms ran on every member, followers included, so the keys that leasehttp brings back from
  the leader are re-checked.
- **`TestTTLRevoke`**: root grants and revokes alice's read on `b/` while alice re-authenticates and asks for a lease
  `{a/1, b/1}`. Every member gave successes (6, 19, 8), each with both keys, as well as `PermissionDenied` and
  `ErrAuthOldRevision`. This probes coverage: Go cannot observe which auth state a check read, and the index claim
  rests on the proof.

**Side observations** (neither is a bug in scope, and nothing is filed):
- `EtcdServer.Authenticate` retries while the auth revision moves (`v3_server.go:885-914`). A writer that changes
  permissions with no pause starves every `Authenticate`: the first run of `TestTTLRevoke` got none through in 8 s.
  The test therefore pauses 25 ms between steps. This is liveness, and no spec claims it.
- A few `DeadlineExceeded` results with the test's context not yet marked done come from grpc's own deadline check
  racing the context's timer. They are errors, and no claim is affected.
