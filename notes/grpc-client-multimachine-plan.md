# #84 part 2: the gRPC client side across machines (plan and estimate, 2026-12-04)

Owner: upamanyus worker (handoff pickup). Read on `lean` `dd8c928a3f`. Nothing is built or edited yet.
The goal: `Serve_dist` and the 23 client `_dist` axioms become theorems, so `etcd_safe_nocrash`'s closure
reaches etcd's own server handlers (`EtcdServer.Put`/`Range` through v3rpc). The only remaining trust on
this path is then grpc's own, generic in the service table. Paths: `P/` = `Proof/.../examples/etcd/dist/`,
`S/` = `Spec/.../examples/etcd/dist/`.

## 1. What is already cross-machine (unlike HTTP in part 1)

- **grpc's registry is global already.** `grpcAddrAt a Svc` (`InvGrpcWire.lean:512`) is
  `addrProto a (grpcCliPI Svc) (grpcSrvPI Svc) ∗ depSlotsCtx`, over `[Gg : GooseGlobalGS]`. The start sets
  it from `addrUnset` through the proved `addr_set_proto` (`grpc_addr_set`). There is no grpc analogue of
  `httpProtoFree`, and no distributed start axiom is involved.
- **grpc's boundary axioms are stated over it, generic in `Svc`.** `grpc.ClientConn.Invoke`,
  `ClientConn.NewStream` and `Server.Serve` are axioms about grpc-go's code (the model) at any table. The
  registry-form client facts come from an address by theorems: `isGrpcRpcMd_of_addr` (`InvGrpc.lean:46`),
  `isGrpcStreamMd_of_addr` (`InvGrpcStream.lean:1481`), `grpcSvcAt_of_addr`, `grpcStreamSvcAt_of_addr`.
- **etcd's table is global.** `etcdSvc Γ mid` and `etcdAddrAt` (`P/S2Interim.lean:115,170`) are declared
  over `Gg` only, so they are the same on every machine, by construction. That is S0's question for
  `raftProto`, and it needs no `rfl` check here.
- **The in-process clients already take the registry form.** `lessor.{Grant,Leases,TimeToLive,Revoke}.spec`
  and `authClient.*.spec` take `isGrpcRpcsMd`. `kv.*` take `isKv` (stage A), and the watcher takes stream
  facts. Stage B′ (`notes/etcdsvc-b.md`) already did the whole route for auth-off KV: −5 axioms, through
  `isKv_of_kvClientAt`.

**So `grpcCliPI`/`grpcSrvPI` (#81's W5) are not on this path.** They are grpc's trust, generic in the
table, and they mention no raft or etcd state. W5 replaces them with the defined `grpcCliP`/`grpcSrvP`.
That is sound only once `Invoke`, `NewStream` and `Serve` are all theorems, per `InvGrpcWire.lean`'s
docstring: over defined protocols, a raw program could write grpc's frames at a grpc address. So W5 is
#81's last step, landing in the same change as the last of those three proofs (§6).

## 2. What is not: `etcdSvcRest`

The gap is etcd's table. Every entry except auth-off KV comes from the axiom `etcdSvcRest Γ mid : GrpcSvc GF`,
which has no law. So no proof can call those methods through `Invoke`, and the 23 client axioms are those
methods' contracts. `Serve_dist` is the only server of those entries.

**The 23 client axioms, grouped by the entries they need:**

| Group | Axioms | Entries to define | In-process proof reused |
|---|---|---|---|
| L, lease, view (auth off) | `view.Lease_Grant_dist`, `Lease_GrantLive_dist`, `Lease_LeasesGranted_dist`, `Lease_LeasesLive_dist`, `Client_LeaseLeases_dist`, `Client_LeaseTimeToLive_dist` (6) | `Lease/LeaseGrant`, `LeaseLeases`, `LeaseTimeToLive` at `Γ.ls mid`, per lease mode `Γ.kv.lm` | `lessor.Grant/Leases/TimeToLive.spec` |
| W, watch (auth off) | `Watch_dist`, `RequestProgress_dist` (2) | the `Watch/Watch` stream entry | `watcher.Watch/RequestProgress.spec` |
| A, auth admin | `Auth_{AuthEnable,RoleAdd,RoleGrantPermission,UserAdd,UserGrantRole}_dist`, `New_user_dist` (6) | `Auth/*` at `Γ.au mid`, `Auth/Authenticate` | `authClient.*.spec`, `clientv3.New.spec` |
| O, auth-on KV, lease and watch | `KV_PutOn`, `KV_DeleteOn`, `KV_GetOn`, `Txn_CommitOn`, `Lease_GrantOn`, `Lease_LeasesOn`, `Lease_RevokeOn`, `Lease_TimeToLiveOn`, `WatchOn` (9) | auth-on KV, lease and watch entries | `client_put_on`, … (`ResultsOn.lean`) |

Each client axiom becomes a theorem the way stage B′'s did: `xClientAt … ⊢` the in-process client's
registration premise, from each endpoint's `etcdAddrAt` (`isGrpcRpcMd_of_addr` at the defined entry), and
then the in-process spec. The dist statements stay unchanged where possible. Where a statement is weaker
than the in-process one (see the F7 notes), the theorem weakens the in-process post.

## 3. `Serve_dist` as a theorem (what brings `EtcdServer.Put`/`Range` into the closure)

`Serve_dist` is the producer: the member's handlers meet `etcdSvc Γ mid`'s entries. Its proof reuses the
proved `etcdstart.Serve.wp_proof`, with two differences:
1. **An address the start has already set.** In process, `Serve.spec` takes `netAddrFree addr`, and the
   caller's ghost step picks the table (`grpcUpM … ={⊤}=∗ ∃ Svc, grpcServeTok …`). Across machines, the
   start has set `a` to `etcdSvc Γ mid`. `grpc_listen_au` already covers listening at a set address. So:
   a `Serve.specAt` whose address premise is `netAddrFree addr ∨ grpcAddrAt addr Svc`, with the step
   producing `grpcServes`, not the address fact. Untrusted, and a spec-shape change only.
2. **`grpcServes (etcdSvc Γ mid)` from the member's handler contracts.** For auth-off KV this is
   `etcd_noRefusal`'s argument plus `etcdPutSpecV_M` and the other view-to-member conversions (stage B′
   wrote down the claim). For every other entry, it is that entry's in-process handler spec converted to
   the view entry. Entries a deployment never calls (Maintenance, Cluster, …) become `none`, so the table
   asks nothing of them. That is how `etcdSvcRest` goes (−1 axiom).

**Coordination:**
- etcd-grove-03's "one spec per function" (`notes/etcd-one-spec-plan.md`) folds `Serve`/`Serve_dist`/
  `Serve_distR`. Step 1 should be their canonical `Serve` spec, if it lands first.
- 94365971's `NewServer_dist` theorem supplies `memberUpL`/`memberUpOnL` from the proved `NewServer`.
  `Serve_dist`'s premises are already `memberUp*`'s, so the two meet at that interface, unchanged.

**Split for early criterion progress.** `Serve_dist` for **auth-off** views needs only groups L and W
defined (KV is done). Prove it first as `Serve_dist` restricted to `Γ.auth = false`, and keep the auth-on
half as an axiom until group O. The auth-off deployments (`etcdBootNCOff_holds`) then reach
`EtcdServer.Put`/`Range` through a theorem.

## 4. The riskiest point (spike first)

**Group O, the auth-on view entries.**
- Today's auth-on dist statements are not the in-process ones with the registration swapped. They replace
  the token's binding with the principal of the client's configuration (`principalOf`, `userOk`), drop the
  member's floor, and make the update persistent (`writeAuD`: the write is resent after a token refresh).
- So the auth-on view entries (the `etcd*SpecOn` handlers at `T := False`, as `S/ServeDist.lean` reads
  `etcdSvcRest`) need view-level specs. Those must be met by the member's in-process `etcdPutSpecOn`, and
  must give the dist clients' posts. The `Γ.auth = false` guard in `etcdSvc` is tied to `nomode` N4
  (single KV view specs), so I'll check where nomode stands.
- **Spike:** write the auth-on `Put` view entry and check, in Lean on the VM, both directions:
  `etcdPutSpecOn` at member names `⊢` the entry (server side), and the entry plus `client_put_on`'s proof
  give `KV_PutOn_dist`'s post (client side). If either fails, group O needs a statement change for
  Upamanyu, and I'll post it.
- **Second, smaller check:** `Serve.specAt` at a set address (§3, item 1), through `etcdstart.Serve`'s
  `net.Listen` step.

### Revision and spike results (2026-12-04, after 7396681353)

- **Order approved** (coordinator-E, 7396681353): L, W, then `Serve_dist` split by `Γ.auth` (auth-off half a
  theorem early; record the split in the ledger), then A and O. **O is nomode's N4** (`notes/nomode-n3.md`,
  milestone 7), so it is sequenced with nomode (7396673340), and the spike moved to the auth-off path.
- **L, checked in Lean** (`notes/p2-spike/SpikeL.lean`, VM, on `lean` `dd8c928a3f`). The member's
  `etcdLeaseGrantSpecW γl` names its `EtcdModel` only through `etcdReached m.hdr.revision`. The view entry
  `etcdLeaseGrantSpecV γl` is the same text without that conjunct.
  - `etcdLeaseGrantSpecV_M`: a caller of the view spec meets the member's, at any `EM`.
  - `etcdLeaseGrantSpecV_post`: the view spec gives `view.Lease_Grant_dist`'s success post.
  - Both by a few lines, as for KV's `etcdPutSpecV_M`.
- **Serving at a set address:** `net.Listen.specProto` (`Spec/net/ListenProto.lean`) already gives
  `netListenerOpen l addr` from `addrProto addr P Q`, which is the listener `grpcServeTokAt` needs. So
  `Serve.specAt` uses `wp_ListenProto` in place of `wp_Listen`, and takes the address fact as a premise
  instead of from the caller's step. No new trust.
- **`none` entries (coordinator-E's condition 2):** `Server.Serve.spec`'s text concludes nothing about
  names with no entry. Both protocols are opaque, and `grpcServes` quantifies only over `Svc`'s entries.
  Under the intended reading, a conforming dialer writes only heads that name an entry (the `Serve`
  axiom's docstring), so the server never dispatches a `none` name. To be stated explicitly in the
  `axiom` review, with the group that first removes an `etcdSvcRest` entry.

## 5. Trust delta and estimate

- **−25 axioms:** the 23 client axioms, `Serve_dist`, and `etcdSvcRest`.
- **None new:** every entry is a definition. `Serve_dist`'s retirement proves what it claimed.
- **Changes in meaning:** none until a group's entries are defined. Then the client axioms of that group
  are deleted. Each group's defined entries go to Upamanyu as one item before landing, with the
  before/after of `etcdSvc`. Entries are trusted text, because `Serve_dist` claims them until it is a
  theorem.
- **Estimate** (session-days):
  - spike: 0.5;
  - L: 1.5–2;
  - W: 1.5–2;
  - `Serve_dist` auth off: 2–3;
  - A: 1.5–2;
  - O: 3–5, depending on the spike and nomode;
  - auth-on `Serve_dist` and removing `etcdSvcRest`: 1.
  - **Total about 11–15 session-days.** After L, W and auth-off `Serve_dist` (about 6 session-days), the
    auth-off deployments meet criterion 1's handler half.

## 6. W5 and dial-F1 (#81's lead, 7396550592)

- I keep ownership of `InvGrpcWire.lean`'s address layer, as offered, but part 2 does not need to edit it.
- **The law dial-F1 wants**, `grpcAddrAt a Svc ⊢ addrProto a (grpcCliP Svc) (grpcSrvP Svc)`, is exactly
  W5. It is sound only once `Invoke`, `NewStream` and `Serve` are all theorems, so it lands with the last
  of those proofs.
- **Until then:** state `getTransportConn` (and the other transport proofs) parametric, taking
  `addrProto a Pc Ps` with `Pc = grpcCliP Svc`, `Ps = grpcSrvP Svc` as a premise, as
  `InvGrpcSrvConn.lean` already does. W5 then discharges the premise in one step.
- **On "whether the existential's net instances are the program's":** `isGrpcRpcMd` hides `π`/`σ`. W5
  should fix them to the program's instances, which every start allocates once. I'll propose the exact
  form with W5.
