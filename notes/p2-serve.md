# #84 part 2: `Serve_dist` at `Γ.auth = false` as a theorem — survey (2026-12-04, read-only)

## Prerequisites (trusted, before the proof)
- **T1, the auth-off arm fully defined.** `grpcServes Svc` ranges over every `Svc name = some e`, and the arm
  ends in `<|> etcdSvcRest Γ mid name`, which is opaque and can't be served.
  - With auth off, only `Watch_dist`/`RequestProgress_dist` use `etcdSvcRest`.
  - So the arm becomes KV `<|>` Lease `<|>` the Watch entry `<|> none`, after W (c)'s entry.
- **T2, L's mode-`none` `LeaseLeases` entry becomes `etcdLeaseLeasesSpecAnyW`** (Nodup only). In process,
  mode `none` serves `Leases` at `etcdLeaseLeasesSpecAny` (`etcd_leaseReadMethodsOk`).
  `Client_LeaseLeases_dist` uses the entry with no grants, so it still proves. It also avoids a conflict
  with etcd-one-spec's Condition L (§4).
- **T3, `leasePeersOk` is not among `Serve_dist`'s premises,** but the in-process lease run contracts need it
  (`raftLeaseRead_server`, `kv_lease_served_core`'s `hP`). Either add it to the auth-off statement
  (`EtcdEnv` carries it; `PremiseWitness` shows it holds), or find a lease route without it.
- **T4, split the statement:** `Serve_dist.specOff` becomes a theorem. `specOn` stays an axiom, with its
  docstring and Condition C.

## 1. The route
- **`Serve.specAt`** (untrusted) is `etcdstart.Serve.wp_proof`'s body with these changes:
  - `net.Listen.specProto` on `etcdAddrAt`'s `addrProto`, instead of `netAddrFree`;
  - the ghost step produces `grpcServeTokAt gs lis a (etcdSvc Γ mid)`.
- **The token's parts:**
  - `grpcSrvNew`/`netListenerOpen` and Nodup, from `grpcUpM`;
  - `grpcRepliesFit`, a premise;
  - `grpcAddrAt`, from `etcdAddrAt`;
  - `grpcServes` per entry (§2).
- **Where the run contracts come from in `memberUpL`:**
  - `isServerReq`/`Read` and the stocks (`kvServeStocks_pools`);
  - `srvLeaseRd s E Γ.kv.lm`;
  - `srvWatchBuilt` (`etcd_watch_served_chain`, also `srvWOk W`, whose source is still to check);
  - `mvccLeases E.γ = Γ.ls mid`.
- **Unlike in process:** there, `grpcServes` is proved only for `grpcStartSvc`. Here, per-entry run contracts
  are needed at the view specs.

## 2. Entries (`grpcServesEnt`)
| Entry | Discharge | Missing |
|---|---|---|
| KV ×5, `nr = true` | `etcd_kvRunOksV` (`grpcRunOkMd` at `etcd*SpecV Γ.kv`; `kvCongr` ⇒ `kvSame`) | **`grpcRunNRMd` proved nowhere.** `etcd_noRefusal` is an address-level axiom. There's no voter fact in the model (`IsLearner.spec`, `ccLogOk`), and error descriptions aren't tracked against `refusalDescs` |
| LeaseGrant mono/revocable | `etcd_leaseGrant{,Live}MethodsOk` + `etcdLeaseGrantSpec{,Live}V_M` | — |
| LeaseLeases mono/revocable | identity / `etcdLeaseLeasesSpecLiveV_M` | — |
| LeaseLeases none | `etcd_leaseReadMethodsOk` at `SpecAny` | T2 |
| LeaseTimeToLive none/mono | `etcdLeaseTTLSpecW` is L's `etcdLeaseTTLSpecV` | — (**L's "Serve_dist obligations" were wrong**: they read the address registrations, not the run contracts) |
| LeaseTimeToLive revocable | `etcdLeaseTTLSpecV_M` | — |
| Watch, per (c) | `etcd_watch_served_chain` (`watchUp R`, `watchSpec R W`) | `spec₀`/`dn₀` with `□ spec₀ md γ (dn₀ md γ)`: the one-way form `Dn ⊢ ∃ R W, facts ∗ watchDn`, with per-stream agreement via `streamAuxIs γs` |
| all else | `none` | — |

## 3. Ties and bounds
- **`mid = id` (F5) disappears with auth off:** KV names no `mid`; the lease entries read `Γ.ls mid`, which
  `mvccLeases E.γ = γl` ties.
- **Bounds:** `grpcRepliesFit`, `ThreadBoundLe 2^28` and `ReceiptBoundLe 2^48` cover what the run contracts
  need.

## 4. Overlaps
- **etcd-one-spec §3** restates `Serve_dist` with a `γl` binder, tied only when `Γ.auth ∨ lm ≠ .none`. T2
  makes L's `.none` entry servable there. The theorem should target that form.
- **plan84 (94365971):** `memberUpL` is `NewServer_dist`'s output. Keep its shape stable. The Serve proof
  doesn't use `srvPeerCtl γn`.

## 5. Estimate
- T1–T4 and review: 0.5.
- `Serve.specAt`: 0.5.
- The `grpcServes` step: 2.
- Gates: 0.5–1.
- **No-refusal (riskiest):**
  - full: a voter fact in the server invariants plus error descriptions through the chain, 3–5, uncertain;
  - interim: a narrow axiom `etcd_kvRunNR` (KV `grpcRunOkMd` ⇒ `grpcRunNRMd`, auth off, voter), 0.5.
- **Total:** about 4–5 session-days with the interim axiom, 7–10 without.

## 6. Step C (2026-12-05): the split and the unlinked theorem

What is in (branch `p2-serve/2026-12-04`):
- **The split** (`Spec/.../etcd/dist/ServeDist.lean`):
  - `Serve_dist.specOff` is the statement at `Γ.auth = false`, plus `leasePeersOk`.
  - `Serve_dist.specOn` is the statement at `Γ.auth = true`.
  - `Serve_dist.spec_of_split` (`ServeDistSplit.lean`): `leasePeersOk → specOn → specOff → Serve_dist.spec`.
  - `Serve_dist.spec`, its axiom and etcd-grove-03's `Serve_dist.specCanon` (`ServeDistCanonical.lean`) are unchanged.
- **`etcdstart.Serve.specAt`** (`Spec/.../etcdstart/ServeAt.lean`, untrusted, proved as `Serve.wp_proofAt`): `Serve.spec`
  with `net.Listen.specProto` at a set address (`addrProto addr P P'`). The ghost step takes `grpcUpMAt`, which is
  `grpcUpM` with `netListenerOpen` in place of `netListenerAt ∗ netAddrLeft`.
- **`grpcAddrAt_proto`** (`InvGrpcWire.lean`): a new law of the sealed `grpcAddrAt`,
  `grpcAddrAt a Svc ⊢ ∃ P P', addrProto a P P'`. It is existential, so grpc's opaque protocols stay unnamed.
- **`Serve_dist.wp_proofOff`** (`ServeDistOff.lean`, unlinked): proves `specOff` from `Serve.specAt` and two named
  laws (`ServeOffLaws.lean`). It does these steps:
  - unpacks `memberUpL`;
  - applies `serveViews_off`;
  - gets the address's protocols;
  - calls `Serve.specAt`;
  - at its ghost step, builds `grpcServeTokAt`: the config and the open listener, Nodup, `grpcRepliesFit` and the
    address fact.
- **The two laws:**
  - `Serve_dist.kvNR.law` is the KV entries' `grpcRunNRMd` interface for part (ii)
    (`notes/p2-serve-nr-interface.md`).
  - `Serve_dist.servesOff.law` (premise `kvNR.law`) is the rest of the `grpcServes` step, this lane's next item:
    - the KV entries through the registry, `grpc_regs_unique` and the `kvServerIs`→`kvServerAt` bridge, plus `idCred`;
    - the Lease entries;
    - the Watch entry, from `etcd_watch_served_chain` with `srvKVFacts` and `srvWOk`'s persistence law (since
      933117b195, `watchSrvAtV` asks for it).

The trusted text is unchanged by step C: no axiom, statement or `sorry` is added or removed. The swap (axiom → `specOn`,
`Serve_dist.spec` from `spec_of_split`) waits until both laws are proved.
