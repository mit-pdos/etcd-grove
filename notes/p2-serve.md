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
  - `Serve_dist.servesOff.law` (premise `kvNR.law`) is the rest of the `grpcServes` step (proved since, §7):
    - the KV entries through the registry, `grpc_regs_unique` and the `kvServerIs`→`kvServerAt` bridge, plus `idCred`;
    - the Lease entries;
    - the Watch entry, from `etcd_watch_served_chain` with `srvKVFacts` and `srvWOk`'s persistence law (since
      933117b195, `watchSrvAtV` asks for it).

The trusted text is unchanged by step C: no axiom, statement or `sorry` is added or removed. The swap (axiom → `specOn`,
`Serve_dist.spec` from `spec_of_split`) waits until both laws are proved.

## 7. `servesOff.law` proved (2026-12-05)

`Serve_dist.servesOff_law_holds` (`ServeOffLinked.lean`, a linking module) proves `Serve_dist.servesOff.law`. What is
left for `specOff`: `kvNR.law` (part (ii)) and the link (`Serve.wp_proofAt`, `wp_proofOff`, `spec_of_split`).
- **Statement changes** (`Proof/` defs, not `Spec/`):
  - (approved by the #84 part 2 worker, 2026-12-05) the law takes `v3rpc.ServerMethodSets` (the `Watch` stream's method set) and `etcdstart.srvPeerCtl γn s mid`, which
    `wp_proofOff` now passes (until then it dropped it). `srvProcOk`'s `srvMemberIDAddr s ↦□ mid` agrees with
    `grpcCfgOk`'s `↦□ C.mid`, and that makes `R.mid = mid` (with dbc8f49a8e's `R.mid = C.mid`);
  - (this worker's, a strengthening that only `ServeAt.lean` produces) `etcdstart.grpcUpMAt`'s pure part gains `R.mid = C.mid`, the names' `Nodup` past it (from `Server.spec`'s post).
- **Watch** (`watchEnt_served`): `etcd_watch_served_chain`, with `ServeOffWatch.lean`'s `watchSrvAtV_of_member`
  and `watchDn_off`. The handler's token is `auth.mdTokenOf md` (`watchMethod`'s `dn`). No WatchResponse size
  bound is needed: `grpcRepliesFit` is a premise of `wp_proofOff`.
- **KV** (`kvEnts_served`): the five `grpcRunNRMd` of `kvNR.law`'s conclusion, at the registrations `kvRegs q`
  (`unaryNREnt_served`). `pbXRequestT` is `{ pbXRequest with }`, equal to `pbXRequest` only by structure eta, so
  each case is applied in term mode (`refine .trans ?_ …`, default transparency) and not with `iapply`.
- **Lease** (`leaseEnts_served`): the member's lease run contracts in its mode (`kv_lease_served_core`'s prefix:
  `client.etcd_lease{Read,Grant,GrantLive}MethodsOk`, `client.srvRunOks_of_slot`, from `grpcUpMAt`'s
  `grpcLeaseUp`). Then each view entry is reached by `grpcRunOkMd_mono_with` and the `etcdLease*V_M` bridges, with
  the lessor's lower bound `0` (`leaseEnts_none`/`_mono`/`_rev`). Mode `none` has no `LeaseGrant` entry.

## 8. `specOff` linked over `kvNR.law`; the swap recipe (2026-12-05)

`Serve_dist.specOff_of_kvNR : Serve_dist.kvNR.law → Serve_dist.specOff` (`ServeDistOffLinked.lean`, linking) is
`wp_proofOff` with its callees linked:
- `etcdstart.Serve.wp_proofAt`, at the callees `etcdstart/Link.lean` passes `Serve.wp_proof` (`grpc.wp_KeepaliveEnforcementPolicy`,
  `v3rpc.wp_Server`, `grpc.Server.wp_Serve`, `client.grpcCfgOk_of_startedM_law_holds`,
  `client.raftKV_serverM_law_holds`). `net.Listen.specProto` comes from `net.Listen.wp_proofProto` over Net's
  `Listen.wp_proof`, as `server/AdequacyMember.lean` passes it;
- `Serve_dist.servesOff_law_holds` (§7).

**`unaryNR.law` and the TLS fact (#84 part 2, B, 2026-12-05; ledger, coordinator-E #84 7442947622, the (ii) lead's
7442943734).** `kvNR.law`'s premise gained `srvCfgFieldAddr s "ClientCertAuthEnabled" ↦□ false ∗ srvInterceptorNR iu
(levelTok 0) v3rpc.learnerReqOk`. `memberUpL`/`memberUpLK` (and `memberBuiltL`/`memberBuiltLK`) hold the TLS fact, each
builder discharging it from its `NewServer*_dist` post and its program's configuration (`false`). The interceptor's fact
is the named law `Serve_dist.unaryNR.law` (`ServeOffLaws.lean`: an auth-off member's `isServerReq`/`isServerRead` and
`v3rpc.isUnaryIc iu s` give `srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk`), a hypothesis of `servesOff.law`,
`wp_proofOff` and `specOff_of_kvNR`: **discharged by `newUnaryInterceptor.spec`'s post once the (ii) lead's S9 lands
(#84 7442943734)**, as `unaryNR_law_holds` in a linking module, passed with `kvNR_law_holds` in step 2 below.
`srvInterceptorNR` itself is a temporary copy of #84 7442885421 (`SrvInterceptorNRTmp.lean`), replaced by
`InvGrpcBase`'s when (ii) lands (delete the module, drop its import from `ServeOffLaws.lean`).

It is in no `Link.lean` or top-level result yet. **The swap, once (ii) proves `kvNR.law`** (say `Serve_dist.kvNR_law_holds`,
in a linking module):
1. **The axiom.** In `ServeDist.lean`, replace `axiom Serve_dist.wp_proof : Serve_dist.spec` by
   `axiom Serve_dist.wp_proofOn : Serve_dist.specOn` (the auth-on half, `Γ.auth = true`, `etcdSvcRest`). Keep its
   docstring's "why true / still true of Go" and narrow them to the auth-on table.
2. **The theorem.** In a linking module (`ServeDistOffLinked.lean`, or a `ServeDistLinked.lean` beside it),
   `theorem Serve_dist.wp_proof (hlp : leasePeersOk) : Serve_dist.spec :=
   Serve_dist.spec_of_split hlp Serve_dist.wp_proofOn (Serve_dist.specOff_of_kvNR Serve_dist.kvNR_law_holds
   Serve_dist.unaryNR_law_holds)`.
   This keeps the name the three callers use. `ServeDist.lean` is a defs module, so the theorem cannot live there
   (import tiers); the callers already import linking modules.
3. **`leasePeersOk` at each caller** (`spec_of_split` takes it; the axiom did not):
   - `server/AdequacyMember.lean:147` (`member_boot_dist`, with `Henv : EtcdEnv d`): `Serve_dist.wp_proof Henv.leasePeers`.
     This reaches etcd-dist's, k8s-dist's and kvremote's results; their statements already take `EtcdEnv`.
   - `putget/AdequacyMember.lean:160` (`member_boot`) and `putgetk/AdequacyMember.lean:213` (`member_bootK`): neither
     takes `EtcdEnv` or `leasePeersOk`, nor do their callers.
     - **Decided** (coordinator-E, #84 7439166494, option 1): each gets an interim named axiom, in its own example's
       trust base only, passed as `hlp`: `Serve_dist.wp_proof putget.leasePeersOk_holds` in `member_boot`, and
       `Serve_dist.wp_proof putgetk.leasePeersOk_holds` in `member_bootK`.
     - `leasePeersOk` is opaque with no laws, so it cannot be proved for them today (§8's earlier stop). The axioms
       enter Lean **in the swap commit**, not before, so the trust base never carries an unused axiom.
     - Their text (drafts below; each in a defs module of its example, e.g. `putget/LeasePeers.lean` and
       `putgetk/LeasePeers.lean`, namespaces `etcd_putget_dist`/`etcd_putgetk_dist`).
   - **Draft, putget:**
     ```lean
     /-- **putget's deployment meets `leasePeersOk`** (interim, a named assumption about the deployment; coordinator-E,
     #84 7439166494, option 1). `leasePeersOk` (`etcdserver/LeaseRead.lean`) asks that every address a member uses as a
     peer URL answer a `POST` to `/leases/internal` with `200` only with a `LeaseInternalResponse` whose
     `LeaseTimeToLiveResponse` and its header are set, or not with `200`. putget's one member serves nothing at its
     peer address (`putget.Member` → `etcdstart.StartServer`: the peer URL is not served, and with one member no one
     dials it), so such a request gets no answer at all.
     Evidence: `examples/etcd/dist/putget/leasepeers_test.go` (`TestLeasePeers`) runs the real deployment (the member
     machine in a network namespace, `Member` at the deployment's addresses) and `POST`s a malformed body to
     `http://PEER/leases/internal` from the member's machine. The connection is refused (`ECONNREFUSED`), while the
     client address on the same IP accepts.
     Retired with `leasePeersOk` itself by #89 step 2 (`TimeToLiveHTTP` and the peer-protocol cluster law), which
     replaces the opaque premise. -/
     axiom leasePeersOk_holds : leasePeersOk
     ```
   - **Draft, putgetk:**
     ```lean
     /-- **putgetk's deployment meets `leasePeersOk`** (interim, a named assumption about the deployment; coordinator-E,
     #84 7439166494, option 1). `leasePeersOk` (`etcdserver/LeaseRead.lean`) asks that every address a member uses as a
     peer URL answer a `POST` to `/leases/internal` with `200` only with a `LeaseInternalResponse` whose
     `LeaseTimeToLiveResponse` and its header are set, or not with `200`. Every putgetk member serves only the raft
     handler at its peer address (`putgetk.Member` → `etcdstart.StartMember`: `http.Serve(l, s.RaftHandler())`), whose
     mux has no `/leases/internal` route, so such a request is answered `404`, never `200`.
     Evidence: `examples/etcd/dist/putgetk/leasepeers_test.go` (`TestLeasePeers`) runs the real deployment (three
     member machines in network namespaces, `Member` at the deployment's lists). From each member's machine it `POST`s a
     malformed body to every member's `http://PEER/leases/internal`, and gets `404 page not found` each time. In the
     same run `GET /raft/probing` at the same address gets the raft handler's `200`, so the request reached the peer
     listener.
     Retired with `leasePeersOk` itself by #89 step 2 (`TimeToLiveHTTP` and the peer-protocol cluster law), which
     replaces the opaque premise. -/
     axiom leasePeersOk_holds : leasePeersOk
     ```
   - **With the swap commit:**
     - a short `axiom` review of both (the `axiom` skill: a program in which the deployment answers `200` with a
       malformed body would refute them; the tests show the deployments do not);
     - `axiom etcd_putget_dist.leasePeersOk_holds` added to `etc/tcb-baseline.txt` and `etc/tcb-collections/putget-dist.txt`;
     - `axiom etcd_putgetk_dist.leasePeersOk_holds` added to `etc/tcb-baseline.txt` and to a putgetk collection.
       putgetk has none today: add `etc/tcb-collections/putgetk-dist.txt` (roots: its `TopLevelRobustness`), or
       record it in the baseline only.
   - **#89 cross-reference.** #89's plan file is not on `origin/lean` (2026-12-05: no file there names #89's step 2
     or the `TimeToLiveHTTP` cluster law), so it is not edited here. Whoever writes #89 step 2 retires these two axioms
     together with `leasePeersOk`, and also `EtcdEnv.leasePeers` (`server/TopLevelDefs.lean:288`), the premise
     etcd-dist and k8s-dist pass.
4. **Collections and baselines** (`etc/tcb-report.py --check --update`, after a full build; review each diff):
   - `etc/tcb-baseline.txt:102`, `etc/tcb-collections/etcd-dist.txt:45`, `k8s-dist.txt:46`, `putget-dist.txt:35`
     (if putget is swapped): `axiom etcd_dist.Serve_dist.wp_proof` becomes `axiom etcd_dist.Serve_dist.wp_proofOn`.
     Expect the proved half's closure to add the in-process axioms it rests on (`kvNR`'s and the lease/watch
     servers': review the new `axiom` lines, nothing new should be dist-specific), and `opaque leasePeersOk` in
     putget-dist if putget takes it.
   - `etc/tcb-collections/etcd-safe-criterion.txt`: `missing EtcdServer.Put.wp_proof` and `missing
     EtcdServer.Range.wp_proof` (lines 82-83) should go: `kvNR.law`'s proof reaches the server's `Put`/`Range`. The
     `mention etcd_dist.Serve_dist.wp_proof …` lines (45-49: `etcdSvc`, `raftPropose`, `raftState`,
     `srvRaftLogInv`, `srvRaftNode`) become `mention etcd_dist.Serve_dist.wp_proofOn …` for whatever `specOn` still
     mentions (it keeps `memberUpL`'s server handles, so expect all five; `--check --update` only shrinks).
   - `etc/dist-axiom-diff-allow.txt:20`: `nosource Serve_dist.wp_proof` becomes `nosource Serve_dist.wp_proofOn`.
   - `etc/axiom-tok-allow.txt:211,328,476`: the `entry`/`trunc` lines of `Perennial.EtcdGrove.etcd_dist.Serve_dist.wp_proof`
     move to `…Serve_dist.wp_proofOn`. Rerun its check: `specOn`'s statement is `spec`'s at `Γ.auth = true`, so the keys
     should be a subset.
   - Also check `etc/mode-allow.txt` and `etc/bounds-allow.txt`. They name `Serve_dist` only in comments today.
5. **Docs.** Update the axiom's mentions in the `AdequacyMember` headers (server, putget, putgetk), `PeerServeDist.lean`'s
   comment and `notes/STATUS.md`. Then do a full build and gates-p2.
