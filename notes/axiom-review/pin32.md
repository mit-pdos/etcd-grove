# #94 pin32: the last fixable `dyn` rows (2026-12-17, zeldovich-proving-2)

Branch `p2-pin32/2026-12-17` off lean `baea219d4d0` (32 `dyn`/`dyn-cb` rows). Design #94 7793726801, approved by
coordinator-E 7793765791. Ledger: `notes/specs-only/ledger.md`, 2026-12-17 "#94 pin32". Out of scope (E): the 7 rows of
`etcd_noRefusal` and the 3 of `leasehttp.RenewHTTP` (retired by proofs, #90/#89). Two bootstrap rows (`.?`, `.Error`)
have a second cause in bbolt's logger (`bbolt.boltLogger`, `logArgOk > fmtErrorOk`), restated on branch `p2-logarg`.

## The `cs` class, widened (G3; coordinator-E 7793765791)

`Perennial.callerSupplied P` marks **a value or fact the caller supplies, including one an axiom's own hypothesis gives
and the axiom passes through or uses** (widened to "or uses" for the `clientGetQ` error, coordinator-E 7795475032). A claim under it is not the axiom's own: falsifying it falsifies the
hypothesis it came from, which is reviewed (and, here, witnessed) as its own axiom. Perennial's `callerSupplied` is
unchanged; the reading is recorded here and in `etc/pin-check.py`'s description of G-8.

First use: the `Prt` slot of `bootstrap.spec{One,Restart,Unserved,Dist}Q`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrap*.lean`), now `fun rt => callerSupplied (transport.peerRtOkP Q rt)`.
`transport.peerRtOkP Q` of the bootstrapped round tripper is the hypothesis `bootstrap.rtQ Q`'s fact
(`transport.NewTimeoutTransport.implOk`'s statement at `Q`, witnessed in `Proof/net/http/WitTransport.lean`) about the
transport `rafthttp.NewRoundTripper` returns (etcd `319645612` `bootstrap.go:71-72`), stored unchanged in
`bootstrappedServer.prt`. Its error claims (`errStrOk`: `Error`, `Is`, `Unwrap` through `errTreeOk`) were rows
`dyn bootstrap.* .Error/.Is/.Unwrap`; they are now `cs ... via bootstrap.specXQ`. The `Lit` theorems
(`BootstrapLitLinked.lean`) still hold by definitional unfolding.

Second use, same axioms' hypothesis `bootstrap.peerGetQ` (`wp_proofUnserved`, `wp_proof_dist`): its
`bootstrap.clientGetQ` (`Proof/.../etcdserver/BootHttpQ.lean`, `http.ClientGet_implOk`'s statement at `Q`, witnessed)
takes the round tripper (`roundTripperOkP`, the `rtQ` one, passed through) and returns errors with `errStrOk`: both marked
`callerSupplied`. These were `dyn-cb .Error/.Is/.Unwrap`, hidden under the `dyn` rows of the same keys until the `Prt`
slot was marked; now `cs ... via bootstrap.clientGetQ`.

## G1: raft's `isLogger` by literal method names, the logger's type pinned

`isLogger l` (`Proof/go_etcd_io/raft/v3/InvLogger.lean`) is `logfOk l "Infof" ∧ logfOk l "Debugf" ∧ logfOk l "Warningf" ∧
logfOk l "Errorf"` (`isLoggerAll`, the old quantified body, equivalent: `isLogger_of_all`, `isLogger_all`); providers go
through `isLogger_of_all`. The raft configuration's logger carries `⌜lok.ty = ptr etcdserver.zapRaftLogger⌝` (`"%Hlty"`)
in `bootOkK`, `bootOkRK`, `bootRaftBuilt`, `bootRaftBuiltR`, and the proved posts of `NewRaftLoggerZap.spec` and
`raftConfig.spec` (etcd `319645612` `bootstrap.go:590`, `zap_raft.go:39-42`). The bootstrap axioms' `.?` row now traces
only to `bbolt.boltLogger` (p2-logarg).

**The 8 `closure` rows** (coordinator-E 7794354465, option 1): `closure bootstrap.wp_proof{One,Restart,Unserved,_dist}
*go.uber.org/zap.SugaredLogger.sweetenFields` and `... go.uber.org/zap.getMessage`. With the type pinned, the axioms'
classes pin `*zapRaftLogger.{Infof,Debugf,Warningf,Errorf}`, whose translated bodies call `(*zap.SugaredLogger).log`; its
two callees are names-only (`Code/go_uber_org/zap.toml`, pinS boot). Reason: `log` reaches them only after
`if lvl < DPanicLevel && !s.base.Core().Enabled(lvl) { return }` (zap v1.28.0 `sugar.go`), and the core is a no-op where
Lean states it: the axioms' precondition holds `zapLoggerOk cfg.Logger'` (`Spec/.../etcdserver/bootstrapOne.lean:73`,
`bootstrap.lean:76`), whose `zap.nopLogger` fixes the core to the value `nopCore{}` (`Spec/go_uber_org/zap/Defs.lean:38`,
`:86`), whose `Enabled` is `false` (`Proof/go_uber_org/zap/Logger__check.lean`, `zapcore/core.go:51`); the proved
`Logger.Named`, `WithOptions`, `Sugar` specs keep that core (`Proof/go_uber_org/zap/Logger__{Named,WithOptions,Sugar}.lean`)
and `NewRaftLoggerZap.spec` takes such a logger (`zapLoggerN`). Not stated in Lean: that `bootOkK`'s `lok` is
`NewRaftLoggerZap(cfg.Logger.Named("raft"))`'s result (the post pins only its type), so for these axioms the
unreachability of the two helpers is Go's (`bootstrap.go:590`) together with those Lean facts, not one Lean statement.
No claim of the axiom rests on the helpers' bodies. Pre-approved (same reason) for p2-logarg if it pins bbolt's zap logger.

## G2: otelgrpc's provider option (route (a))

`otelgrpc.NewServerHandler.implSpec`'s precondition adds `∃ o, ⌜o ∈ os⌝ ∗ otelSrvProvOpt o` (an option setting the
provider to an `otelTracerProviderOk` one; `WithTracerProvider.spec`'s post states it for a non-nil provider, proved) and its
post is `grpcStatsHandlerOk` (spans under `trace.isSpan`'s `callerSupplied` disjunct): the 6 `dyn` rows are `cs ... via
trace.isSpan`. The `*Raw` predicates of pin428 G2 are gone. `v3rpc.grpcCfgOk` adds `⌜C.tr = false⌝ ∨ ∃ o, ⌜o ∈ C.tos⌝ ∗
otelSrvProvOpt o`; the configuration facts read `cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false`,
proved from the examples' literals. coordinator-E's check: no axiom's post produces `v3rpc.grpcCfgOk`; it is built only by
the theorem `client.grpcCfgOk_of_startedM` (`ServeFromStart.lean`), and no axiom statement names a definition reaching it
(`etcdstart.grpcUp{,M,MAt,On}`, `Serve.specAt`). The one axiom the cascade touches, `etcd_dist.Serve_dist.wp_proof`, takes
the new fact in its precondition (`memberUpL`/`memberUpOnL`): it asks more of its caller, claims less.

## Measured (final run over lean `cf041595018`, with p2-logarg)

Build, `etc/gates.sh`, `tcb-report --check`, 91 collections and `pin-check --check` green. `dyn`/`dyn-cb` 32 -> 14: left
`dyn bootstrap.* .?` x4, now only through `bbolt.boltLogger` (its `∀ m, ⌜m ∈ boltLogMethods⌝`: bbolt's logger contract,
not restated by this branch), `etcd_noRefusal` 7, `leasehttp.RenewHTTP` 3. Trust base: no axiom or `sorry` added or
removed; 7 fingerprints CHANGED (`bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `etcd_dist.Serve_dist.wp_proof`,
`otelgrpc.NewServerHandler.implOk`, and `EtcdServer.leaseTimeToLive.implOk`, which reaches `isLogger` through the server's
raft node: the restatement, same meaning).
