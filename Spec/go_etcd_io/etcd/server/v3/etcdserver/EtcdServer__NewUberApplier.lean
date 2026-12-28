/-
`(*EtcdServer).NewUberApplier()` (`server.go`: `apply.NewUberApplier` over the server's fields).
Lean-first (no Rocq counterpart); the server-construction unit, stage N0 (2026-10-16, D13:
`notes/decisions.md`), for `NewServer`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.NewUberApplier()`: `apply.NewUberApplier`'s result over the options it builds of the
server's fields (read-only; the server itself as the raft status and the snapshot server), (2026-11-01,
J8a: no auth store's reader resource, which the auth layer's `Apply` borrows from its caller); its
contract (`uberIs`, `uberOwn`) in every environment `E` for which `apply.NewUberApplier.spec`'s premise holds
(`backendOptsOk E opts`), given after the call (unit N4, 2026-10-17: the environment's post-lock
hook is installed after the call, `server.go:412`; until then `backendOptsOk` was a premise, at
any `TxnModeWriteWithSharedBuffer` and with `RaftStatus`/`SnapshotServer` unconstrained, which no
caller could discharge). The alarm store is the real one (`isAlarmStore a`: its `Get`). The logger
is a zap logger (`apply.NewUberApplier.spec`'s; premise-fixes-6). (Lease timing S5 stage B, the claim tie's ghost,
ledger 2026-12-07) The options' `LeasePrimaryApplier` is the server, whose contract (`apply.lpOk`) the wand makes from
the server's current backend and its lease-primary resource (`srvLpCtx`). (#89 piece E, 2026-12-24) The chain is
the alarm set `S`'s, the store's (`restoreAlarms`, `uber_applier.go:74-84`); until then only the uncapped one, at no alarm. -/
abbrev EtcdServer.NewUberApplier.spec : Prop :=
  ∀ (s lg a cl : Loc) (kv au le ci be fg : GoInterface) (quota : w64)
    (wad : time.Duration) (dq : DFrac) (T : IProp GF) (S : AlarmSet),
  -- the backend stays under its quota (audit phase B3, D19h)
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvKVAddr s ↦□ kv ∗ srvAlarmStoreAddr s ↦□ a ∗
      srvAuthStoreAddr s ↦□ au ∗ srvLessorAddr s ↦□ le ∗ srvClusterAddr s ↦□ cl ∗
      srvCIAddr s ↦□ ci ∗ srvBeAddr s ↦{dq} be ∗ apply.quotaBackend be ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
      srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
      srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
      isAlarmStore a CorruptionCheck.noSpaceOnly ∗ apply.alarmGetIs a T S ∗ T }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"NewUberApplier")) (Val #()))
  {{ (ua : GoInterface), RET #ua; srvBeAddr s ↦{dq} be ∗ T ∗ ∃ (p : Loc)
        (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions),
      ⌜ua = interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
      ⌜opts.Logger' = lg ∧ opts.KV' = kv ∧ opts.AlarmStore' = a ∧ opts.AuthStore' = au ∧
        opts.Lessor' = le ∧ opts.Cluster' = cl ∧ opts.ConsistentIndex' = ci ∧
        opts.Backend' = be ∧ opts.QuotaBackendBytesCfg' = quota ∧
        opts.WarningApplyDuration' = wad ∧
        opts.RaftStatus' = interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s ∧
        opts.SnapshotServer' = interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s⌝ ∗
      ∀ (E : apply.AEnv GF) (Ch : apply.KChan GF) (γk : KVNames) (γ : ApplyNames) (cix : Loc) (clu : Cluster),
        apply.backendOptsOk E Ch opts -∗ srvLpCtx s γk γ cix clu E -∗
        apply.uberIs E Ch p opts ∗
          apply.uberOwn E Ch p (apply.alarmChain E.authOn (alarmHas S alarmTyNoSpace) (alarmHas S alarmTyCorrupt)) }}

end spec

end EtcdGrove
end Perennial
