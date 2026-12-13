/-
`apply.NewUberApplier` (uber_applier.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/InvUber.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`NewUberApplier(opts)`**: an `*uberApplier` `p` over the options `opts` (whose contracts
hold in `E`): its fields from the options and the base chain (`uberIs`, persistent), its current
applier the chain the alarm store's answers ask for (`restoreAlarms`: `alarmChain E.authOn ns cr`)
(2026-11-01, J8a: no reader resource `E.RD`, which the auth layer's `Apply` borrows from its caller;
until then its mutex took one). The options' logger a zap logger (`newApplierV3`'s; premise fixes 6). (Lease timing
S5 stage B, the claim tie's ghost, ledger 2026-12-07) In an environment where the options' `LeasePrimaryApplier`
meets its contract (`lpOk`), which `uberIs` keeps with the `leasePrimary` field. -/
abbrev apply.NewUberApplier.spec : Prop :=
  ∀ (opts : ApplierOptions) (T : IProp GF) (z : Bool),
  -- the backend stays under its quota (audit phase B3, D19h)
  apply.backendUnderQuota →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.alarmGetIs opts.AlarmStore' T z ∗ T ∗ zapLoggerOk opts.Logger' ∗ apply.quotaBackend opts.Backend' }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.NewUberApplier)) (Val #opts))
  {{ (ua : GoInterface), RET #ua; T ∗ ∃ p : Loc,
      ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
      ∀ (E : AEnv GF) (Ch : apply.KChan GF), apply.backendOptsOk E Ch opts -∗ apply.lpOk E opts.LeasePrimary' -∗
        apply.uberIs E Ch p opts ∗ ∃ ns cr : Bool, ⌜z = true → ns = false ∧ cr = false⌝ ∗
          apply.uberOwn E Ch p (apply.alarmChain E.authOn ns cr) }}

end spec

end EtcdGrove
end Perennial
