/-
`apply.newQuotaApplierV3` (quota.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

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

/-- **`newQuotaApplierV3(lg, cfg, be, app)`**: the quota applier over `app` (an applier of the chain `c`) and a backend quota: an applier of the chain `quota c`. A zap logger (`NewBackendQuota` logs through it;
premise fixes 6). -/
abbrev apply.newQuotaApplierV3.spec : Prop :=
  ∀ (lg : Loc) (cfg : w64) (be app : GoInterface),
  -- the backend stays under its quota (audit phase B3, D19h)
  apply.backendUnderQuota →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ zapLoggerOk lg ∗ apply.quotaBackend be }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.newQuotaApplierV3))
      (Val #lg)) (Val #cfg)) (Val #be)) (Val #app))
  {{ (a : GoInterface), RET #a;
      -- (the auth plan's E2m) its shape: a quota applier over `app`, read-only
      (∃ p : Loc, ⌜a = interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p⌝ ∗
        structFieldRef quotaApplierV3 go!"applierV3" p ↦□ app) ∗
      □ (∀ (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain), apply.applierSpec E Ch c app -∗
        apply.applierSpec E Ch (.quota c) a) }}

end spec

end EtcdGrove
end Perennial
