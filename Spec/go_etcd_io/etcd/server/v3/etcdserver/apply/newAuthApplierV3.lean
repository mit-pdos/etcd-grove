/-
`apply.newAuthApplierV3` (auth.go). Lean-first (no Rocq counterpart); the vocabulary is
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

/-- **`newAuthApplierV3(as, base, lessor)`**: the auth applier over `base` (an applier of the chain `c`), the auth store `as` and the lessor `lessor` with their contracts: a pointer whose interface value is an applier of the chain `auth c` (its mutex made, with its `authInfo`; 2026-11-01, J8a: until then also the reader resource `E.RD`, which `Apply` now borrows from its caller). -/
abbrev apply.newAuthApplierV3.spec : Prop :=
  ∀ (st base le : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.newAuthApplierV3))
      (Val #st)) (Val #base)) (Val #le))
  {{ (p : Loc), RET #p;
      -- (the auth plan's E2m) its shape: an auth applier over `base`, read-only
      structFieldRef authApplierV3 go!"applierV3" p ↦□ base ∗
      -- (the auth plan's E3k) its store and lessor, read-only, and its structure (`authIs`)
      structFieldRef authApplierV3 go!"as" p ↦□ st ∗ structFieldRef authApplierV3 go!"lessor" p ↦□ le ∗
      □ (∀ E : AEnv GF,
        apply.isAuthStore st E.Pk E.f E.BkTie E.RD E.authMode E.RW -∗ apply.isApplyLessor le E.γ E.mt E.Pk E.f E.BkTie E.legacyRO E.RW -∗
        apply.authIs E p base) ∗
      □ (∀ (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain),
        apply.isAuthStore st E.Pk E.f E.BkTie E.RD E.authMode E.RW -∗ apply.isApplyLessor le E.γ E.mt E.Pk E.f E.BkTie E.legacyRO E.RW -∗
        apply.applierSpec E Ch c base -∗
        apply.applierSpec E Ch (.auth E.authOn c) (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p)) }}

end spec

end EtcdGrove
end Perennial
