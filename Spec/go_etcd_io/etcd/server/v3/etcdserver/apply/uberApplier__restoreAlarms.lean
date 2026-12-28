/-
`apply.uberApplier.restoreAlarms` (uber_applier.go). Lean-first (no Rocq counterpart); the vocabulary is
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

/-- **`a.restoreAlarms()`**: `applyV3` is the base chain's applier wrapped as the alarm store's
answers ask (`capped` for a `NOSPACE` alarm, then `corrupt` for a `CORRUPT` one; the store's
answers are any slices: any `ns cr`). -/
abbrev apply.uberApplier.restoreAlarms.spec : Prop :=
  ∀ (p ast : Loc) (base a : GoInterface) (T : IProp GF) (S : AlarmSet),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      structFieldRef uberApplier go!"alarmStore" p ↦□ ast ∗ apply.alarmGetIs ast T S ∗ T ∗
      structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
      structFieldRef uberApplier go!"applyV3" p ↦ a }}
    (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"restoreAlarms")) (Val #()))
  {{ RET #(); T ∗ ∃ a' : GoInterface,
      structFieldRef uberApplier go!"applyV3" p ↦ a' ∗
      □ (∀ (E : AEnv GF) (Ch : apply.KChan GF), apply.applierSpec E Ch (apply.baseChain E.authOn) base -∗
        apply.applierSpec E Ch (apply.alarmChain E.authOn (alarmHas S alarmTyNoSpace)
          (alarmHas S alarmTyCorrupt)) a') ∗
      apply.alarmShape (alarmHas S alarmTyNoSpace) (alarmHas S alarmTyCorrupt) base a' }}

end spec

end EtcdGrove
end Perennial
