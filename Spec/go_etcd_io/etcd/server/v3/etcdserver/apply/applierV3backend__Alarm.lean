/-
`apply.applierV3backend.Alarm` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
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

/-- **`a.Alarm(ar)`**: `GET` reads the alarm store; `ACTIVATE` (of an alarm other than `NONE`) and `DEACTIVATE` write it
(a critical section, or none) and move the alarm gauge; any other action returns `nil, nil`. Two uses, by `g`
(#98 Alarm GET, 2026-12-19): with the write right `E.RW` and the critical-section contract (`g = false`), any action,
the contract's post and an error the apply package describes; or (`g = true`) a `GET` under the environment's rest
resource `E.RO` at `rs` (given back), whose store reads no alarm there (`isAlarmStore`'s `Get` clause): no error,
the reply an owned empty `*pb.AlarmResponse` (`alarmGetResp`). -/
abbrev apply.applierV3backend.Alarm.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (am : AlarmModel) (g : Bool) (rs : RestM) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      apply.alarmRequestIs r am ∗
      (if g then iprop(⌜am.action = apply.alarmActGet⌝ ∗ E.RO rs) else iprop(E.RW ∗
        apply.mPreW E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post apply.bkRd)) }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"Alarm")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      if g then iprop(E.RO rs ∗ ⌜err = GoInterface.nil⌝ ∗ apply.alarmGetResp resp) else
      iprop(apply.mPostW E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post ∗
        applyErrIs err) }}

end spec

end EtcdGrove
end Perennial
