/-
`(*v3alarm.AlarmStore).Deactivate(id, at)` (`alarms.go`; alarm-noax, 2026-12-05: translated with its body;
until then `NewAlarmStore`'s apply contract, `alarmApplyOk`, assumed it). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`a.Deactivate(id, at)`**, by the store's user (its half of `a.be` and of the alarm map at `gm`,
`alarmBeOnM a d.be gm`: the store on the real backend `d`), under the store's mutex: the set of `at` made
if absent; if it holds an alarm of `id`, that alarm removed from it and deleted from the `Alarm` bucket
under the backend's batch lock (`MustDeleteAlarm`: the caller's critical-section contract at `d`'s
batch-lock invariant `Pk` and frozen hook `f`, a write-back token spent, the reader's token lent, the
bucket's part, present, given back at the delete) and returned (`apply.alarmMemberIs`), else `nil`
returned. The contract's `Post` (the write) or `Pre` (no write), the user's half at the new map, and the
bucket's part at some contents, the bucket still present: what `apply.isAlarmStore`'s `Deactivate`
clause needs (`alarmApplyOk`). -/
abbrev v3alarm.AlarmStore.Deactivate.spec : Prop :=
  ∀ (a : Loc) (id : w64) (at' : w32) (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (gm : GMap w32 GoMap) (bk : GMap GoString backend.BktData),
  (bk.lookup go!"alarm").isSome → d.P.has mvcc.alarmBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a ∗ alarmBeOnM a d.be gm ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗
      srvApi.csContractA Pk f Pre Q Post ∗ apply.bkWT d ∗ apply.bkRT d ∗
      backend.rbPart d.γB (· = go!"alarm") bk }}
    (App (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"Deactivate")) (Val #id))
      (Val #at'))
  {{ (m : Loc), RET #m; (Post ∨ Pre) ∗ apply.bkRT d ∗ alarmBeOn a d.be ∗
      (⌜m = null⌝ ∨ apply.alarmMemberIs m) ∗
      ∃ bk' : GMap GoString backend.BktData, backend.rbPart d.γB (· = go!"alarm") bk' ∗
        ⌜(bk'.lookup go!"alarm").isSome⌝ }}

end spec

end EtcdGrove
end Perennial
