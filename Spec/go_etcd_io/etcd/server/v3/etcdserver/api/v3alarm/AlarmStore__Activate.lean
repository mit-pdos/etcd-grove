/-
`(*v3alarm.AlarmStore).Activate(id, at)` (`alarms.go`; alarm-noax, 2026-12-05: translated with its body;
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

/-- **`a.Activate(id, at)`**, by the store's user (its half of `a.be` and of the alarm map at `gm`,
`alarmBeOnM a d.be gm`: the store on the real backend `d`), for an alarm type other than `NONE` (`0`;
`{id, NONE}` may encode to the empty key, fatal: `nonissues/etcd-alarm-activate-none-zero-fatal.md`; its
one caller, `applierV3backend.Alarm`, skips `NONE`), under the store's mutex: the alarm `{id, at}` added to
the map (`addToMap`) and, if it was not there, written to the `Alarm` bucket under the backend's batch lock
(`MustPutAlarm`: the caller's critical-section contract at `d`'s batch-lock invariant `Pk` and frozen hook
`f`, a write-back token spent, the reader's token lent, the bucket's part, present, given back at the put).
It returns an alarm (`apply.alarmMemberIs`: the existing one, or the new one), the contract's `Post` (the
write) or `Pre` (no write), the user's half at the new map, and the bucket's part at some contents, the
bucket still present: what `apply.isAlarmStore`'s `Activate` clause needs (`alarmApplyOk`). -/
abbrev v3alarm.AlarmStore.Activate.spec : Prop :=
  ∀ (a : Loc) (id : w64) (at' : w32) (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (gm : GMap w32 GoMap) (bk : GMap GoString backend.BktData),
  at' ≠ W32 0 → (bk.lookup go!"alarm").isSome → d.P.has mvcc.alarmBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a ∗ alarmBeOnM a d.be gm ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗
      srvApi.csContractA Pk f Pre Q Post ∗ apply.bkWT d ∗ apply.bkRT d ∗
      backend.rbPart d.γB (· = go!"alarm") bk }}
    (App (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"Activate")) (Val #id))
      (Val #at'))
  {{ (m : Loc), RET #m; (Post ∨ Pre) ∗ apply.bkRT d ∗ alarmBeOn a d.be ∗ apply.alarmMemberIs m ∗
      ∃ bk' : GMap GoString backend.BktData, backend.rbPart d.γB (· = go!"alarm") bk' ∗
        ⌜(bk'.lookup go!"alarm").isSome⌝ }}

end spec

end EtcdGrove
end Perennial
