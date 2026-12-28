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

/-- **`a.Activate(id, at)`**, by the store's user (its half of `a.be` and of the alarms at the set `S`,
`alarmSt a d.be S`: the store on the real backend `d`), for an alarm type other than `NONE` (`0`;
`{id, NONE}` may encode to the empty key, fatal: `nonissues/etcd-alarm-activate-none-zero-fatal.md`; its
one caller, `applierV3backend.Alarm`, skips `NONE`), under the store's mutex: the pair `(id, at)` raised
(`addToMap`) and, if it was not there, written to the `Alarm` bucket under the backend's batch lock
(`MustPutAlarm`: the caller's critical-section contract at `d`'s batch-lock invariant `Pk` and frozen hook
`f`, a write-back token spent, the reader's token lent, the bucket's part, present, given back at the put).
It returns the alarm of the pair (`alarmMemAt`, and `apply.alarmMemberIs`: the existing one, or the new one),
the contract's `Post` (the write) or `Pre` (no write), the user's half at the set with the pair raised
(`alarmRaise S (id, at)`), and the bucket's part at some contents, the bucket still present and, if it was the
set's image (`alarmBk S`), the new set's: what `apply.isAlarmStore`'s `Activate` clause needs
(`alarmApplyOk`) and what the bucket's image follows. (#89 step 4, 2026-12-10: until then the user's half at
some map after the call, and nothing of the bucket's contents.) (I-B; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook
is lent `d`'s batch-lock read (`rtHeldBL`), which `LockInsideApply` gives it and takes back.
(#89 piece E, 2026-12-24) The bucket's part is the set's image, at the start and at the end (`bk'`: any contents whose
alarm bucket is the new set's image), and the write is closed once at the backend contract's `Pr` (`rbCloseS`,
`MustPutAlarm`'s).
(#102 item 9, 2026-12-22) The new set satisfies what the store keeps of its set (`isAlarmStore a PA`). -/
abbrev v3alarm.AlarmStore.Activate.spec : Prop :=
  ∀ (a : Loc) (id : w64) (at' : w32) (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (S : AlarmSet) (bk bk' : GMap GoString backend.BktData)
    (PA : AlarmSet → Prop) (Pr : GMap GoString backend.BktData → IProp GF),
  at' ≠ W32 0 → bk.lookup go!"alarm" = some (alarmBk S) →
  bk'.lookup go!"alarm" = some (alarmBk (alarmRaise S (id, at'))) → d.P.has mvcc.alarmBI →
  PA (alarmRaise S (id, at')) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ∗ alarmSt a d.be S ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗
      Pre ∗ mvcc.api.hookRun Pk f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
      backend.rbCloseS d.γB Pk Q Post Pr (· = go!"alarm") bk bk' ∗ apply.bkWT d ∗ apply.bkRT d ∗
      backend.rbPart d.γB (· = go!"alarm") bk }}
    (App (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"Activate")) (Val #id))
      (Val #at'))
  {{ (m : Loc), RET #m; (Post ∨ (Pre ∗ ⌜(id, at') ∈ S⌝)) ∗ apply.bkRT d ∗ alarmSt a d.be (alarmRaise S (id, at')) ∗
      alarmMemAt m id at' ∗ apply.alarmMemberIs m ∗
      backend.rbPart d.γB (· = go!"alarm") bk' }}

end spec

end EtcdGrove
end Perennial
