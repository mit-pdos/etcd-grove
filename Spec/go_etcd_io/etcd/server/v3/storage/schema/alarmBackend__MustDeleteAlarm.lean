/-
`(*alarmBackend).MustDeleteAlarm(alarm)` (`alarm.go`; alarm-noax, 2026-12-05: translated with its body and
proved over the backend's specs, for `AlarmStore.Deactivate`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`ab.MustDeleteAlarm(alarm)`** on the schema alarm backend `ab` over the real backend `d` (as
`MustPutAlarm`'s contract), for a frozen alarm member `alarm` without unknown fields (Go: one the store
holds): `BatchTx()`, `LockInsideApply()` (the hook's triple, then the caller's update: `Post`), `alarm`'s
encoding deleted from the `Alarm` bucket (`mustUnsafeDeleteAlarm`: a hook's bucket, so nothing the readers
see changes), the deferred `Unlock()` (which commits the pending delete), which gives the bucket's part
back **idle** (`rbOwnIn`) at the delete. The bucket is present (an `UnsafeDelete` on a missing bucket is
fatal) and in the backend's table (`d.P.has`). (D11 (b) step (ii) slice 4, ledger R-bk `d797074fd69`, confirmed by E `bb4a76ab190`: at the batch
lock's view-indexed client resource `Pr`, with the caller's one-shot close `rbCloseS` from the part's contents to the put's or the
delete's: the hook's `Q` and `Pr` spent together, under the lock just before the `Unlock` (as the member savers'
`specClose`; until 2026-12-24, #89 piece E, the contract's own close and an update of `Pr` apart, which a `Pr` tied to
the hook's write cannot give); callers at `Pr := True` take `rbCloseS_of_close`.) (I-B; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook
is lent `d`'s batch-lock read (`rtHeldBL`), which `LockInsideApply` gives it and takes back. -/
abbrev schema.alarmBackend.MustDeleteAlarm.spec : Prop :=
  ∀ (abl : Loc) (d : mvcc.KBReal) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (bk : GMap GoString backend.BktData) (W : IProp GF) (m : Loc) (c : EtcdPb.AlarmMemC)
    (Pr : GMap GoString backend.BktData → IProp GF),
  (bk.lookup go!"alarm").isSome → d.P.has mvcc.alarmBI → c.uf = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"be" abl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗ Pre ∗ mvcc.api.hookRun P f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
      apply.bkWT d ∗ apply.bkRT d ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗ backend.rbPart d.γB (· = go!"alarm") bk ∗
      EtcdPb.alarmMemRoC m c ∗ backend.rbCloseS d.γB P Q Post Pr (· = go!"alarm") bk (apply.bkDel bk go!"alarm" (EtcdPb.alarmMemEnc c)) }}
    (App (Val (abl @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty @!! go!"MustDeleteAlarm")) (Val #m))
  {{ RET #(); Post ∗ apply.bkRT d ∗
      backend.rbOwnIn d.γB (· = go!"alarm") (apply.bkDel bk go!"alarm" (EtcdPb.alarmMemEnc c)) }}

end spec

end EtcdGrove
end Perennial
