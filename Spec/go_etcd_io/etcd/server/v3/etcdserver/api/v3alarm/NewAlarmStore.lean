/-
`v3alarm.NewAlarmStore(lg, be)` (`alarms.go`): translated with its body and proved (alarm-noax,
2026-12-05, `Proof/.../v3alarm/NewAlarmStore.lean`; an axiom at the trust boundary from unit N4,
2026-10-17, D14d/D14f, until then). Lean-first (no Rocq counterpart); the server-construction unit,
stage N0 (2026-10-16, D13: `notes/decisions.md`), for `NewServer`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewAlarmStore(lg, ab)`** over schema's alarm backend `ab` wrapping the real backend `d`
(`NewAlarmBackend`'s result): an alarm store (its lock, `isAlarmStore`; the apply contract at the
backend's batch lock `Pk` and any frozen post-lock hook `f`, D14d, one write-back token per
write, the reader's open share lent, D14f), and no error (the alarm bucket is empty: no stored
alarm to decode). It takes **two write-back tokens** (`restore`'s `CreateAlarmBucket` `Unlock` and
its `ForceCommit` each spend one) and **the alarm bucket's claim tokens** (`rbClaimToks d.γB d.P
(· = "alarm")`, `GetAllAlarms`' read of the idle bucket), given back (alarm-noax, 2026-12-05, the
ledger's entry, coordinator-E's OK on #50: until then one token and no claim tokens, which
`restore`'s proved spec does not accept).

What the Go code does (`NewAlarmStore`, `restore`, `AlarmStore`'s methods, `schema`'s
`alarmBackend`, at the etcd pin): `restore` creates the alarm bucket (`LockOutsideApply`, `Unlock`:
one write-back, the token), reads every alarm (`GetAllAlarms`, a read transaction; a decoding
error is returned, no panic) into its map, and `ForceCommit`s (a commit: the second write-back
token, `alarmBackend.ForceCommit.spec`).
`Get` reads the map under the store's mutex. `Activate`/`Deactivate` change the map under it and
put or delete the member's encoding in the alarm bucket (`MustPutAlarm`/`MustDeleteAlarm`:
`LockInsideApply`, the backend open, a share lent in `mvcc.bkRTx`, the frozen hook run under
`Pk`; the alarm bucket a hook bucket, the readers' view unchanged; `Unlock`, one write-back). The
put's key is not empty for an alarm type other than `NONE` (the contract's premise of `Activate`,
`nonissues/etcd-alarm-activate-none-zero-fatal.md`).

Over an empty alarm bucket (a part of any bucket set `S` containing `alarm`,
`backend.rbPart d.γB S r`, says so; 2026-11-01, the backend-auth-split stage: until then the whole
writer's half `rbOwn`, and an error arm the empty bucket excludes), `restore` loads no alarm and
returns no error: `CreateAlarmBucket` (`LockOutsideApply`, the bucket created, empty if absent,
`Unlock`: after it the readers see the writer's contents on every bucket, the Go basis, so the
part comes back **idle**, `rbOwnIn`, at `r.insert "alarm" ∅`), then `GetAllAlarms` through one read
transaction (`RLock`…`RUnlock`, its slot borrowed from the pool by the caller's thread token:
`backend.bkRPool d.γB d.P d.be ∗ threadTok`, given back) sees it empty (the bucket unclaimed: the
claim tokens), unmarshals nothing, no error (`TestBksNewAlarmStoreIdle`,
`TestBks2RestoreEmptyNoError`), then `ForceCommit` (a commit, nothing pending: still idle), a
value method that loads `*ab`, so `ab`'s pointer is not nil (`⌜abl ≠ null⌝`, `NewAlarmBackend`'s
post; alarm-noax, 2026-12-05: until then not stated, and a nil `*alarmBackend` panics there). The bucket is in the backend's table (`d.P.has mvcc.alarmBI`: schema's
`Alarm`, `bucket{id: 4, name: "alarm"}`, as `UnsafeCreateBucket` takes it; 2026-11-01, E: so the
created bucket is among the backend's ghost names `γ.rbD`, as `rbOwnIn` of the result needs). So
the map is empty (`alarmEmpty a d.be`, 2026-11-01, J8a-5: the user's half of `a.types` and of its
map at `∅`, under which `Get` returns no alarm, `Get.spec`; until then the opaque token
`alarmFresh a`, traded for the apply contract). The apply contract is given outright: `Activate`,
the only writer of the map, needs the user's half (`alarmBeOn`, which the contract's write right
lends), so it cannot run while the user holds `alarmEmpty`. `Activate`/`Deactivate` write a
tracked bucket: they take and give back the tracked buckets' client half (`srvRestRW d.γB`, the
contract's `RW`, D22).

(D22 receiver epochs, S7c, 2026-10-23) The store's lock holds half of `a.be` (`alarmLockInv`), the
caller gets the other (`alarmBeOn a d.be`: `ab` wraps `d.be`); `Activate`/`Deactivate` read `a.be`
under the lock, so they write to the backend the caller's half names: the contract
(`alarmApplyOk`) is for whichever backend that is, at its batch lock and frozen hook, given a write
right lending that half; `Recover` (proved, `AlarmStore__Recover.lean`) moves both halves to a new
backend under the lock. Until S7c the contract was for `d` only, which `Recover` falsifies. -/
abbrev v3alarm.NewAlarmStore.spec : Prop :=
  ∀ (lg : Loc) (ab : GoInterface) (abl : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData),
  S go!"alarm" → d.P.has mvcc.alarmBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      ⌜lg ≠ null⌝ ∗
      ⌜ab = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty) #abl⌝ ∗
      ⌜abl ≠ null⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"be" abl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"lg" abl ↦□ lg ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗ backend.wbTok d.γB ∗
      backend.wbTok d.γB ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbPart d.γB S r ∗ ⌜(r.lookup go!"alarm").getD ∅ = ∅⌝ ∗
      backend.rbClaimToks d.γB d.P (· = go!"alarm") }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStore)) (Val #lg))
      (Val #ab))
  {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); ⌜err = GoInterface.nil ∧ a ≠ null⌝ ∗
      backend.bOpen d.γB qo ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB S (r.insert go!"alarm" ∅) ∗ backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      isAlarmStore a ∗ alarmEmpty a d.be ∗ alarmApplyOk a }}

/-- **`NewAlarmStore(lg, ab)` over a bucket holding the alarm set `Sb`** (#89 step 4, 2026-12-10): as
`v3alarm.NewAlarmStore.spec` (its `Sb = []` instance, which `EtcdServer.restoreAlarms` still uses), the
alarm bucket holding the image of `Sb` (`alarmBk Sb`, `Sb` without duplicates; absent counts as empty): the
user's half at `Sb` (`alarmSt a d.be Sb`: `restore` adds every decoded alarm), the bucket still `alarmBk Sb`. -/
abbrev v3alarm.NewAlarmStore.specS : Prop :=
  ∀ (lg : Loc) (ab : GoInterface) (abl : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (Sb : AlarmSet),
  S go!"alarm" → d.P.has mvcc.alarmBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      ⌜lg ≠ null⌝ ∗
      ⌜ab = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty) #abl⌝ ∗
      ⌜abl ≠ null⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"be" abl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"lg" abl ↦□ lg ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗ backend.wbTok d.γB ∗
      backend.wbTok d.γB ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbPart d.γB S r ∗ ⌜(r.lookup go!"alarm").getD ∅ = alarmBk Sb ∧ Sb.Nodup⌝ ∗
      backend.rbClaimToks d.γB d.P (· = go!"alarm") }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStore)) (Val #lg))
      (Val #ab))
  {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); ⌜err = GoInterface.nil ∧ a ≠ null⌝ ∗
      backend.bOpen d.γB qo ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB S (r.insert go!"alarm" (alarmBk Sb)) ∗
      backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      isAlarmStore a ∗ alarmSt a d.be Sb ∗ alarmApplyOk a }}

end spec

end EtcdGrove
end Perennial
