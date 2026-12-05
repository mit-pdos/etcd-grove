/-
etcd's alarm store (`server/etcdserver/api/v3alarm/alarms.go`): the shared vocabulary of
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__*.lean`. Lean-first (no
Rocq counterpart).

An `AlarmStore` keeps its alarms in `a.types`, a map from an alarm type to the set of the
members that raised it (an `alarmSet`, a map from a member id to its `*AlarmMember`), under the
mutex `a.mu`. `isAlarmStore a` (persistent) is that mutex with its lock invariant
`alarmLockInv a`: the map `a.types` and every set in it, owned (`Activate`/`Deactivate`, out of
scope, change them under the lock), and (D22 receiver epochs, S7c, 2026-10-23) half of the
store's backend `a.be`, whose other half is its user's (`alarmBeOn a d`: the server's apply
thread, the only caller of `Activate`, `Deactivate` and `Recover`): `Recover` (since the fork's
`8fd98af04`, `applySnapshot` recovers the store in place) holds both under the lock to replace it,
so the user's half names the backend the store's writes go to. What the alarms are is not
modelled (the apply thread only tests whether there is one).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The address of `a.mu`. -/
abbrev alarmMuAddr (a : Loc) : Loc := structFieldRef v3alarm.AlarmStore go!"mu" a

/-- The address of `a.types`. -/
abbrev alarmTypesAddr (a : Loc) : Loc := structFieldRef v3alarm.AlarmStore go!"types" a

/-- The address of `a.be`. -/
abbrev alarmBeAddr (a : Loc) : Loc := structFieldRef v3alarm.AlarmStore go!"be" a

/-- The address of the schema alarm backend `abl`'s backend field. -/
abbrev alarmBkBeAddr (abl : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"be" abl

/-- The address of the schema alarm backend `abl`'s logger field. -/
abbrev alarmBkLgAddr (abl : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"lg" abl

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An alarm in the store** (persistent; alarm-noax, 2026-12-05): a frozen `*pb.AlarmMember`
(protobuf's read-only object, `EtcdPb.alarmMemRoC`) without unknown fields: `Activate` builds it as a
literal and freezes it before it marshals it (`MustPutAlarm`), `Deactivate` marshals it again
(`MustDeleteAlarm`) and returns it (its `Alarm` field read-only, `apply.alarmMemberIs`). -/
def alarmMemOk (m : Loc) : IProp GF :=
  iprop(∃ c : EtcdPb.AlarmMemC, EtcdPb.alarmMemRoC m c ∗ ⌜c.uf = []⌝)

instance alarmMemOk_persistent (m : Loc) : Persistent (alarmMemOk (GF := GF) m) := by
  unfold alarmMemOk; infer_instance

/-- The lock invariant of `a.mu`: half of the map `a.types` (from an alarm type to its set; the
other half is the store's user's, `alarmBeOnM`: 2026-11-01, J8a-5, until then owned here) and each
set (from a member id to its alarm), owned, each alarm in it frozen (`alarmMemOk`; alarm-noax,
2026-12-05: what `Activate`/`Deactivate` marshal and return); half of `a.be` (S7c). -/
def alarmLockInv (a : Loc) : IProp GF :=
  iprop(∃ (tm : GoMap) (gm : GMap w32 GoMap) (ab : GoInterface),
    alarmTypesAddr a ↦{DFrac.own (1 : Qp).half} tm ∗ tm ↦${DFrac.own (1 : Qp).half} gm ∗
    ([∗map] _k ↦ t ∈ gm, ∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ m ∈ im, alarmMemOk m) ∗
    alarmBeAddr a ↦{DFrac.own (1 : Qp).half} ab)

/-- The schema alarm backend `*alarmBackend` `abl` as an interface value. -/
abbrev alarmBkIface (abl : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty)
    #abl

/-- **The alarm store `a` is on the real backend at `be`, with the alarm map `gm`** (D22 receiver
epochs, S7c, 2026-10-23; not persistent): its user's half of `a.be`, a schema alarm backend over
`be` with a logger (both read-only), and (2026-11-01, J8a-5) the user's half of `a.types` and of its
map, at `gm`. The store's writes and its `Recover` take it (`apply.isAlarmStore`'s write right,
`NewAlarmStore`'s contract): with the lock's half it names the backend they write to, and the
alarm map is the lock's (`Get` with `gm = ∅` returns no alarm). -/
def alarmBeOnM (a be : Loc) (gm : GMap w32 GoMap) : IProp GF :=
  iprop(∃ (abl lg : Loc) (tm : GoMap), ⌜lg ≠ null⌝ ∗
    alarmBeAddr a ↦{DFrac.own (1 : Qp).half} alarmBkIface abl ∗
    alarmBkBeAddr abl ↦□ (interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be :
        GoInterface) ∗
    alarmBkLgAddr abl ↦□ lg ∗
    alarmTypesAddr a ↦{DFrac.own (1 : Qp).half} tm ∗ tm ↦${DFrac.own (1 : Qp).half} gm)

/-- **The alarm store `a` is on the real backend at `be`** (`alarmBeOnM` at some alarm map). -/
def alarmBeOn (a be : Loc) : IProp GF := iprop(∃ gm : GMap w32 GoMap, alarmBeOnM a be gm)

/-- (2026-11-01, J8a-5) **The alarm store `a` on `be` has no alarm** (exclusive): `alarmBeOnM` at
the empty map. `NewAlarmStore` and `Recover` over an empty alarm bucket give it, `Get` returns an
empty slice under it (until J8a-5 the opaque token `alarmFresh a` of the `NewAlarmStore` axiom,
which only the boot had). -/
def alarmEmpty (a be : Loc) : IProp GF := alarmBeOnM a be ∅

open Iris.ProofMode in
/-- The user's half and the lock's half of the alarm map agree (both kept). -/
theorem alarm_map_halves_agree (tm : GoMap) (gm1 gm : GMap w32 GoMap) :
    tm ↦${DFrac.own (1 : Qp).half} gm1 ∗ tm ↦${DFrac.own (1 : Qp).half} gm ⊢
      (⌜gm1 = gm⌝ ∧ (tm ↦${DFrac.own (1 : Qp).half} gm1 ∗
        tm ↦${DFrac.own (1 : Qp).half} gm) : IProp GF) := by
  iintro H
  isplit
  · iapply ownMap_agree; iexact H
  · iexact H

/-- The alarm map, whole from its two halves. -/
theorem alarm_map_join (tm : GoMap) (gm : GMap w32 GoMap) :
    tm ↦${DFrac.own (1 : Qp).half} gm ∗ tm ↦${DFrac.own (1 : Qp).half} gm ⊢
      (tm ↦$ gm : IProp GF) := by
  have h := ((ownMap_fractional (GF := GF) (K := w32) (V := GoMap) tm gm).fractional
    (1 : Qp).half (1 : Qp).half).2
  rw [Qp.half_add_half] at h
  exact h

/-- The alarm map, split into its two halves. -/
theorem alarm_map_split (tm : GoMap) (gm : GMap w32 GoMap) :
    (tm ↦$ gm : IProp GF) ⊢
      tm ↦${DFrac.own (1 : Qp).half} gm ∗ tm ↦${DFrac.own (1 : Qp).half} gm := by
  have h := ((ownMap_fractional (GF := GF) (K := w32) (V := GoMap) tm gm).fractional
    (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at h
  exact h


theorem alarmEmpty_beOn (a be : Loc) : alarmEmpty (GF := GF) a be ⊢ alarmBeOn a be := by
  iintro H
  iunfold alarmEmpty at H
  iunfold alarmBeOn
  iexists ∅
  iexact H

/-- `a` is an alarm store (persistent): its mutex, with the lock invariant. -/
def isAlarmStore (a : Loc) : IProp GF :=
  iprop(sync.isMutex (alarmMuAddr a) (alarmLockInv a))

instance isAlarmStore_persistent (a : Loc) : Persistent (isAlarmStore (GF := GF) a) := by
  unfold isAlarmStore; infer_instance

end defs

end EtcdGrove
end Perennial
