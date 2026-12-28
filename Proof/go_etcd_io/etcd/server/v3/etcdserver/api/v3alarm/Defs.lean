/-
etcd's alarm store (`server/etcdserver/api/v3alarm/alarms.go`): the shared vocabulary of
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__*.lean`. Lean-first (no
Rocq counterpart).

An `AlarmStore` keeps its alarms in `a.types`, a map from an alarm type to the set of the
members that raised it (an `alarmSet`, a map from a member id to its `*AlarmMember`), under the
mutex `a.mu`. `isAlarmStore a PA` (persistent) is that mutex with its lock invariant
`alarmLockInv a PA` (`PA` holds of the store's set at all times, #102 item 9): the map `a.types` and
every set in it, owned (`Activate`/`Deactivate`, out of
scope, change them under the lock), and (D22 receiver epochs, S7c, 2026-10-23) half of the
store's backend `a.be`, whose other half is its user's (`alarmBeOn a d`: the server's apply
thread, the only caller of `Activate`, `Deactivate` and `Recover`): `Recover` (since the fork's
`8fd98af04`, `applySnapshot` recovers the store in place) holds both under the lock to replace it,
so the user's half names the backend the store's writes go to. (#89 step 4, 2026-12-10) The alarms are
modelled: the store's set `S` (`AlarmSet.lean`), half of the map and of every set in it the lock's, half
the user's (`alarmMapAt`), so that the user's `alarmSt a be S` says what `Get` returns (`alarmGetOf S`), what
`Activate`/`Deactivate` make of it (`alarmRaise`/`alarmClear`), and what `Recover` restores from the bucket
(`alarmBk S`); until then the user's half named only the map of types (`alarmBeOnM`), and `Get` was exact
only at the empty map.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberFreeze
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmSet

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

open Iris.ProofMode in
/-- **A decoded `*AlarmMember` without unknown fields, frozen** (#89 step 4: `restore` adds the alarms
`GetAllAlarms` decodes to the store, read-only from then on; as `alarmMemLit_roC` a literal). -/
theorem alarmMemOwnC_roC (l : Loc) (c : EtcdPb.AlarmMemC) (hu : c.uf = []) (E : CoPset) :
    EtcdPb.alarmMemOwnC (GF := GF) l c ⊢ |={E}=> EtcdPb.alarmMemRoC l c := by
  unfold EtcdPb.alarmMemOwnC EtcdPb.alarmMemOwnAt EtcdPb.alarmMemOwnV EtcdPb.alarmMemRoC
    EtcdPb.alarmMemCells EtcdPb.alarmMemFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, Hus⟩, %Hf⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, us, sc'⟩
  rcases c with ⟨c1, c2, cu⟩
  simp only at Hf hu ⊢
  obtain ⟨h1, h2, -⟩ := Hf
  subst h1 h2 hu
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberID with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarm with #F2
  imod pbMsg_alloc_frac go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember l st sc' us [] du E
    (ufWire_nil _) $$ [state sizeCache unknownFields Hus] with #Hpb
  · iframe state sizeCache unknownFields Hus
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact ufWire_nil _

/-- **The alarm of member `j` and type `k`** (persistent; #89 step 4, 2026-12-10): a frozen
`*pb.AlarmMember` holding them, without unknown fields (`alarmMemOf (j, k)`): what the set of type `k` of
`a.types` holds at the key `j` (`addToMap` keys it by its own `MemberID` in the set of its own `Alarm`). -/
def alarmMemAt (m : Loc) (j : w64) (k : w32) : IProp GF :=
  EtcdPb.alarmMemRoC m (alarmMemOf (j, k))

instance alarmMemAt_persistent (m : Loc) (j : w64) (k : w32) :
    Persistent (alarmMemAt (GF := GF) m j k) := by
  unfold alarmMemAt; infer_instance

open Iris.ProofMode in
theorem alarmMemAt_ok (m : Loc) (j : w64) (k : w32) : alarmMemAt (GF := GF) m j k ⊢ alarmMemOk m := by
  iintro #H
  iunfold alarmMemOk
  iexists alarmMemOf (j, k)
  iunfold alarmMemAt at H
  iframe H
  ipureintro; rfl

/-- **The set of type `k` at `t`, at the fraction `q`, holding the members of type `k` of `S`** (#89 step 4):
the map `t` (a member id to its alarm) at `q`, its keys exactly `S`'s members of type `k`, each alarm
`alarmMemAt`. -/
def alarmSetAt (q : DFrac) (S : AlarmSet) (k : w32) (t : GoMap) : IProp GF :=
  iprop(∃ im : GMap w64 Loc, t ↦${q} im ∗ ⌜∀ j, (im !! j).isSome ↔ (j, k) ∈ S⌝ ∗
    [∗map] j ↦ x ∈ im, alarmMemAt x j k)

/-- Every set of the map `gm` (a type to its set) at `q`, holding `S`'s members of its type. -/
def alarmSetsAt (q : DFrac) (gm : GMap w32 GoMap) (S : AlarmSet) : IProp GF :=
  iprop([∗map] k ↦ t ∈ gm, alarmSetAt q S k t)

/-- **The map `a.types` at `tm`, at the fraction `q`, holding the set `S`** (#89 step 4): the map `tm` (a
type to its set) at `q`, every set in it at `q` (`alarmSetsAt`), `S` without duplicates, the type of every
member of `S` a key of the map (a type may have an empty set: `Deactivate` makes one). Invariant under
permutation of `S` (`alarmMapAt_perm`). -/
def alarmMapAt (q : DFrac) (tm : GoMap) (S : AlarmSet) : IProp GF :=
  iprop(∃ gm : GMap w32 GoMap, tm ↦${q} gm ∗ alarmSetsAt q gm S ∗
    ⌜S.Nodup ∧ ∀ p ∈ S, (gm !! p.2).isSome⌝)

/-- The lock invariant of `a.mu`: half of `a.types` and half of the map it holds, at the set `S` (the
other half is the store's user's, `alarmSt`: 2026-11-01, J8a-5, the map; #89 step 4, 2026-12-10, every set
in it too, until then owned here whole), and half of `a.be` (S7c). (#102 item 9, 2026-12-22) `S` satisfies
`PA`, which whoever makes or changes the set keeps: what a goroutine that has only the lock knows of the alarms. -/
def alarmLockInv (a : Loc) (PA : AlarmSet → Prop) : IProp GF :=
  iprop(∃ (tm : GoMap) (S : AlarmSet) (ab : GoInterface),
    alarmTypesAddr a ↦{DFrac.own (1 : Qp).half} tm ∗ alarmMapAt (DFrac.own (1 : Qp).half) tm S ∗
    alarmBeAddr a ↦{DFrac.own (1 : Qp).half} ab ∗ ⌜PA S⌝)

/-- The schema alarm backend `*alarmBackend` `abl` as an interface value. -/
abbrev alarmBkIface (abl : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty)
    #abl

/-- **The alarm store `a` is on the real backend at `be`, with the alarms `S`** (D22 receiver epochs, S7c,
2026-10-23; #89 step 4, 2026-12-10: indexed by the set; not persistent): its user's half of `a.be`, a schema
alarm backend over `be` with a logger (both read-only), and (2026-11-01, J8a-5) the user's half of `a.types`
and of the map it holds, every set in it included, at `S`. The store's writes and its `Recover` take it
(`apply.isAlarmStore`'s write right, `NewAlarmStore`'s contract): with the lock's half it names the backend
they write to, and the alarms are the lock's (`Get` returns `S`'s alarms of the type asked,
`alarmGetOf`). -/
def alarmSt (a be : Loc) (S : AlarmSet) : IProp GF :=
  iprop(∃ (abl lg : Loc) (tm : GoMap), ⌜lg ≠ null⌝ ∗
    alarmBeAddr a ↦{DFrac.own (1 : Qp).half} alarmBkIface abl ∗
    alarmBkBeAddr abl ↦□ (interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be :
        GoInterface) ∗
    alarmBkLgAddr abl ↦□ lg ∗
    alarmTypesAddr a ↦{DFrac.own (1 : Qp).half} tm ∗ alarmMapAt (DFrac.own (1 : Qp).half) tm S)

/-- **The alarm store `a` is on the real backend at `be`** (`alarmSt` at some set). -/
def alarmBeOn (a be : Loc) : IProp GF := iprop(∃ S : AlarmSet, alarmSt a be S)

/-- (2026-11-01, J8a-5) **The alarm store `a` on `be` has no alarm** (exclusive): `alarmSt` at the empty
set. `NewAlarmStore` and `Recover` over an empty alarm bucket give it, `Get` returns an empty slice under
it (until J8a-5 the opaque token `alarmFresh a` of the `NewAlarmStore` axiom, which only the boot had; until
#89 step 4 the user's half at the empty map). -/
def alarmEmpty (a be : Loc) : IProp GF := alarmSt a be []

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

open Iris.ProofMode in
/-- A set's two halves agree (both kept). -/
theorem alarm_set_halves_agree (t : GoMap) (im1 im : GMap w64 Loc) :
    t ↦${DFrac.own (1 : Qp).half} im1 ∗ t ↦${DFrac.own (1 : Qp).half} im ⊢
      (⌜im1 = im⌝ ∧ (t ↦${DFrac.own (1 : Qp).half} im1 ∗
        t ↦${DFrac.own (1 : Qp).half} im) : IProp GF) := by
  iintro H
  isplit
  · iapply ownMap_agree; iexact H
  · iexact H

/-- A set, whole from its two halves. -/
theorem alarm_set_join (t : GoMap) (im : GMap w64 Loc) :
    t ↦${DFrac.own (1 : Qp).half} im ∗ t ↦${DFrac.own (1 : Qp).half} im ⊢
      (t ↦$ im : IProp GF) := by
  have h := ((ownMap_fractional (GF := GF) (K := w64) (V := Loc) t im).fractional
    (1 : Qp).half (1 : Qp).half).2
  rw [Qp.half_add_half] at h
  exact h

/-- A set, split into its two halves. -/
theorem alarm_set_split (t : GoMap) (im : GMap w64 Loc) :
    (t ↦$ im : IProp GF) ⊢
      t ↦${DFrac.own (1 : Qp).half} im ∗ t ↦${DFrac.own (1 : Qp).half} im := by
  have h := ((ownMap_fractional (GF := GF) (K := w64) (V := Loc) t im).fractional
    (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at h
  exact h

open Iris.ProofMode in
/-- **A set's two halves make it whole**, at the members both halves agree on. -/
theorem alarmSetAt_join (S S' : AlarmSet) (k : w32) (t : GoMap) :
    alarmSetAt (GF := GF) (DFrac.own (1 : Qp).half) S k t ∗
      alarmSetAt (DFrac.own (1 : Qp).half) S' k t ⊢
      alarmSetAt (DFrac.own 1) S k t ∗ ⌜∀ j, (j, k) ∈ S ↔ (j, k) ∈ S'⌝ := by
  iintro ⟨H1, H2⟩
  iunfold alarmSetAt at H1
  iunfold alarmSetAt at H2
  icases H1 with ⟨%im, Ht, %Hr, #Hb⟩
  icases H2 with ⟨%im', Ht', %Hr', -⟩
  icases alarm_set_halves_agree t im im' $$ [Ht Ht'] with ⟨%He, Ht, Ht'⟩
  · iframe Ht Ht'
  subst He
  ihave Ht := alarm_set_join t im $$ [Ht Ht']
  · iframe Ht Ht'
  isplitl [Ht]
  · iunfold alarmSetAt
    iexists im
    iframe Ht Hb
    ipureintro; exact Hr
  ipureintro
  intro j
  rw [← Hr j, Hr' j]

open Iris.ProofMode in
/-- A set, split into two halves. -/
theorem alarmSetAt_split (S : AlarmSet) (k : w32) (t : GoMap) :
    alarmSetAt (GF := GF) (DFrac.own 1) S k t ⊢
      alarmSetAt (DFrac.own (1 : Qp).half) S k t ∗ alarmSetAt (DFrac.own (1 : Qp).half) S k t := by
  iintro H
  iunfold alarmSetAt at H
  icases H with ⟨%im, Ht, %Hr, #Hb⟩
  icases alarm_set_split t im $$ Ht with ⟨Ht, Ht'⟩
  isplitl [Ht]
  · iunfold alarmSetAt; iexists im; iframe Ht Hb; ipureintro; exact Hr
  · iunfold alarmSetAt; iexists im; iframe Ht' Hb; ipureintro; exact Hr

open Iris.ProofMode in
theorem alarmMemAt_of_roC (m : Loc) (j : w64) (k : w32) :
    EtcdPb.alarmMemRoC (GF := GF) m ⟨j, k, []⟩ ⊢ alarmMemAt m j k := by
  unfold alarmMemAt alarmMemOf
  iintro H; iexact H

theorem alarmMemAt_of_roC' (m : Loc) (c : EtcdPb.AlarmMemC) (hu : c.uf = []) :
    EtcdPb.alarmMemRoC (GF := GF) m c ⊢ alarmMemAt m c.memberID c.alarm := by
  obtain ⟨j, k, u⟩ := c
  simp only at hu
  subst hu
  exact alarmMemAt_of_roC m j k

open Iris.ProofMode in
/-- A set holding the same members of its type. -/
theorem alarmSetAt_congr (q : DFrac) {S S' : AlarmSet} (k : w32) (t : GoMap)
    (h : ∀ j, (j, k) ∈ S ↔ (j, k) ∈ S') :
    alarmSetAt (GF := GF) q S k t ⊢ alarmSetAt q S' k t := by
  iintro H
  iunfold alarmSetAt at H
  icases H with ⟨%im, Ht, %Hr, #Hb⟩
  iunfold alarmSetAt
  iexists im
  iframe Ht Hb
  ipureintro
  intro j
  rw [Hr j, h]

theorem alarmSetsAt_congr (q : DFrac) (gm : GMap w32 GoMap) {S S' : AlarmSet}
    (h : ∀ k t, gm !! k = some t → ∀ j, (j, k) ∈ S ↔ (j, k) ∈ S') :
    alarmSetsAt (GF := GF) q gm S ⊢ alarmSetsAt q gm S' := by
  unfold alarmSetsAt
  exact BigSepM.bigSepM_mono (fun {k t} hk => alarmSetAt_congr q k t (h k t hk))

open Iris.ProofMode in
theorem alarmSetAt_perm (q : DFrac) {S S' : AlarmSet} (h : ∀ p, p ∈ S ↔ p ∈ S') (k : w32) (t : GoMap) :
    alarmSetAt (GF := GF) q S k t ⊢ alarmSetAt q S' k t := by
  iintro H
  iunfold alarmSetAt at H
  icases H with ⟨%im, Ht, %Hr, #Hb⟩
  iunfold alarmSetAt
  iexists im
  iframe Ht Hb
  ipureintro
  intro j
  rw [Hr j, h]

theorem alarmSetsAt_join (gm : GMap w32 GoMap) (S S' : AlarmSet) :
    alarmSetsAt (GF := GF) (DFrac.own (1 : Qp).half) gm S ∗
      alarmSetsAt (DFrac.own (1 : Qp).half) gm S' ⊢
      alarmSetsAt (DFrac.own 1) gm S ∗
        ⌜∀ k t, gm !! k = some t → ∀ j, (j, k) ∈ S ↔ (j, k) ∈ S'⌝ := by
  unfold alarmSetsAt
  refine (BiEntails.of_eq BigSepM.bigSepM_sep_eq_symm).1.trans ?_
  refine (BigSepM.bigSepM_mono (fun {k t} _ => alarmSetAt_join S S' k t)).trans ?_
  refine (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1.trans ?_
  refine sep_mono_right ?_
  refine BigSepM.bigSepM_pure_intro.trans ?_
  exact pure_mono fun h k t hk => h k t hk

theorem alarmSetsAt_split (gm : GMap w32 GoMap) (S : AlarmSet) :
    alarmSetsAt (GF := GF) (DFrac.own 1) gm S ⊢
      alarmSetsAt (DFrac.own (1 : Qp).half) gm S ∗ alarmSetsAt (DFrac.own (1 : Qp).half) gm S := by
  unfold alarmSetsAt
  refine (BigSepM.bigSepM_mono (fun {k t} _ => alarmSetAt_split S k t)).trans ?_
  exact (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1

theorem alarmSetsAt_perm (q : DFrac) (gm : GMap w32 GoMap) {S S' : AlarmSet}
    (h : ∀ p, p ∈ S ↔ p ∈ S') :
    alarmSetsAt (GF := GF) q gm S ⊢ alarmSetsAt q gm S' := by
  unfold alarmSetsAt
  exact BigSepM.bigSepM_mono (fun {k t} _ => alarmSetAt_perm q h k t)

open Iris.ProofMode in
/-- **The map's two halves make it whole**, their sets the same up to order. -/
theorem alarmMapAt_join (tm : GoMap) (S S' : AlarmSet) :
    alarmMapAt (GF := GF) (DFrac.own (1 : Qp).half) tm S ∗
      alarmMapAt (DFrac.own (1 : Qp).half) tm S' ⊢
      alarmMapAt (DFrac.own 1) tm S ∗ ⌜S.Perm S'⌝ := by
  iintro ⟨H1, H2⟩
  iunfold alarmMapAt at H1
  iunfold alarmMapAt at H2
  icases H1 with ⟨%gm, Hm, Hs, %H⟩
  icases H2 with ⟨%gm', Hm', Hs', %H'⟩
  icases alarm_map_halves_agree tm gm gm' $$ [Hm Hm'] with ⟨%He, Hm, Hm'⟩
  · iframe Hm Hm'
  subst He
  ihave Hm := alarm_map_join tm gm $$ [Hm Hm']
  · iframe Hm Hm'
  icases alarmSetsAt_join gm S S' $$ [Hs Hs'] with ⟨Hs, %Hk⟩
  · iframe Hs Hs'
  isplitl [Hm Hs]
  · iunfold alarmMapAt
    iexists gm
    iframe Hm Hs
    ipureintro; exact H
  ipureintro
  apply alarmSet_perm_of_mem H.1 H'.1
  intro p
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (H.2 p hp)
    exact (Hk p.2 t ht p.1).1 hp
  · intro hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (H'.2 p hp)
    exact (Hk p.2 t ht p.1).2 hp

open Iris.ProofMode in
/-- The map, split into two halves. -/
theorem alarmMapAt_split (tm : GoMap) (S : AlarmSet) :
    alarmMapAt (GF := GF) (DFrac.own 1) tm S ⊢
      alarmMapAt (DFrac.own (1 : Qp).half) tm S ∗ alarmMapAt (DFrac.own (1 : Qp).half) tm S := by
  iintro H0
  iunfold alarmMapAt at H0
  icases H0 with ⟨%gm, Hm, Hs, %H⟩
  icases alarm_map_split tm gm $$ Hm with ⟨Hm, Hm'⟩
  icases alarmSetsAt_split gm S $$ Hs with ⟨Hs, Hs'⟩
  isplitl [Hm Hs]
  · iunfold alarmMapAt; iexists gm; iframe Hm Hs; ipureintro; exact H
  · iunfold alarmMapAt; iexists gm; iframe Hm' Hs'; ipureintro; exact H

open Iris.ProofMode in
/-- The map's set is taken up to order. -/
theorem alarmMapAt_perm (q : DFrac) (tm : GoMap) {S S' : AlarmSet} (h : S.Perm S') :
    alarmMapAt (GF := GF) q tm S ⊢ alarmMapAt q tm S' := by
  iintro H0
  iunfold alarmMapAt at H0
  icases H0 with ⟨%gm, Hm, Hs, %H⟩
  ihave Hs := alarmSetsAt_perm q gm (fun p => h.mem_iff) $$ Hs
  iunfold alarmMapAt
  iexists gm
  iframe Hm Hs
  ipureintro
  exact ⟨h.nodup_iff.1 H.1, fun p hp => H.2 p (h.mem_iff.2 hp)⟩

open Iris.ProofMode in
/-- A fresh map holds no alarm. -/
theorem alarmMapAt_empty (q : DFrac) (tm : GoMap) :
    (tm ↦${q} (∅ : GMap w32 GoMap) : IProp GF) ⊢ alarmMapAt q tm [] := by
  iintro Hm
  iunfold alarmMapAt
  iexists ∅
  iframe Hm
  isplitl []
  · iunfold alarmSetsAt
    iapply BigSepM.bigSepM_empty.2
    itrivial
  ipureintro
  exact ⟨List.nodup_nil, fun p hp => by cases hp⟩

open Iris.ProofMode in
theorem alarmSt_beOn (a be : Loc) (S : AlarmSet) : alarmSt (GF := GF) a be S ⊢ alarmBeOn a be := by
  iintro H
  iunfold alarmBeOn
  iexists S
  iexact H

open Iris.ProofMode in
/-- The alarms of a list of pairs are each of some pair. -/
theorem alarmMemAts_pairs (ps : List Loc) (l : AlarmSet) :
    ([∗list] p; x ∈ ps; l, alarmMemAt (GF := GF) p x.1 x.2) ⊢
      [∗list] p ∈ ps, ∃ (j : w64) (k : w32), alarmMemAt p j k := by
  induction ps generalizing l with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    cases l with
    | nil =>
      iintro H
      ihave %h := BigSepL2.bigSepL2_length $$ H
      cases h
    | cons x l =>
      iintro H
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hp, H⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hp]
      · iexists x.1, x.2; iexact Hp
      · iapply ih l $$ H

open Iris.ProofMode in
theorem alarmSt_perm (a be : Loc) {S S' : AlarmSet} (h : S.Perm S') :
    alarmSt (GF := GF) a be S ⊢ alarmSt a be S' := by
  iintro H0
  iunfold alarmSt at H0
  icases H0 with ⟨%abl, %lg, %tm, %Hlg, Hbe, #Hb, #Hl, Ht, Hm⟩
  ihave Hm := alarmMapAt_perm _ tm h $$ Hm
  iunfold alarmSt
  iexists abl, lg, tm
  iframe Hbe Hb Hl Ht Hm
  ipureintro; exact Hlg

theorem alarmEmpty_beOn (a be : Loc) : alarmEmpty (GF := GF) a be ⊢ alarmBeOn a be :=
  alarmSt_beOn a be []

/-- `a` is an alarm store whose set of alarms satisfies `PA` at all times (persistent): its mutex, with the lock
invariant. (`PA` of a store whose alarms may be raised is always true; of one in a deployment that raises none,
`(· = [])`.) -/
def isAlarmStore (a : Loc) (PA : AlarmSet → Prop) : IProp GF :=
  iprop(∃ γm, sync.isMutex γm (alarmMuAddr a) (alarmLockInv a PA))

instance isAlarmStore_persistent (a : Loc) (PA : AlarmSet → Prop) : Persistent (isAlarmStore (GF := GF) a PA) := by
  unfold isAlarmStore; infer_instance

/-- The close to other contents that agree on the buckets written. -/
theorem rbCloseS_congr (γ : backend.BNames) (P Q Post : IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (T : GoString → Prop)
    (bk b1 b2 : GMap GoString backend.BktData)
    (h : ∀ n, T n → b1.lookup n = b2.lookup n) :
    backend.rbCloseS γ P Q Post Pr T bk b1 ⊢
      backend.rbCloseS γ P Q Post Pr T bk b2 := by
  iintro H
  iunfold backend.rbCloseS
  iunfold backend.rbCloseS at H
  iintro %v0 %v1 %h0 %h1 %hoff HQ HPr Hrb
  iapply H $$ %v0 %v1 %h0 [] %hoff HQ HPr Hrb
  ipureintro; exact fun n hn => (h1 n hn).trans (h n hn).symm

end defs

end EtcdGrove
end Perennial
