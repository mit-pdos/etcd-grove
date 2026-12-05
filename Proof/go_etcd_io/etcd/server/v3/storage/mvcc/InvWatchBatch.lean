/-
The watcher group's batches (`watcher_group.go`: `eventBatch`, `watcherBatch`,
`newWatcherBatch`) and its choice of watchers (`choose`, `chooseAll`). Lean-first (no Rocq
counterpart); see `notes/decisions.md`, "The watcher group and the stream (unit 2)".

**Model.** An event is `EvM` (a put or a delete, its key-value, the previous one if any); an
`eventBatch` is `EventBatch` (its events, its count of revisions, `moreRev`), and
`eventBatch.add` is `ebAdd`, exactly. `newWatcherBatch` is `batchOf`: per member, the fold of
`ebAdd` over the events whose key its range holds at or above its `minRev` (`memberBatch`),
absent if there is none; the code's loops (the events in order, inside the members of the
event's key in the map's order) compute it whatever the order (`batchStepL_lookup`,
`batchOf_snoc`). `chooseAll`'s result is `minRevOf`: the least `minRev` of the members
(`2^63 - 1` if none), whatever the order (`minRevL_eq`).

**Representation.** The store's events are a persistent fact of their pointers (`evIs`: their
fields, the key-value read-only for good, `kvPtrFixed`). A batch holds its watcher's own copies
(`evOwn`, k8s 7f-3b: `newWatcherBatch` copies each event per watcher): the fields read-only
(`evRd`), the `PrevKv` field owned (`evPk`), which the response hands to its receiver.
`ownEventBatch eb B` owns the batch struct, its slice and its copies; `ownWatcherBatch wb Bm` the
map and each batch. The members' mutable fields are the caller's (`ownStates ST`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchGroup
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcd

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-! ## Events and batches (pure) -/

/-- An `mvccpb.Event`: a put or a delete (`del`), its key-value, the previous one if any. -/
structure EvM where
  del : Bool
  kv : EtcdKv
  prevKv : Option EtcdKv

/-- `eventBatch`'s model: its events, its count of distinct revisions (`revs`), and the first
revision left out (`moreRev`, `0` if none). -/
structure EventBatch where
  evs : List EvM
  revs : w64
  moreRev : w64

/-- `&eventBatch{}`. -/
def EventBatch.empty : EventBatch := ⟨[], W64 0, W64 0⟩

/-- `watchBatchMaxRevs` (a package `var`, never written by the verified code: `mvccInit`). -/
def watchBatchMaxRevsV : w64 := W64 1000

/-- `eventBatch.add`, exactly (signed comparisons): past the cap nothing; the first event
starts the batch with one revision; a higher mod revision than the last event's counts a
revision, and if that passes the cap the event is dropped and `moreRev` records its revision;
else the event is appended. -/
def ebAdd (eb : EventBatch) (ev : EvM) : EventBatch :=
  if sint.Z watchBatchMaxRevsV < sint.Z eb.revs then eb
  else match eb.evs.getLast? with
    | none => { evs := [ev], revs := W64 1, moreRev := eb.moreRev }
    | some last =>
      if sint.Z last.kv.modRev < sint.Z ev.kv.modRev then
        if sint.Z watchBatchMaxRevsV < sint.Z (eb.revs + W64 1) then
          { eb with revs := eb.revs + W64 1, moreRev := ev.kv.modRev }
        else { evs := eb.evs ++ [ev], revs := eb.revs + W64 1, moreRev := eb.moreRev }
      else { eb with evs := eb.evs ++ [ev] }

/-- The member `w` has a state, and the event's mod revision is at or above its `minRev`. -/
def minRevLe (ST : GMap Loc WatcherSt) (ev : EvM) (w : Loc) : Bool :=
  match ST !! w with
  | some st => decide (sint.Z st.minRev ≤ sint.Z ev.kv.modRev)
  | none => false

/-- A member's batch: the fold of `ebAdd` over the events its range holds at or above its
`minRev`; `none` if there is none. -/
def memberBatch (r : WatchRange) (st : WatcherSt) (evs : List EvM) : Option EventBatch :=
  evs.foldl (fun ob ev =>
    if r.covers ev.kv.key && decide (sint.Z st.minRev ≤ sint.Z ev.kv.modRev) then
      some (ebAdd (ob.getD .empty) ev)
    else ob) none

/-- `newWatcherBatch`: the batch of each member (of `W`, with its state in `ST`) that gets an
event. -/
def batchOf (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (evs : List EvM) :
    GMap Loc EventBatch :=
  ⟨fun w => match W.lookup w, ST.lookup w with
    | some r, some st => memberBatch r st evs
    | _, _ => none,
   by
    obtain ⟨l, hl⟩ := W.finite
    refine ⟨l, fun k h => hl k ?_⟩
    revert h
    cases W.lookup k <;> simp⟩

theorem batchOf_lookup (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (evs : List EvM)
    (w : Loc) :
    batchOf W ST evs !! w = (match W !! w, ST !! w with
      | some r, some st => memberBatch r st evs
      | _, _ => none) := rfl

theorem batchOf_nil (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) : batchOf W ST [] = ∅ := by
  refine GMap.ext (fun w => ?_)
  show (batchOf W ST [] !! w) = none
  rw [batchOf_lookup]
  cases W !! w <;> cases ST !! w <;> rfl

/-- One event added to the batches of the members `D`, in order, whose `minRev` it reaches
(`watcherBatch.add`, in `newWatcherBatch`'s inner loop). -/
def batchStepL (ST : GMap Loc WatcherSt) (ev : EvM) (D : List Loc) (Bm : GMap Loc EventBatch) :
    GMap Loc EventBatch :=
  D.foldl (fun Bm w =>
    if minRevLe ST ev w then <[w := ebAdd ((Bm !! w).getD .empty) ev]> Bm else Bm) Bm

/-- The order of the members does not matter. -/
theorem batchStepL_lookup (ST : GMap Loc WatcherSt) (ev : EvM) (D : List Loc)
    (Bm : GMap Loc EventBatch) (hnd : D.Nodup) (w : Loc) :
    batchStepL ST ev D Bm !! w =
      if w ∈ D ∧ minRevLe ST ev w = true then some (ebAdd ((Bm !! w).getD .empty) ev)
      else Bm !! w := by
  induction D generalizing Bm with
  | nil => simp [batchStepL]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    unfold batchStepL at ih ⊢
    rw [List.foldl_cons, ih _ hnd.2]
    by_cases hwx : w = x
    · subst hwx
      have : ¬ w ∈ xs := hnd.1
      by_cases hc : minRevLe ST ev w = true
      · simp [this, hc]
      · simp [this, hc]
    · have hl : (if minRevLe ST ev x = true then
            <[x := ebAdd ((Bm !! x).getD .empty) ev]> Bm else Bm) !! w = Bm !! w := by
        split
        · exact GMap.lookup_insert_ne _ _ (Ne.symm hwx)
        · rfl
      rw [hl]
      have hiff : (w ∈ xs ∧ minRevLe ST ev w = true) ↔
          (w ∈ x :: xs ∧ minRevLe ST ev w = true) := by
        simp [hwx]
      by_cases hin : w ∈ xs ∧ minRevLe ST ev w = true
      · rw [ite_eq_left hin, ite_eq_left (hiff.1 hin)]
      · rw [ite_eq_right hin, ite_eq_right (fun h => hin (hiff.2 h))]

/-- The members holding the event's key, in any order: the batches of the events so far and
this one. -/
theorem batchOf_snoc (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (evs : List EvM)
    (ev : EvM) (D : List Loc) (hnd : D.Nodup)
    (hD : ∀ w, w ∈ D ↔ (membersBy W (·.covers ev.kv.key) !! w).isSome) :
    batchStepL ST ev D (batchOf W ST evs) = batchOf W ST (evs ++ [ev]) := by
  refine GMap.ext (fun w => ?_)
  show batchStepL ST ev D (batchOf W ST evs) !! w = batchOf W ST (evs ++ [ev]) !! w
  rw [batchStepL_lookup _ _ _ _ hnd, batchOf_lookup, batchOf_lookup]
  have hD' := hD w
  rw [mem_membersBy] at hD'
  unfold memberBatch minRevLe
  cases hW : W !! w with
  | none =>
    have : w ∉ D := by rw [hD']; simp [hW]
    simp [this]
  | some r =>
    cases hS : ST !! w with
    | none => simp
    | some st =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hc : r.covers ev.kv.key = true <;>
        by_cases hm : sint.Z st.minRev ≤ sint.Z ev.kv.modRev <;> simp [hD', hW, hc, hm]

/-- The least `minRev` of the members `D` (signed), from `math.MaxInt64` (`chooseAll`). -/
def minRevStep (ST : GMap Loc WatcherSt) (m : Int) (w : Loc) : Int :=
  match ST !! w with
  | some st => min m (sint.Z st.minRev)
  | none => m

def minRevL (ST : GMap Loc WatcherSt) (D : List Loc) : Int :=
  D.foldl (minRevStep ST) (2 ^ 63 - 1)

/-- The least `minRev` of the members `S` (signed), `2^63 - 1` (`math.MaxInt64`) if none. -/
def minRevOf (ST : GMap Loc WatcherSt) (S : GMap Loc Unit) : Int :=
  minRevL ST S.domList

/-- The order of the members does not matter. -/
theorem minRevL_eq (ST : GMap Loc WatcherSt) (S : GMap Loc Unit) (D : List Loc) (hnd : D.Nodup)
    (hD : ∀ w, w ∈ D ↔ (S !! w).isSome) : minRevL ST D = minRevOf ST S := by
  unfold minRevOf minRevL
  apply List.Perm.foldl_eq'
  · rw [List.perm_ext_iff_of_nodup hnd (GMap.nodup_dom_list S)]
    intro a; rw [hD, GMap.mem_dom_list]
  · intro x _ y _ z
    unfold minRevStep
    cases ST !! x <;> cases ST !! y <;> simp only <;> omega

theorem minRevL_snoc (ST : GMap Loc WatcherSt) (D : List Loc) (w : Loc) :
    minRevL ST (D ++ [w]) = minRevStep ST (minRevL ST D) w := by
  unfold minRevL; rw [List.foldl_append]; rfl

/-- The first `n` members of a list, as a submap of `W`. -/
def takeMembers (W : GMap Loc WatchRange) (keys : List Loc) (n : Nat) : GMap Loc WatchRange :=
  GMap.filter (fun k _ => decide (k ∈ keys.take n)) W

theorem takeMembers_zero (W : GMap Loc WatchRange) (keys : List Loc) :
    takeMembers W keys 0 = ∅ := by
  refine GMap.ext (fun k => ?_)
  unfold takeMembers
  simp [GMap.lookup_filter]

theorem takeMembers_subseteq (W : GMap Loc WatchRange) (keys : List Loc) (n : Nat) :
    takeMembers W keys n ⊆ W := GMap.map_filter_subseteq _ _

theorem takeMembers_succ (W : GMap Loc WatchRange) (keys : List Loc) (n : Nat) (key : Loc)
    (r : WatchRange) (hkey : keys[n]? = some key) (hnd : keys.Nodup) (hW : W !! key = some r) :
    takeMembers W keys (n + 1) = <[key := r]> (takeMembers W keys n) ∧
      takeMembers W keys n !! key = none := by
  have htake : keys.take (n + 1) = keys.take n ++ [key] := by
    rw [List.take_add_one, hkey]; rfl
  have hnot : key ∉ keys.take n := by
    intro hm
    obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hm
    rw [List.getElem_take] at hjk
    have hj' : keys[j]? = some key := by
      rw [List.getElem?_eq_getElem (by simp at hj; omega)]; exact congrArg some hjk
    have := list_nodup_getElem?_inj keys hnd j n key hj' hkey
    simp at hj; omega
  constructor
  · refine GMap.ext (fun k => ?_)
    show takeMembers W keys (n + 1) !! k = <[key := r]> (takeMembers W keys n) !! k
    unfold takeMembers
    rw [htake]
    by_cases hk : k = key
    · subst hk
      simp [GMap.lookup_filter, hW]
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)]
      simp [GMap.lookup_filter, hk]
  · unfold takeMembers
    simp [GMap.lookup_filter, hnot]

/-- A map with values computed from the key (moved from `watchableStore__notify.lean`, D22
receiver epochs S6: `chooseAll`'s restore reset uses it too). -/
def gmapMapK {K V V' : Type} (f : K → V → V') (m : GMap K V) : GMap K V' :=
  ⟨fun k => (m.lookup k).map (f k),
   by
    obtain ⟨l, hl⟩ := m.finite
    exact ⟨l, fun k h => hl k (by simpa using h)⟩⟩

theorem gmapMapK_lookup {K V V' : Type} (f : K → V → V') (m : GMap K V) (k : K) :
    gmapMapK f m !! k = (m !! k).map (f k) := rfl

/-- **`chooseAll`'s reset of a watcher's restore flag** (D22 receiver epochs, S6): a member
beyond `curRev` (restoring, after `watchableStore.Restore`) has it cleared ("mark 'restore' done,
since it's chosen"). -/
def rstClear (curRev : w64) (st : WatcherSt) : WatcherSt :=
  if sint.Z curRev < sint.Z st.minRev then { st with restore := false } else st

/-- The states after `chooseAll(curRev, _)` over the members `D`. -/
def chooseRst (curRev : w64) (D : GMap Loc Unit) (ST : GMap Loc WatcherSt) : GMap Loc WatcherSt :=
  gmapMapK (fun w st => if (D !! w).isSome then rstClear curRev st else st) ST

/-- **`chooseAll`'s compacted members** (watches across a compaction, 2026-11-01): the members `Cm`
sent their compaction response, marked compacted (`w.compacted = true`). -/
def chooseCmp (Cm : GMap Loc Unit) (ST : GMap Loc WatcherSt) : GMap Loc WatcherSt :=
  gmapMapK (fun w st => if (Cm !! w).isSome then { st with compacted := true } else st) ST

/-- The members not behind the compaction revision `c` (`chooseAll`'s minimum is over them). -/
def notBehind (ST : GMap Loc WatcherSt) (c : w64) (w : Loc) : Bool :=
  match ST !! w with
  | some st => decide (sint.Z c ≤ sint.Z st.minRev)
  | none => true

@[simp] theorem rstClear_minRev (curRev : w64) (st : WatcherSt) :
    (rstClear curRev st).minRev = st.minRev := by
  unfold rstClear; split <;> rfl

@[simp] theorem rstClear_ch (curRev : w64) (st : WatcherSt) : (rstClear curRev st).ch = st.ch := by
  unfold rstClear; split <;> rfl

@[simp] theorem rstClear_victim (curRev : w64) (st : WatcherSt) :
    (rstClear curRev st).victim = st.victim := by
  unfold rstClear; split <;> rfl

@[simp] theorem rstClear_compacted (curRev : w64) (st : WatcherSt) :
    (rstClear curRev st).compacted = st.compacted := by
  unfold rstClear; split <;> rfl

theorem minRevL_chooseRst (curRev : w64) (D : GMap Loc Unit) (ST : GMap Loc WatcherSt)
    (L : List Loc) : minRevL (chooseRst curRev D ST) L = minRevL ST L := by
  unfold minRevL
  congr 1
  funext m w
  unfold minRevStep chooseRst
  rw [gmapMapK_lookup]
  cases ST !! w with
  | none => rfl
  | some st => simp only [Option.map_some]; split <;> simp

theorem minRevOf_chooseRst (curRev : w64) (D S : GMap Loc Unit) (ST : GMap Loc WatcherSt) :
    minRevOf (chooseRst curRev D ST) S = minRevOf ST S := minRevL_chooseRst _ _ _ _

/-! ## Ownership -/

section reprs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A `*mvccpb.KeyValue` holding `kv`, read-only for good (as `kvPtrIs true`, persistent). -/
def kvPtrFixed (p : Loc) (kv : EtcdKv) : IProp GF :=
  iprop(∃ (ks vs : GoSlice) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (uf : GoSlice) (sc : w32),
    ks ↦*□ kv.key ∗ vs ↦*□ kv.value ∗
    p ↦□ ({
      state' := st, Key' := ks, CreateRevision' := kv.createRev, ModRevision' := kv.modRev,
      Version' := kv.version, Value' := vs, Lease' := kv.lease, unknownFields' := uf,
      sizeCache' := sc } : go_etcd_io.etcd.api.v3.mvccpb.KeyValue))

instance kvPtrFixed_persistent (p : Loc) (kv : EtcdKv) :
    Persistent (kvPtrFixed (GF := GF) p kv) := by
  unfold kvPtrFixed; infer_instance

/-- A key-value points-to as the fields the watchers read (`Key`, `ModRevision`). -/
theorem kv_fields (l : Loc) (v : go_etcd_io.etcd.api.v3.mvccpb.KeyValue) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊢
      l.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Key"] ↦{dq} v.Key' ∗
        l.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"ModRevision"] ↦{dq} v.ModRevision' := by
  iintro H
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  iNamed H
  iframe Key ModRevision

/-- An event points-to as its fields `Type`, `Kv`, `PrevKv`. -/
theorem event_fields (l : Loc) (v : go_etcd_io.etcd.api.v3.mvccpb.Event) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊢
      l.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Type"] ↦{dq} v.Type' ∗
        l.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Kv"] ↦{dq} v.Kv' ∗
        l.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"PrevKv"] ↦{dq} v.PrevKv' := by
  iintro H
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  simp only [named]
  icases H with ⟨-, HT, HK, HP, -⟩
  iframe HT HK HP

/-- The type of an event: `Event_DELETE` or `Event_PUT`. -/
def evType (ev : EvM) : w32 := if ev.del then W32 1 else W32 0

/-- An event, read-only for good (events are shared by the batches of all watchers): its
type, its key-value, its previous key-value or `nil`. -/
def evIs (e : Loc) (ev : EvM) : IProp GF :=
  iprop(∃ (p q : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (uf : GoSlice) (sc : w32), ⌜e ≠ null ∧ p ≠ null⌝ ∗
    e ↦□ ({ state' := st, Type' := evType ev, Kv' := p, PrevKv' := q, unknownFields' := uf,
            sizeCache' := sc } : go_etcd_io.etcd.api.v3.mvccpb.Event) ∗
    kvPtrFixed p ev.kv ∗
    (match ev.prevKv with
     | none => ⌜q = null⌝
     | some pk => kvPtrFixed q pk))

instance evIs_persistent (e : Loc) (ev : EvM) : Persistent (evIs (GF := GF) e ev) := by
  unfold evIs
  cases ev.prevKv <;> infer_instance

/-! ### A watcher's own copy of an event (k8s 7f-3b)

`newWatcherBatch` (`watcher_group.go:79-96`) allocates a fresh `&mvccpb.Event{Type, Kv, PrevKv}`
per (watcher, event), and the batch's responses carry those copies; v3rpc's `sendWatch`
(`watch.go:447-455`) writes `PrevKv` into them. So a copy's `PrevKv` field is owned (`evPk`) by
whoever holds the copy (the batch, then the response), while its other fields and the key-value it
shares with the store's event are read-only for good (`evRd`). -/

/-- The `PrevKv` pointer `q` of an event whose previous key-value is `pk`: `nil` for none. -/
def prevKvIs (q : Loc) (pk : Option EtcdKv) : IProp GF :=
  match pk with
  | none => iprop(⌜q = null⌝)
  | some k => kvPtrFixed q k

instance prevKvIs_persistent (q : Loc) (pk : Option EtcdKv) :
    Persistent (prevKvIs (GF := GF) q pk) := by
  unfold prevKvIs; cases pk <;> infer_instance

/-- **An event's fields but `PrevKv`, read-only for good** (persistent): its type, its key-value
(a non-nil pointer, `kvPtrFixed`) and its protobuf bookkeeping. What the readers of an event
(`eventBatch.add`, the filters, `IsCreateEvent`) need. -/
def evRd (e : Loc) (ev : EvM) : IProp GF :=
  iprop(∃ (p : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (uf : GoSlice) (sc : w32), ⌜e ≠ null ∧ p ≠ null⌝ ∗
    e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"state"] ↦□ st ∗
    e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Type"] ↦□ evType ev ∗
    e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Kv"] ↦□ p ∗
    e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"unknownFields"] ↦□ uf ∗
    e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"sizeCache"] ↦□ sc ∗
    kvPtrFixed p ev.kv)

instance evRd_persistent (e : Loc) (ev : EvM) : Persistent (evRd (GF := GF) e ev) := by
  unfold evRd; infer_instance

/-- **An event's `PrevKv` field, owned** (at the fraction `q`: a victim batch, under the watchable
store's lock): its pointer is `ev`'s previous key-value (`prevKvIs`). -/
def evPk (e : Loc) (ev : EvM) (q : Qp := 1) : IProp GF :=
  iprop(∃ pq : Loc, e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"PrevKv"] ↦{DFrac.own q} pq ∗
    prevKvIs pq ev.prevKv)

/-- **A watcher's own copy of an event**: its fields read-only (`evRd`) and its `PrevKv` field
owned (`evPk`). -/
def evOwn (e : Loc) (ev : EvM) (q : Qp := 1) : IProp GF :=
  iprop(evRd e ev ∗ evPk e ev q)

/-- A copy's read-only fields, kept. -/
theorem evOwn_rd (e : Loc) (ev : EvM) (q : Qp) :
    evOwn (GF := GF) e ev q ⊢ evOwn e ev q ∗ evRd e ev := by
  iintro H
  iunfold evOwn at H
  icases H with ⟨#Hr, Hp⟩
  iunfold evOwn
  iframe Hr Hp

/-- Copies, as their read-only fields and their `PrevKv` fields. -/
theorem evOwns_split (l : List (Loc × EvM)) (q : Qp) :
    ([∗list] x ∈ l, evOwn (GF := GF) x.1 x.2 q) ⊣⊢
      ([∗list] x ∈ l, evRd x.1 x.2) ∗ [∗list] x ∈ l, evPk x.1 x.2 q := by
  unfold evOwn; exact BigSepL.bigSepL_sep_eqv

/-- A big separating conjunction, some of its elements dropped. -/
theorem bigSepL_filter_drop {A : Type} (p : A → Bool) (Φ : A → IProp GF) (l : List A) :
    ([∗list] x ∈ l, Φ x) ⊢ [∗list] x ∈ l.filter p, Φ x := by
  induction l with
  | nil => exact .rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · exact (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).1.trans
        ((sep_mono_right ih).trans (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).2)
    · exact (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).1.trans (sep_elim_right.trans ih)

/-- An event's key-value pointer and its mod revision, read-only. -/
theorem evRd_modRev (e : Loc) (ev : EvM) :
    evRd (GF := GF) e ev ⊢ ∃ p : Loc,
      e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Kv"] ↦□ p ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"ModRevision"] ↦□ ev.kv.modRev := by
  iintro #H
  iunfold evRd at H
  icases H with ⟨%p, %st, %uf, %sc, %Hnn, -, -, #Hk, -, -, #Hkv⟩
  iunfold kvPtrFixed at Hkv
  icases Hkv with ⟨%ks, %vs, %kst, %kuf, %ksc, -, -, #Hkp⟩
  icases kv_fields _ _ _ $$ Hkp with ⟨-, #HkM⟩
  iexists p
  iframe Hk HkM

/-- A shared event's fields but `PrevKv`. -/
theorem evIs_evRd (e : Loc) (ev : EvM) : evIs (GF := GF) e ev ⊢ evRd e ev := by
  iintro #H
  iunfold evIs at H
  icases H with ⟨%p, %q, %st, %uf, %sc, %Hnn, #Hev, #Hkv, -⟩
  icases typedPointsto_split _ _ _ $$ Hev with Hev
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hev
  iunfold evRd
  iexists p, st, uf, sc
  iframe state Type' Kv unknownFields sizeCache Hkv
  ipureintro; exact Hnn

/-- A watcher's copy, as allocated (`&mvccpb.Event{Type, Kv, PrevKv}`): its fields but `PrevKv`
made read-only for good. -/
theorem evOwn_intro (e p q : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (sc : w32) (ev : EvM) (hp : p ≠ null) (E : CoPset) :
    (e ↦ ({ state' := st, Type' := evType ev, Kv' := p, PrevKv' := q, unknownFields' := slice.nil,
            sizeCache' := sc } : go_etcd_io.etcd.api.v3.mvccpb.Event) : IProp GF) ∗
      kvPtrFixed p ev.kv ∗ prevKvIs q ev.prevKv ⊢ |={E}=> evOwn e ev := by
  iintro ⟨He, #Hkv, #Hq⟩
  ihave %Hnn := typedPointsto_not_null $$ He
  icases typedPointsto_split _ _ _ $$ He with He
  simp only [TypedPointsto.typedPointstoDef]
  iNamed He
  ipersist state
  ipersist Type'
  ipersist Kv
  ipersist unknownFields
  ipersist sizeCache
  imodintro
  iunfold evOwn
  isplitr
  · iunfold evRd
    iexists p, st, slice.nil, sc
    iframe state Type' Kv unknownFields sizeCache Hkv
    ipureintro; exact ⟨Hnn, hp⟩
  · iunfold evPk
    iexists q
    iframe PrevKv Hq

/-- A watcher's copy given up for good (handed to a reader that needs no write): the shared
event's form, its `PrevKv` field made read-only too. -/
theorem evOwn_persist (e : Loc) (ev : EvM) (q : Qp) :
    evOwn (GF := GF) e ev q ⊢ |==> evIs e ev := by
  iintro H
  iunfold evOwn at H
  icases H with ⟨#Hr, Hp⟩
  iunfold evRd at Hr
  icases Hr with ⟨%p, %st, %uf, %sc, %Hnn, #Hs, #Ht, #Hk, #Hu, #Hz, #Hkv⟩
  iunfold evPk at Hp
  icases Hp with ⟨%pq, Hpk, #Hq⟩
  ipersist Hpk
  imodintro
  iunfold evIs
  iexists p, pq, st, uf, sc
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iapply typedPointsto_combine _ _ _ Hnn.1
    simp only [TypedPointsto.typedPointstoDef]
    simp only [named]
    iframe Hs Ht Hk Hpk Hu Hz
  iframe Hkv
  iunfold prevKvIs at Hq
  cases ev.prevKv <;> iexact Hq

/-- Copies given up for good. -/
theorem evOwns_persist (l : List (Loc × EvM)) (q : Qp) :
    ([∗list] x ∈ l, evOwn (GF := GF) x.1 x.2 q) ⊢ |==> [∗list] x ∈ l, evIs x.1 x.2 := by
  induction l with
  | nil => iintro -; imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, H⟩
    imod evOwn_persist a.1 a.2 q $$ Ha with #Ha
    imod ih $$ H with #H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe Ha H

/-! ### The laws of the three representations

What every module outside this one uses of `kvPtrFixed`, `evIs` and `evRd` (none unfolds them, PRINCIPLES "A
client does not unfold … any other module's"): how a fresh literal becomes one (`*_intro`, at any mask), and what
a reader sees of one (`*_fields`). -/

omit package_sem in
/-- **A `*mvccpb.KeyValue` literal, fixed for good**: owned, its fields `kv`'s, its unknown fields nil, its key
and value bytes at any fraction. -/
theorem kvPtrFixed_intro (p : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (ks vs : GoSlice) (sc : w32) (kv : EtcdKv) (dk dv : DFrac) (E : CoPset) :
    (p ↦ ({ state' := st, Key' := ks, CreateRevision' := kv.createRev, ModRevision' := kv.modRev,
            Version' := kv.version, Value' := vs, Lease' := kv.lease, unknownFields' := slice.nil,
            sizeCache' := sc } : go_etcd_io.etcd.api.v3.mvccpb.KeyValue) : IProp GF) ∗
      ks ↦*{dk} kv.key ∗ vs ↦*{dv} kv.value ⊢ |={E}=> kvPtrFixed p kv := by
  iintro ⟨Hp, Hk, Hv⟩
  imod (typedPointsto_dfractional (GF := GF) p _).dfractional_persist _ $$ Hp with #Hp
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imodintro
  iunfold kvPtrFixed
  iexists ks, vs, st, slice.nil, sc
  iframe Hk Hv Hp

omit package_sem in
/-- **A fixed key-value's fields**: not nil, its six visible fields read-only at `kv`'s, its key's and value's
bytes read-only. -/
theorem kvPtrFixed_fields (p : Loc) (kv : EtcdKv) :
    kvPtrFixed (GF := GF) p kv ⊢ ⌜p ≠ null⌝ ∗ ∃ ks vs : GoSlice,
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Key"] ↦□ ks ∗ ks ↦*□ kv.key ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"CreateRevision"] ↦□ kv.createRev ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"ModRevision"] ↦□ kv.modRev ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Version"] ↦□ kv.version ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Value"] ↦□ vs ∗ vs ↦*□ kv.value ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Lease"] ↦□ kv.lease := by
  iintro #H
  iunfold kvPtrFixed at H
  icases H with ⟨%ks, %vs, %st, %uf, %sc, #Hks, #Hvs, #Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  isplitr
  · ipureintro; exact Hnn
  iexists ks, vs
  iframe #

omit package_sem in
/-- **An `*mvccpb.Event` literal, shared for good**: owned, its type `ev`'s, its key-value fixed, its previous
one `ev`'s (`prevKvIs`), its unknown fields nil. -/
theorem evIs_intro (e p q : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32)
    (ev : EvM) (E : CoPset) :
    (e ↦ ({ state' := st, Type' := evType ev, Kv' := p, PrevKv' := q, unknownFields' := slice.nil,
            sizeCache' := sc } : go_etcd_io.etcd.api.v3.mvccpb.Event) : IProp GF) ∗
      kvPtrFixed p ev.kv ∗ prevKvIs q ev.prevKv ⊢ |={E}=> evIs e ev := by
  iintro ⟨He, #Hkv, #Hq⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ He
  ihave ⟨%Hpnn, -⟩ := kvPtrFixed_fields p ev.kv $$ Hkv
  imod (typedPointsto_dfractional (GF := GF) e _).dfractional_persist _ $$ He with #He
  imodintro
  iunfold evIs
  iexists p, q, st, slice.nil, sc
  isplitr
  · ipureintro; exact ⟨Hnn, Hpnn⟩
  iframe He Hkv
  iunfold prevKvIs at Hq
  cases ev.prevKv <;> iexact Hq

omit package_sem in
/-- **A shared event's fields**: not nil, its type, its key-value pointer (not nil, fixed) and its `PrevKv`
pointer (`prevKvIs`) read-only. -/
theorem evIs_fields (e : Loc) (ev : EvM) :
    evIs (GF := GF) e ev ⊢ ∃ p q : Loc, ⌜e ≠ null ∧ p ≠ null⌝ ∗
      e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Type"] ↦□ evType ev ∗
      e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Kv"] ↦□ p ∗
      e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"PrevKv"] ↦□ q ∗
      kvPtrFixed p ev.kv ∗ prevKvIs q ev.prevKv := by
  iintro #H
  iunfold evIs at H
  icases H with ⟨%p, %q, %st, %uf, %sc, %Hnn, #Hev, #Hkv, #Hq⟩
  icases typedPointsto_split _ _ _ $$ Hev with #Hev
  simp only [TypedPointsto.typedPointstoDef]
  simp only [named]
  icases Hev with ⟨-, #HT, #HK, #HP, -⟩
  iexists p, q
  isplitr
  · ipureintro; exact Hnn
  iframe HT HK HP Hkv
  iunfold prevKvIs
  cases ev.prevKv <;> iexact Hq

omit package_sem in
/-- **A copy's read-only fields**: not nil, its type and its key-value pointer (not nil, fixed). -/
theorem evRd_fields (e : Loc) (ev : EvM) :
    evRd (GF := GF) e ev ⊢ ∃ p : Loc, ⌜e ≠ null ∧ p ≠ null⌝ ∗
      e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Type"] ↦□ evType ev ∗
      e.[go_etcd_io.etcd.api.v3.mvccpb.Event, go!"Kv"] ↦□ p ∗ kvPtrFixed p ev.kv := by
  iintro #H
  iunfold evRd at H
  icases H with ⟨%p, %st, %uf, %sc, %Hnn, -, #HT, #HK, -, -, #Hkv⟩
  iexists p
  iframe HT HK Hkv
  ipureintro; exact Hnn

omit package_sem in
/-- **A copy's read-only fields do not depend on its previous key-value.** -/
theorem evRd_prevKv (e : Loc) (ev : EvM) (pk : Option EtcdKv) :
    evRd (GF := GF) e ev ⊢ evRd e { ev with prevKv := pk } := by
  unfold evRd evType; exact .rfl

/-- The batch at `eb` holds `B`: its fields, its slice of events (owned, with its capacity),
each event a copy of its own (`evOwn`, k8s 7f-3b: `newWatcherBatch` copies them); at the fraction
`q` (a victim batch, under the watchable store's lock). -/
def ownEventBatch (eb : Loc) (B : EventBatch) (q : Qp := 1) : IProp GF :=
  iprop(∃ (s : GoSlice) (ps : List Loc),
    typedPointsto eb ({ evs' := s, revs' := B.revs, moreRev' := B.moreRev } : eventBatch)
      (DFrac.own q) ∗
    ownSlice s ps (DFrac.own q) ∗ ownSliceCap Loc s (DFrac.own q) ∗ ⌜ps.length = B.evs.length⌝ ∗
    [∗list] x ∈ ps.zip B.evs, evOwn x.1 x.2 q)

/-- The watcher batch `wb` (a `map[*watcher]*eventBatch`) holds `Bm`: each member's batch,
owned, at a non-nil pointer. -/
def ownWatcherBatch (wb : GoMap) (Bm : GMap Loc EventBatch) (q : Qp := 1) : IProp GF :=
  iprop(∃ PB : GMap Loc (Loc × EventBatch),
    ownMap wb (DFrac.own q) (GMap.fmap Prod.fst PB) ∗ ⌜Bm = GMap.fmap Prod.snd PB⌝ ∗
    [∗map] _w ↦ p ∈ PB, ⌜p.1 ≠ null⌝ ∗ ownEventBatch p.1 p.2 q)

/-- The members' mutable fields (the caller's: the store's, or a batch's). -/
def ownStates (ST : GMap Loc WatcherSt) : IProp GF :=
  iprop([∗map] w ↦ st ∈ ST, watcherOwn w st)

/-- A big separating conjunction over a map with values computed from the key. -/
theorem bigSepM_gmapMapK {V V' : Type} (f : Loc → V → V') (m : GMap Loc V)
    (Φ : Loc → V' → IProp GF) :
    ([∗map] k ↦ y ∈ gmapMapK f m, Φ k y) ⊣⊢ [∗map] k ↦ y ∈ m, Φ k (f k y) := by
  refine Iris.Std.LawfulFiniteMap.induction_on (P := fun m : GMap Loc V =>
    ([∗map] k ↦ y ∈ gmapMapK f m, Φ k y) ⊣⊢ [∗map] k ↦ y ∈ m, Φ k (f k y)) ?_ ?_ m
  · have h0 : gmapMapK f (∅ : GMap Loc V) = ∅ := GMap.ext (fun _ => rfl)
    rw [h0]
    exact BiEntails.trans BigSepM.bigSepM_empty ⟨BigSepM.bigSepM_empty.2, BigSepM.bigSepM_empty.1⟩
  · intro i x m0 hi ih
    have hins : gmapMapK f (Iris.Std.PartialMap.insert m0 i x) =
        Iris.Std.PartialMap.insert (gmapMapK f m0) i (f i x) := by
      refine GMap.ext (fun k => ?_)
      show (gmapMapK f (<[i := x]> m0)) !! k = (<[i := f i x]> (gmapMapK f m0)) !! k
      rw [gmapMapK_lookup]
      by_cases hk : i = k
      · subst hk; rw [GMap.lookup_insert, GMap.lookup_insert]; rfl
      · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_insert_ne _ _ hk, gmapMapK_lookup]
    have hi' : Iris.Std.PartialMap.get? (gmapMapK f m0) i = none := by
      show (gmapMapK f m0) !! i = none
      rw [gmapMapK_lookup]
      have : m0 !! i = none := hi
      rw [this]; rfl
    rw [hins]
    refine BiEntails.trans (BigSepM.bigSepM_insert hi') ?_
    refine BiEntails.trans ?_ ⟨(BigSepM.bigSepM_insert hi).2, (BigSepM.bigSepM_insert hi).1⟩
    exact ⟨sep_mono_right ih.1, sep_mono_right ih.2⟩

/-- The group's all-watchers set, lent (to iterate it): the group's struct and the set, and
the group back from them. -/
theorem ownWatcherGroup_watchers (wg : Loc) (W : GMap Loc WatchRange) :
    ownWatcherGroup (GF := GF) wg W ⊢
      ∃ v : watcherGroup, wg ↦ v ∗ ownWatcherSet v.watchers' (domSet W) ∗
        (wg ↦ v -∗ ownWatcherSet v.watchers' (domSet W) -∗ ownWatcherGroup wg W) := by
  iintro Hg
  unfold ownWatcherGroup
  icases Hg with ⟨%km, %ws, %t, %KM, %L, Hg⟩
  iNamed Hg
  iexists _
  iframe Hwg Hws
  iintro Hwg Hws
  iexists km, ws, t, KM, L
  simp only [named]
  iframe Hwg Hws Hfixed Hkm Hivt Hranges
  ipureintro; exact HL

end reprs

end mvcc
end EtcdGrove
end Perennial
