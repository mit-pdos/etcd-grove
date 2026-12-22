/-
**The endpoints of a service as etcd's state** (#102 item 7, 2026-12-22), pure: the keys under
`target + "/"` (`epKvs`), each value `json.Marshal`'s of an `internal.Update` (`epDec`), whose address is
`addrOf` (the encoding is injective, `internal.updateJson_inj`); the map `List` returns (`epMap`); and the
manager's prefix get (`epGetOps`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.Defs
public import Proof.go_etcd_io.etcd.client.v3.PrefixRange
public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

/-- Valid UTF-8 strings of one encoding are equal. -/
theorem internal.updateJson_inj (op : w8) (a b : GoString) (ha : utf8Valid a) (hb : utf8Valid b)
    (h : internal.updateJson op a = internal.updateJson op b) : a = b := by
  unfold internal.updateJson at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left
    (List.append_cancel_left h))))
  have h2 : [] ++ jsonQuote a ++ (go!",\"Metadata\":" ++ (go!"null" ++ [W8 125])) =
      [] ++ jsonQuote b ++ (go!",\"Metadata\":" ++ (go!"null" ++ [W8 125])) := by
    simpa only [List.nil_append] using h1
  have e1 := (unq_jsonQuote a [] (go!",\"Metadata\":" ++ (go!"null" ++ [W8 125]))).1
  have e2 := (unq_jsonQuote b [] (go!",\"Metadata\":" ++ (go!"null" ++ [W8 125]))).1
  rw [h2, e2, quoteDec_utf8_0 a ha, quoteDec_utf8_0 b hb] at e1
  exact e1.symm

namespace naming

open go_etcd_io.etcd.client.v3.naming

/-- The value `v` is a registration's: the JSON of an `Update` with a valid UTF-8 address. -/
def epDec (v : GoString) : Prop := ∃ a : GoString, utf8Valid a ∧ v = internal.updateJson (W8 0) a

open Classical in
/-- **The address in a registration's value.** -/
def addrOf (v : GoString) : GoString := if h : epDec v then h.choose else []

theorem addrOf_updateJson (a : GoString) (h : utf8Valid a) : addrOf (internal.updateJson (W8 0) a) = a := by
  have hd : epDec (internal.updateJson (W8 0) a) := ⟨a, h, rfl⟩
  unfold addrOf
  rw [dite_eq_left hd]
  exact (internal.updateJson_inj _ _ _ h hd.choose_spec.1 hd.choose_spec.2).symm

theorem epDec_eq {v : GoString} (h : epDec v) : utf8Valid (addrOf v) ∧ v = internal.updateJson (W8 0) (addrOf v) := by
  unfold addrOf
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The service's directory. -/
abbrev epDir (target : GoString) : GoString := target ++ go!"/"

/-- **The service's key-values** of a store. -/
def epKvs (target : GoString) (kvs : List EtcdKv) : List EtcdKv :=
  kvs.filter fun v => decide (epDir target <+: v.key)

/-- **Every key-value of the service is a registration.** -/
def epOk (target : GoString) (kvs : List EtcdKv) : Prop := ∀ v ∈ epKvs target kvs, epDec v.value

section maps
variable [GooseExts]

/-- The endpoint of a registration's value. -/
def epOf (v : GoString) : endpoints.Endpoint := { Addr' := addrOf v, Metadata' := GoInterface.nil }

/-- **`List`'s map** of the key-values `kvs`: each key's endpoint. -/
def epMap (kvs : List EtcdKv) : GMap GoString endpoints.Endpoint :=
  kvs.foldl (fun m v => <[v.key := epOf v.value]> m) ∅

theorem epMap_snoc (kvs : List EtcdKv) (v : EtcdKv) :
    epMap (kvs ++ [v]) = <[v.key := epOf v.value]> (epMap kvs) := by
  simp [epMap]

end maps

/-! ## The manager's get -/

/-- `clientv3.WithPrefix(), clientv3.WithSerializable()`. -/
abbrev epGetOps : List (OpFull → OpFull) := [withPrefixM, withSerializableM]

theorem epDir_ne (target : GoString) : epDir target ≠ [] := by simp [epDir]

theorem epGet_ok (target : GoString) :
    ¬ opGetPanics epGetOps ∧ (opGetModel (epDir target) epGetOps).t = W64 1 := by
  constructor
  · simp [opGetPanics, opFold, withPrefixM, withSerializableM, OpFull.newOp, OpModel.zero]
  · simp [opGetModel, opFold, withPrefixM, withSerializableM, OpFull.getInit, OpFull.newOp]

/-- The get is serializable, at the current revision, unsorted. -/
theorem epGet_base (target : GoString) :
    (opGetModel (epDir target) epGetOps).base.serializable = true ∧
      (opGetModel (epDir target) epGetOps).base.rev = W64 0 ∧
      (opGetModel (epDir target) epGetOps).base.sortSet = false := by
  simp [opGetModel, opFold, withPrefixM, withSerializableM, OpFull.getInit, OpFull.newOp, OpModel.zero]

theorem epGet_wire (target : GoString) :
    rangeWireOf (opGetModel (epDir target) epGetOps) =
      txn.rangeOpOf (epDir target) (prefixRangeEnd (epDir target)) (W64 0) (W64 0) (W32 0) (W32 0) true
        false false (W64 0) (W64 0) (W64 0) (W64 0) := by
  simp [rangeWireOf, opGetModel, opFold, withPrefixM, withSerializableM, OpFull.getInit, OpFull.newOp,
    OpModel.zero, sortOrderWire, sortTargetWire]

theorem inRange_dir (target k : GoString) :
    inRange (epDir target) (prefixRangeEnd (epDir target)) k = decide (epDir target <+: k) := by
  have := concurrency.inRange_prefix (epDir target) k (epDir_ne target)
  by_cases hv : epDir target <+: k
  · rw [this.2 hv]; simp [hv]
  · have h : inRange (epDir target) (prefixRangeEnd (epDir target)) k = false := by
      cases h' : inRange (epDir target) (prefixRangeEnd (epDir target)) k
      · rfl
      · exact absurd (this.1 h') hv
    rw [h]; simp [hv]

/-- **The manager's get selects the service's key-values.** -/
theorem epGet_kvs (target : GoString) (s kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (rangeWireOf (opGetModel (epDir target) epGetOps)) s kvs more) :
    kvs = epKvs target s := by
  rw [epGet_wire] at h
  obtain ⟨L, hsort, hmore, hkvs⟩ := h
  generalize ho : txn.rangeOpOf (epDir target) (prefixRangeEnd (epDir target)) (W64 0) (W64 0) (W32 0)
    (W32 0) true false false (W64 0) (W64 0) (W64 0) (W64 0) = o at *
  have hpre : txn.srvPre o s = epKvs target s := by
    have hr : txn.kvRead false = id := by funext v; simp [txn.kvRead]
    subst ho
    unfold txn.srvPre epKvs
    simp [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.hasRevFilters, mvcc.limitOf, mvcc.takeLimit, txn.fastKeysOnly,
      rangeIn, hr]
    apply List.filter_congr
    intro v _
    rw [inRange_dir]
    simp [kvFilterOk]
  have hord : o.effSortOrder = W64 0 := by subst ho; simp [OpFull.effSortOrder]
  have hL : L = txn.srvPre o s := by
    obtain ⟨-, -, -, h4⟩ := hsort
    exact h4 (by rw [hord]; decide) (by rw [hord]; decide)
  have hm : txn.srvMore o L = false := by subst ho; simp [txn.srvMore]
  have hid : txn.respKv o = id := by subst ho; funext v; simp [txn.respKv]
  rw [hkvs]
  unfold txn.srvTrunc
  rw [hm, hL, hpre, hid]
  simp

/-- The get's request fits a message. -/
def epSizeOk (target : GoString) : Prop := opSizeOk (opGetModel (epDir target) epGetOps)

/-! ## The watch -/

section watch
variable [GooseExts]

/-- `clientv3.WithRev(rev), clientv3.WithPrefix()`. -/
abbrev epWatchOps (rev : w64) : List (OpFull → OpFull) := [withRevM rev, withPrefixM]

/-- **The service's events** of a state at the revisions `[lo, hi)`, in order. -/
def epEvs (target : GoString) (σ : KVState) (lo hi : Nat) : List mvcc.EvM :=
  (((List.range' lo (hi - lo)).map σ.revEvents).flatten).filter fun ev => decide (epDir target <+: ev.kv.key)

/-- An update the watch channel reports: a removal or a registration of `key`, at `addr`. -/
structure EpUp where
  del : Bool
  key : GoString
  addr : GoString

/-- The event `ev` as an update. -/
def epUpOf (ev : mvcc.EvM) : EpUp :=
  if ev.del then ⟨true, ev.kv.key, []⟩ else ⟨false, ev.kv.key, addrOf ev.kv.value⟩

/-- The key-value `v` as an update: its registration. -/
def epUpKv (v : EtcdKv) : EpUp := ⟨false, v.key, addrOf v.value⟩

/-- `&Update{Op, Key, Endpoint{Addr}}`. -/
def EpUp.val (u : EpUp) : endpoints.Update :=
  { Op' := if u.del then W8 1 else W8 0, Key' := u.key, Endpoint' := { Addr' := u.addr, Metadata' := GoInterface.nil } }

/-- **A state whose keys hold registrations only** under the service's directory, now and in its past: each value
`json.Unmarshal` takes back. -/
def epPast (target : GoString) (σ : KVState) : Prop :=
  epOk target σ.kvs ∧ ∀ ev ∈ epEvs target σ 1 (σ.rev + 1), ev.del = false → epDec ev.kv.value

theorem epWatch_ok (target : GoString) (rev : w64) :
    (opWatchModel (epDir target) (epWatchOps rev)).isRangeWatchP rev = true ∧
      ¬ opWatchPanics (epDir target) (epWatchOps rev) := by
  constructor
  · simp [OpFull.isRangeWatchP, opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp]
  · simp [opWatchPanics, OpFull.watchPanics, opWatchModel, opFold, withPrefixM, withRevM,
      OpFull.getInit, OpFull.newOp, OpModel.zero]

/-- The watch's events are the service's. -/
theorem epWatch_events (target : GoString) (rev : w64) (σ : KVState) (lo hi : Nat) :
    σ.rangeEvents (opWatchModel (epDir target) (epWatchOps rev)).watchNorm lo hi = epEvs target σ lo hi := by
  have hk : (opWatchModel (epDir target) (epWatchOps rev)).key = epDir target := by
    simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp]
  rw [OpFull.watchNorm_of_ne _ (by rw [hk]; exact epDir_ne target)]
  unfold KVState.rangeEvents epEvs
  apply List.filter_congr
  intro ev _
  rw [hk, evKept_noFilter _ (by simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp,
      OpModel.zero]) (by simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp,
      OpModel.zero]), Bool.and_true]
  rw [show (opWatchModel (epDir target) (epWatchOps rev)).base.rangeEnd = prefixRangeEnd (epDir target) by
    simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp]]
  exact inRange_dir target _

theorem epEvs_append (target : GoString) (σ : KVState) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    epEvs target σ a c = epEvs target σ a b ++ epEvs target σ b c := by
  unfold epEvs
  rw [← List.filter_append, ← List.flatten_append, ← List.map_append]
  congr 3
  have := List.range'_append_1 (s := a) (m := b - a) (n := c - b)
  rw [show a + (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at this
  exact this.symm

theorem epEvs_mem_sub (target : GoString) (σ : KVState) {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    {ev : mvcc.EvM} (h : ev ∈ epEvs target σ lo hi) : ev ∈ epEvs target σ lo' hi' := by
  unfold epEvs at h ⊢
  rw [List.mem_filter] at h ⊢
  refine ⟨?_, h.2⟩
  obtain ⟨l, hl, hev⟩ := List.mem_flatten.mp h.1
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, ?_, rfl⟩, hev⟩
  rw [List.mem_range'_1] at hr ⊢
  omega

/-- **Two states of one log agree on the events they both have.** -/
theorem epEvs_logs (target : GoString) {l1 l2 : mvcc.Log} (lt1 lt2 : LeaseTable) (h : l1 <+: l2 ∨ l2 <+: l1)
    {lo hi : Nat} (h0 : 0 < lo) (h1 : hi ≤ l1.length) (h2 : hi ≤ l2.length) :
    epEvs target (kvStateOf l1 lt1) lo hi = epEvs target (kvStateOf l2 lt2) lo hi := by
  have key : ∀ {a b : mvcc.Log} (la lb : LeaseTable), a <+: b → hi ≤ a.length →
      epEvs target (kvStateOf a la) lo hi = epEvs target (kvStateOf b lb) lo hi := by
    intro a b la lb hp ha
    rw [← epWatch_events target (W64 1), ← epWatch_events target (W64 1),
      rangeEvents_kvStateOf a _ lo hi h0 ha,
      rangeEvents_kvStateOf b _ lo hi h0 (Nat.le_trans ha hp.length_le), rangeLogEvents_prefix hp _ ha]
  rcases h with h | h
  · exact key lt1 lt2 h h1
  · exact (key lt2 lt1 h h2).symm

end watch

end naming
end EtcdGrove
end Perennial
