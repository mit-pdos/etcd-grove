/-
**Bounds on the encoded size of etcd's watch replies** (#81, the Watch reply bound's step W1, 2026-12-06; plan
`grpc/s14w/WATCH-PLAN.md` §2.1). Lean-first (no Rocq counterpart). Pure: no trust, no spec.

Over pb37's size functions (`eventSize`, `PbEventWire.lean`; `watchRespSize`, `eventRecSize`,
`PbWatchResponseWire.lean`), as `ReplySize.lean`'s KV bounds: an `Event` with no unknown fields whose key-value and
previous key-value are within (`km`, `vm`) is at most `eventRecMax km vm` as a record (`eventRecSize_le`); a
`WatchResponse` with no unknown fields (its own, its header's) whose cancel reason is at most `cancelReasonMax`
bytes (`CancelReasonMax.lean`) is at most `watchRespFixedMax` plus its events' count times `eventRecMax km vm` (`watchRespSize_le`).

The constants, checked against the wire definitions: an `Event`'s type is an `int32` enum written sign-extended
(`varSize (W64 (sint.Z type))`, at most 11 bytes: a one-byte tag and a varint of at most 10), its two key-values
optional message fields (`optLenSize`, each at most `kvRecMax km vm`). A `WatchResponse`'s fields but its events:
the header's record (`hdrRecMax`, 57), `watch_id` and `compact_revision` (`int64` varints, at most 11 each), three
`bool`s (`created`, `canceled`, `fragment`, 2 each when set), `cancel_reason` (a `string`: a one-byte tag, its
length's varint, one byte at most 127, and its bytes): 57 + 11 + 2 + 2 + 11 + (2 + 127) + 2 = 214. Every field
number (at most 11) has a one-byte tag. The workload-level bound (`watchReplyMax`) is step W4's; these lemmas name
no workload.

**Values counted apart** (#81, option (B), step B1, 2026-12-06; plan `grpc/s14p/B-PLAN.md` §4): an event's record is
at most `eventRecMax km vm - 2 * vm` plus its key-value's and its previous key-value's values (`optValLen`), every
varint at the bound's width (`eventRecSize_le_vals`); a reply, at most `watchRespFixedMax`, its events' count times
that fixed part, and its events' values and previous values (`watchRespSize_le_vals`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CancelReasonMax

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The bounds -/

/-- **An `Event` record's bound** at keys of at most `km` bytes and values of at most `vm`: its type (at most 11),
its key-value and its previous one (each at most `kvRecMax km vm`), as a record. -/
def eventRecMax (km vm : Nat) : Nat := msgLen (11 + 2 * kvRecMax km vm)

/-- **A `WatchResponse`'s fields but its events, at most**: header 57, watch id 11, created 2, canceled 2, compact
revision 11, cancel reason at most `2 + cancelReasonMax`, fragment 2 (214). -/
@[word_unfold] def watchRespFixedMax : Nat := hdrRecMax + 11 + 2 + 2 + 11 + (2 + cancelReasonMax) + 2

theorem watchRespFixedMax_eq : watchRespFixedMax = 214 := rfl

/-- **An event within (`km`, `vm`)**: no unknown fields, its key-value and its previous one within them. -/
def eventIn (km vm : Nat) (e : EventC) : Prop :=
  e.uf = [] ∧ (∀ k, e.kv = some k → kvIn km vm k) ∧ (∀ k, e.prevKv = some k → kvIn km vm k)

/-! ## Events -/

/-- **An event within (`km`, `vm`)** is at most `11 + 2 * kvRecMax km vm`. -/
theorem eventSize_le {km vm : Nat} (e : EventC) (h : eventIn km vm e) : eventSize e ≤ 11 + 2 * kvRecMax km vm := by
  obtain ⟨hu, hk, hp⟩ := h
  have h1 := varSize_le (W64 (sint.Z e.type))
  have h2 := optKvSize_le e.kv hk
  have h3 := optKvSize_le e.prevKv hp
  unfold eventSize; rw [hu, List.length_nil]; omega

/-- **An event's record** within (`km`, `vm`) is at most `eventRecMax km vm`. -/
theorem eventRecSize_le {km vm : Nat} (e : EventC) (h : eventIn km vm e) : eventRecSize e ≤ eventRecMax km vm := by
  have := msgLen_mono (eventSize_le e h)
  unfold eventRecSize eventRecMax; unfold msgLen at this ⊢; omega

/-- **A repeated `Event` field** within (`km`, `vm`): at most the count times `eventRecMax km vm`. -/
theorem eventRepSize_le {km vm : Nat} (es : List EventC) (h : ∀ e ∈ es, eventIn km vm e) :
    eventRepSize es ≤ es.length * eventRecMax km vm := by
  induction es with
  | nil => simp [eventRepSize]
  | cons e es ih =>
    have h1 := eventRecSize_le e (h e (List.mem_cons_self ..))
    have h2 := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [eventRepSize, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-! ## Values counted apart -/

/-- The length of an optional key-value's value (`0` if none). -/
def optValLen (o : Option KvC) : Nat := (o.map fun k => k.value.length).getD 0

theorem optValLen_le {km vm : Nat} (o : Option KvC) (h : ∀ k, o = some k → kvIn km vm k) : optValLen o ≤ vm := by
  cases o with
  | none => simp [optValLen]
  | some k => simp only [optValLen, Option.map_some, Option.getD_some]; exact (h k rfl).2.1

theorem le_kvRecMax (km vm : Nat) : vm ≤ kvRecMax km vm := by
  unfold kvRecMax kvSizeMax msgLen; omega

/-- **An optional key-value within (`km`, `vm`)**: at most `kvRecMax km vm` with its value counted at `vm`, less
`vm`, plus its value. -/
theorem optKvSize_le_val {km vm : Nat} (o : Option KvC) (h : ∀ k, o = some k → kvIn km vm k) :
    optLenSize (o.map kvSize) + vm ≤ kvRecMax km vm + optValLen o := by
  cases o with
  | none =>
    have := le_kvRecMax km vm
    simp only [Option.map_none, optLenSize, optValLen, Option.getD_none]
    omega
  | some k =>
    obtain ⟨hk, hv, hu⟩ := h k rfl
    have h1 := lenSize_le_of k.key hk
    have h2 := lenSize_le k.value
    have h3 := varintSize_mono vm k.value.length hv
    have := varSize_le k.createRevision; have := varSize_le k.modRevision
    have := varSize_le k.version; have := varSize_le k.lease
    have hs : kvSize k + vm ≤ kvSizeMax km vm + k.value.length := by
      unfold kvSize kvSizeMax; rw [hu, List.length_nil]; omega
    have h4 := varintSize_mono (kvSizeMax km vm) (kvSize k) (by omega)
    simp only [Option.map_some, optLenSize, optValLen, Option.getD_some]
    unfold kvRecMax msgLen
    omega

theorem two_vm_le_eventRecMax (km vm : Nat) : 2 * vm ≤ eventRecMax km vm := by
  have := le_kvRecMax km vm
  unfold eventRecMax msgLen; omega

/-- **An event's record within (`km`, `vm`), its values counted apart**: at most `eventRecMax km vm - 2 * vm` plus
its key-value's and previous key-value's values. -/
theorem eventRecSize_le_vals {km vm : Nat} (e : EventC) (h : eventIn km vm e) :
    eventRecSize e ≤ (eventRecMax km vm - 2 * vm) + optValLen e.kv + optValLen e.prevKv := by
  obtain ⟨hu, hk, hp⟩ := h
  have h1 := varSize_le (W64 (sint.Z e.type))
  have h2 := optKvSize_le_val e.kv hk
  have h3 := optKvSize_le_val e.prevKv hp
  have hv1 := optValLen_le e.kv hk
  have hv2 := optValLen_le e.prevKv hp
  have hes : eventSize e + 2 * vm ≤ 11 + 2 * kvRecMax km vm + optValLen e.kv + optValLen e.prevKv := by
    unfold eventSize; rw [hu, List.length_nil]; omega
  have h4 := varintSize_mono (11 + 2 * kvRecMax km vm) (eventSize e) (by omega)
  have h5 := two_vm_le_eventRecMax km vm
  unfold eventRecMax msgLen at h5
  unfold eventRecSize eventRecMax msgLen
  omega

/-- **A repeated `Event` field within (`km`, `vm`), its values counted apart.** -/
theorem eventRepSize_le_vals {km vm : Nat} (es : List EventC) (h : ∀ e ∈ es, eventIn km vm e) :
    eventRepSize es ≤ es.length * (eventRecMax km vm - 2 * vm) + (es.map fun e => optValLen e.kv).sum +
      (es.map fun e => optValLen e.prevKv).sum := by
  induction es with
  | nil => simp [eventRepSize]
  | cons e es ih =>
    have h1 := eventRecSize_le_vals e (h e (List.mem_cons_self ..))
    have h2 := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [eventRepSize, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-! ## The reply -/

/-- A cancel reason of at most `cancelReasonMax` bytes: its field's record is at most `2 + cancelReasonMax`. -/
theorem cancelReasonSize_le (s : List w8) (h : s.length ≤ cancelReasonMax) :
    EtcdPb.lenSize s ≤ 2 + cancelReasonMax := by
  have h1 := lenSize_le_of s h
  have h2 : varintSize cancelReasonMax ≤ 0 + 1 := varintSize_le_of_lt128 0 _ (by unfold cancelReasonMax; omega)
  omega

/-- **A `WatchResponse`** (no unknown fields in it and its header, its cancel reason at most `cancelReasonMax`
bytes, its events within (`km`, `vm`)): at most `watchRespFixedMax` and its events' count times
`eventRecMax km vm`. -/
theorem watchRespSize_le {km vm : Nat} (c : WatchRespC) (hu : c.uf = []) (hh : ∀ h, c.header = some h → h.uf = [])
    (hr : c.cancelReason.length ≤ cancelReasonMax) (he : ∀ e ∈ c.events, eventIn km vm e) :
    watchRespSize c ≤ watchRespFixedMax + c.events.length * eventRecMax km vm := by
  have h1 := optHdrSize_le c.header hh
  have h2 := varSize_le c.watchId
  have h3 := varSize_le c.compactRevision
  have h4 := cancelReasonSize_le c.cancelReason hr
  have h5 := eventRepSize_le c.events he
  have h6 : (if c.created then 2 else 0) ≤ 2 := by split <;> omega
  have h7 : (if c.canceled then 2 else 0) ≤ 2 := by split <;> omega
  have h8 : (if c.fragment then 2 else 0) ≤ 2 := by split <;> omega
  unfold watchRespSize watchRespFixedMax; rw [hu, List.length_nil]; omega

/-- **A `WatchResponse`, its events' values counted apart** (as `watchRespSize_le`). -/
theorem watchRespSize_le_vals {km vm : Nat} (c : WatchRespC) (hu : c.uf = []) (hh : ∀ h, c.header = some h → h.uf = [])
    (hr : c.cancelReason.length ≤ cancelReasonMax) (he : ∀ e ∈ c.events, eventIn km vm e) :
    watchRespSize c ≤ watchRespFixedMax + c.events.length * (eventRecMax km vm - 2 * vm) +
      (c.events.map fun e => optValLen e.kv).sum + (c.events.map fun e => optValLen e.prevKv).sum := by
  have h1 := optHdrSize_le c.header hh
  have h2 := varSize_le c.watchId
  have h3 := varSize_le c.compactRevision
  have h4 := cancelReasonSize_le c.cancelReason hr
  have h5 := eventRepSize_le_vals c.events he
  have h6 : (if c.created then 2 else 0) ≤ 2 := by split <;> omega
  have h7 : (if c.canceled then 2 else 0) ≤ 2 := by split <;> omega
  have h8 : (if c.fragment then 2 else 0) ≤ 2 := by split <;> omega
  unfold watchRespSize watchRespFixedMax; rw [hu, List.length_nil]; omega

/-- **A `WatchResponse` with no events** (a control response: created, canceled, progress, compacted): at most
`watchRespFixedMax`. -/
theorem watchRespSize_le_noEvents (c : WatchRespC) (hu : c.uf = []) (hh : ∀ h, c.header = some h → h.uf = [])
    (hr : c.cancelReason.length ≤ cancelReasonMax) (he : c.events = []) :
    watchRespSize c ≤ watchRespFixedMax := by
  have := watchRespSize_le (km := 0) (vm := 0) c hu hh hr (by rw [he]; intro e h; cases h)
  rw [he, List.length_nil, Nat.zero_mul, Nat.add_zero] at this
  exact this

end EtcdPb
end EtcdGrove
end Perennial
