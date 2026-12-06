/-
**Bounds on the encoded size of etcd's watch replies** (#81, the Watch reply bound's step W1, 2026-12-06; plan
`grpc/s14w/WATCH-PLAN.md` §2.1). Lean-first (no Rocq counterpart). Pure: no trust, no spec.

Over pb37's size functions (`eventSize`, `PbEventWire.lean`; `watchRespSize`, `eventRecSize`,
`PbWatchResponseWire.lean`), as `ReplySize.lean`'s KV bounds: an `Event` with no unknown fields whose key-value and
previous key-value are within (`km`, `vm`) is at most `eventRecMax km vm` as a record (`eventRecSize_le`); a
`WatchResponse` with no unknown fields (its own, its header's) whose cancel reason is at most `cancelReasonMax`
bytes is at most `watchRespFixedMax` plus its events' count times `eventRecMax km vm` (`watchRespSize_le`).

The constants, checked against the wire definitions: an `Event`'s type is an `int32` enum written sign-extended
(`varSize (W64 (sint.Z type))`, at most 11 bytes: a one-byte tag and a varint of at most 10), its two key-values
optional message fields (`optLenSize`, each at most `kvRecMax km vm`). A `WatchResponse`'s fields but its events:
the header's record (`hdrRecMax`, 57), `watch_id` and `compact_revision` (`int64` varints, at most 11 each), three
`bool`s (`created`, `canceled`, `fragment`, 2 each when set), `cancel_reason` (a `string`: a one-byte tag, its
length's varint, one byte at most 127, and its bytes): 57 + 11 + 2 + 2 + 11 + (2 + 127) + 2 = 214. Every field
number (at most 11) has a one-byte tag. The workload-level bound (`watchReplyMax`) is step W4's; these lemmas name
no workload.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The bounds -/

/-- **The longest cancel reason the bound admits**: the server's literal error texts are under 64 bytes; at most
127, the length's varint is one byte. -/
@[word_unfold] def cancelReasonMax : Nat := 127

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
