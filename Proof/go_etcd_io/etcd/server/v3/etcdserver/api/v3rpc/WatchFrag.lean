/-
**A watch response cut into fragments** (2026-12-21, `sendFragments`; SpecPlan's `fragmentsOf`/`fragPrefix`,
`SpecPlan/Spec/.../v3rpc/ApiWatch.lean`, over the real tree's `WatchRespM`): how `sendFragments` sends a response
(`fragmentsOf`, `fragPrefix`, pure), the response literal it is given (`watchRespLit`, owned: the premise of the reply
model's producer law W1, `pbWatchResponse_send_intro`), and the pure lemmas its proof uses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchIface
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchIfaceU
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseOwnV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The cut (pure) -/

/-- **`ms` is how `sendFragments` sends `m`** (I-W: the watch replies a client reassembles): `m` whole, or
fragments carrying its events in order, each with at least one, each `m` but for its events and `Fragment`, set on
all but the last. -/
def fragmentsOf (m : WatchRespM) (ms : List WatchRespM) : Prop :=
  ms = [m] ∨
  (ms ≠ [] ∧ (ms.map (·.evs)).flatten = m.evs ∧
    ∀ (i : Nat) (f : WatchRespM), ms[i]? = some f →
      f.evs ≠ [] ∧ f = { m with evs := f.evs, fragment := decide (i + 1 < ms.length) })

/-- **`ms` is a prefix of a way `sendFragments` sends `m`** (I-W). -/
def fragPrefix (m : WatchRespM) (ms : List WatchRespM) : Prop :=
  ∃ rest, fragmentsOf m (ms ++ rest)

/-- The fragment of `m` carrying the events `evs`, `Fragment` set to `more` (I-W). -/
def fragOf (m : WatchRespM) (evs : List mvcc.EvM) (more : Bool) : WatchRespM :=
  { m with evs := evs, fragment := more }

/-- **The fragments `sendFragments` has sent of `m`, its first `idx` events** (I-W; its loop's invariant): their
events are `m`'s first `idx`, each fragment has some and is `m` with `Fragment` set. -/
def fragsOk (m : WatchRespM) (ms : List WatchRespM) (idx : Nat) : Prop :=
  (ms.map (·.evs)).flatten = m.evs.take idx ∧
  ∀ f ∈ ms, f.evs ≠ [] ∧ f = { m with evs := f.evs, fragment := true }

theorem fragsOk_nil (m : WatchRespM) : fragsOk m [] 0 := ⟨by simp, by simp⟩

/-- `m` sent whole. -/
theorem fragmentsOf_whole (m : WatchRespM) : fragmentsOf m [m] := Or.inl rfl

theorem fragPrefix_whole (m : WatchRespM) : fragPrefix m ([] ++ [m]) := ⟨[], Or.inl rfl⟩

/-- After the fragments of the first `idx` events, the rest of `m`'s events as the last fragment. -/
theorem fragsOk_close (m : WatchRespM) (ms : List WatchRespM) (idx : Nat) (h : fragsOk m ms idx)
    (hi : idx < m.evs.length) : fragmentsOf m (ms ++ [fragOf m (m.evs.drop idx) false]) := by
  right
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.map_append, List.flatten_append, h.1, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, fragOf, List.take_append_drop]
  · intro i f hf
    by_cases hi' : i < ms.length
    · rw [List.getElem?_append_left hi'] at hf
      obtain ⟨hne, hfe⟩ := h.2 f (List.mem_of_getElem? hf)
      have hd : decide (i + 1 < (ms ++ [fragOf m (m.evs.drop idx) false]).length) = true := by
        simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]; omega
      refine ⟨hne, ?_⟩
      rw [hd]; exact hfe
    · rw [List.getElem?_append_right (by omega)] at hf
      have hi2 : i - ms.length = 0 := by
        cases hk : i - ms.length with
        | zero => rfl
        | succ k => rw [hk] at hf; simp at hf
      rw [hi2] at hf
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      have hd : decide (i + 1 < (ms ++ [fragOf m (m.evs.drop idx) false]).length) = false := by
        simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_false_iff_not]; omega
      rw [hd]
      refine ⟨?_, rfl⟩
      simp only [fragOf, ne_eq, List.drop_eq_nil_iff]; omega

/-- One more fragment, of the events `idx` to `x`, more to come. -/
theorem fragsOk_step (m : WatchRespM) (ms : List WatchRespM) (idx x : Nat) (h : fragsOk m ms idx)
    (hx : idx < x) (hxn : x ≤ m.evs.length) :
    fragsOk m (ms ++ [fragOf m ((m.evs.drop idx).take (x - idx)) true]) x := by
  refine ⟨?_, ?_⟩
  · simp only [List.map_append, List.flatten_append, h.1, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, fragOf]
    rw [← List.take_add]
    congr 1; omega
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact h.2 f hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      refine ⟨?_, rfl⟩
      simp only [fragOf, ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff]; omega

/-- **The fragment `sendFragments` sends next is a prefix of a cut of `m`**: of the events `idx` to `x`, the last
one iff `x` is the end. -/
theorem fragsOk_prefix (m : WatchRespM) (ms : List WatchRespM) (idx x : Nat) (h : fragsOk m ms idx)
    (hx : idx < x) (hxn : x ≤ m.evs.length) :
    fragPrefix m (ms ++ [fragOf m ((m.evs.drop idx).take (x - idx)) (decide (x < m.evs.length))]) := by
  by_cases hl : x < m.evs.length
  · refine ⟨[fragOf m (m.evs.drop x) false], ?_⟩
    have := fragsOk_close m _ x (fragsOk_step m ms idx x h hx hxn) hl
    simp only [hl, decide_true]
    exact this
  · refine ⟨[], ?_⟩
    have hxe : x = m.evs.length := by omega
    have := fragsOk_close m ms idx h (by omega)
    simp only [hl, decide_false, List.append_nil]
    rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
    exact this

/-- The last fragment sent (`Fragment` unset) completes the cut. -/
theorem fragsOk_last (m : WatchRespM) (ms : List WatchRespM) (idx : Nat) (h : fragsOk m ms idx)
    (hx : idx < m.evs.length) :
    fragmentsOf m (ms ++ [fragOf m ((m.evs.drop idx).take (m.evs.length - idx)) false]) := by
  rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
  exact fragsOk_close m ms idx h hx

/-! ## The response literal -/

section res
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A watch response literal at `l` holding `m`, owned** (I-W: what the send loop builds before it sends or
fragments it): the struct at `1`, its header frozen at a content reading as `m`'s with no unknown fields, its events'
slice at some fraction holding mvcc's events `m.evs`, no unknown fields: the premise of the reply model's producer law
(`watchRespLit_send`, by W1 `pbWatchResponse_send_intro`). -/
def watchRespLit (l : Loc) (m : WatchRespM) : IProp GF :=
  iprop(∃ (v : etcdserverpb.WatchResponse) (hc : EtcdPb.HdrC) (ps : List Loc) (ds : DFrac),
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ∗ v.Events' ↦*{ds} ps ∗
    ([∗list] x ∈ ps.zip m.evs, mvcc.evIs x.1 x.2) ∗
    ⌜v.unknownFields' = slice.nil ∧ watchHdrToM hc = m.hdr ∧ hc.uf = [] ∧ v.WatchId' = m.watchId ∧
      v.Created' = m.created ∧ v.Canceled' = m.canceled ∧ v.CompactRevision' = m.compactRev ∧
      v.CancelReason' = m.cancelReason ∧ v.Fragment' = m.fragment ∧ ps.length = m.evs.length⌝)

open Iris.ProofMode in
/-- **A literal is the reply model's message** (W1). -/
theorem watchRespLit_send (l : Loc) (m : WatchRespM) :
    watchRespLit (GF := GF) l m ⊢ |={⊤}=> (pbWatchResponse (GF := GF)).send l m := by
  unfold watchRespLit
  iintro ⟨%v, %hc, %ps, %ds, Hl, Hh, Hs, Hevs, %Hp⟩
  obtain ⟨hu, hh, hhu, h1, h2, h3, h4, h5, h6, hlen⟩ := Hp
  iapply (pbWatchResponse_send_intro l v hc ps ds m hu hh hhu h1 h2 h3 h4 h5 h6 hlen)
  iframe Hl Hh Hs Hevs

open Iris.ProofMode in
/-- A run of a reply's events (`sendFragments`' fragments share `wr`'s event pointers). -/
theorem evIs_zip_sub (ps : List Loc) (evs : List mvcc.EvM) (k j : Nat) :
    ([∗list] x ∈ ps.zip evs, mvcc.evIs (GF := GF) x.1 x.2) ⊢
      [∗list] x ∈ ((ps.drop k).take j).zip ((evs.drop k).take j), mvcc.evIs x.1 x.2 := by
  have he : ((ps.drop k).take j).zip ((evs.drop k).take j) = ((ps.zip evs).drop k).take j := by
    simp only [List.zip, List.take_zipWith, List.drop_zipWith]
  rw [he]
  iintro H
  icases (BigSepL.bigSepL_take_drop (n := k)).1 $$ H with ⟨-, H⟩
  icases (BigSepL.bigSepL_take_drop (n := j)).1 $$ H with ⟨H, -⟩
  iexact H

/-- The protobuf content of a literal holding `m` with the header `hc` (no unknown fields). -/
def watchRespCOfLit (m : WatchRespM) (hc : EtcdPb.HdrC) : EtcdPb.WatchRespC :=
  ⟨some hc, m.watchId, m.created, m.canceled, m.compactRev, m.cancelReason, m.fragment,
    m.evs.map mvcc.evCOf, []⟩

end res

end v3rpc
end EtcdGrove
end Perennial
