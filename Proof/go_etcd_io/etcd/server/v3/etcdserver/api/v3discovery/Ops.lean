/-
**The requests of `v3discovery`** (pure): the gets of the size key and of the registrations, the put, the watch.
Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Reg
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutexLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

/-! ## The size -/

theorem sizeGet_ok (k : GoString) : ¬ opGetPanics [] ∧ (opGetModel k []).t = W64 1 ∧
    rangeWireOf (opGetModel k []) = getKeyOp k ∧ (opGetModel k []).base.sortSet = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [opGetPanics, opFold, OpFull.newOp, OpModel.zero]
  · simp [opGetModel, opFold, OpFull.getInit, OpFull.newOp]
  · simp [rangeWireOf, opGetModel, opFold, OpFull.getInit, OpFull.newOp, OpModel.zero, sortOrderWire, sortTargetWire]
    rfl
  · simp [opGetModel, opFold, OpFull.getInit, OpFull.newOp, OpModel.zero]

theorem sizeGet_size (k : GoString) (h : k.length ≤ 2 ^ 28) : opSizeOk (opGetModel k []) :=
  opSizeOk_opGetModel (K := 2 ^ 28) (E := 0) (V := 0) (optsKeep_nil _ _ _) h (by decide)

/-! ## The registrations -/

theorem memsGet_ok (P : GoString) (hP : P ≠ []) : ¬ opGetPanics [withPrefixM] ∧
    (opGetModel P [withPrefixM]).t = W64 1 ∧ (opGetModel P [withPrefixM]).base.sortSet = false ∧
    rangeWireOf (opGetModel P [withPrefixM]) =
      txn.rangeOpOf P (prefixRangeEnd P) (W64 0) (W64 0) (W32 0) (W32 0) false false false (W64 0) (W64 0) (W64 0)
        (W64 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [opGetPanics, opFold, withPrefixM, OpFull.newOp, OpModel.zero]
  · simp [opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, hP]
  · simp [opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero, hP]
  · simp [rangeWireOf, opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero, sortOrderWire,
      sortTargetWire, hP]

theorem memsGet_size (P : GoString) (h : P.length ≤ 2 ^ 28) : opSizeOk (opGetModel P [withPrefixM]) :=
  opSizeOk_opGetModel (K := 2 ^ 28) (E := 2 ^ 28) (V := 0)
    (optsKeep_cons (withPrefixM_keep (by decide) (Nat.le_refl _)) (optsKeep_nil _ _ _)) h (by decide)

theorem inRange_pfx (P k : GoString) (hP : P ≠ []) : inRange P (prefixRangeEnd P) k = decide (P <+: k) := by
  have := concurrency.inRange_prefix P k hP
  by_cases hv : P <+: k
  · rw [this.2 hv]; simp [hv]
  · have h : inRange P (prefixRangeEnd P) k = false := by
      cases h' : inRange P (prefixRangeEnd P) k
      · rfl
      · exact absurd (this.1 h') hv
    rw [h]; simp [hv]

/-- The get selects the keys with the prefix. -/
theorem memsGet_kvs (P : GoString) (hP : P ≠ []) (s kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (rangeWireOf (opGetModel P [withPrefixM])) s kvs more) :
    kvs = s.filter fun v => decide (P <+: v.key) := by
  rw [(memsGet_ok P hP).2.2.2] at h
  obtain ⟨L, hsort, hmore, hkvs⟩ := h
  generalize ho : txn.rangeOpOf P (prefixRangeEnd P) (W64 0) (W64 0) (W32 0)
    (W32 0) false false false (W64 0) (W64 0) (W64 0) (W64 0) = o at *
  have hpre : txn.srvPre o s = s.filter fun v => decide (P <+: v.key) := by
    have hr : txn.kvRead false = id := by funext v; simp [txn.kvRead]
    subst ho
    unfold txn.srvPre
    simp [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.hasRevFilters, mvcc.limitOf, mvcc.takeLimit, txn.fastKeysOnly,
      rangeIn, hr]
    apply List.filter_congr
    intro v _
    rw [inRange_pfx P _ hP]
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

/-! ## The put -/

theorem regPut_ok (k v : GoString) : ¬ (opPutModel k v []).putPanics ∧ (opPutModel k v []).t = W64 2 ∧
    putWireOf (opPutModel k v []) = putKeyOp k v := by
  refine ⟨?_, rfl, rfl⟩
  unfold opPutModel OpFull.putPanics opFold OpFull.putInit OpFull.newOp OpModel.zero
  simp

theorem regPut_size (k v : GoString) (hk : k.length ≤ 2 ^ 28) (hv : v.length ≤ 2 ^ 28) :
    opSizeOk (opPutModel k v []) :=
  opSizeOk_opPutModel (K := 2 ^ 28) (E := 0) (V := 2 ^ 28) (optsKeep_nil _ _ _) hk hv (by decide)

/-! ## The watch -/

theorem memsWatch_ok (P : GoString) (hP : P ≠ []) (rev : w64) :
    (opWatchModel P [withPrefixM, withRevM rev]).isRangeWatchP rev = true ∧
      ¬ opWatchPanics P [withPrefixM, withRevM rev] := by
  constructor
  · simp [OpFull.isRangeWatchP, opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp, hP]
  · simp [opWatchPanics, OpFull.watchPanics, opWatchModel, opFold, withPrefixM, withRevM,
      OpFull.getInit, OpFull.newOp, OpModel.zero, hP]

theorem memsWatch_size (P : GoString) (rev : w64) (h : P.length ≤ 2 ^ 28) :
    watchSizeOk (opWatchModel P [withPrefixM, withRevM rev]) :=
  watchSizeOk_opWatchModel (K := 2 ^ 28) (E := 2 ^ 28) (V := 0)
    (optsKeep_cons (withPrefixM_keep (by decide) (Nat.le_refl _)) (optsKeep_cons (withRevM_keep rev)
      (optsKeep_nil _ _ _))) h (by decide)

section
variable [GooseExts]

theorem memberPfx_ne (tok : GoString) : memberPfx tok ≠ [] := by
  have h := memberPfx_len tok
  intro he; rw [he] at h; simp at h

/-- The watch's events are the registrations'. -/
theorem memsWatch_events (tok : GoString) (rev : w64) (σ : KVState) (lo hi : Nat) :
    σ.rangeEvents (opWatchModel (memberPfx tok) [withPrefixM, withRevM rev]).watchNorm lo hi = regEvs tok σ lo hi := by
  have hP := memberPfx_ne tok
  have hk : (opWatchModel (memberPfx tok) [withPrefixM, withRevM rev]).key = memberPfx tok := by
    simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp, hP]
  rw [OpFull.watchNorm_of_ne _ (by rw [hk]; exact hP)]
  unfold KVState.rangeEvents regEvs
  apply List.filter_congr
  intro ev _
  rw [hk, evKept_noFilter _ (by simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp,
      OpModel.zero, hP]) (by simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp,
      OpModel.zero, hP]), Bool.and_true]
  rw [show (opWatchModel (memberPfx tok) [withPrefixM, withRevM rev]).base.rangeEnd = prefixRangeEnd (memberPfx tok) by
    simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp, hP]]
  exact inRange_pfx _ _ hP

end

end v3discovery
end EtcdGrove
end Perennial
