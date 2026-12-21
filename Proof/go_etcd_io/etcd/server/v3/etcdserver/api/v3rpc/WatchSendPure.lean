/-
**The send loop's bookkeeping, pure** (the mvcc API migration, 2026-11-05: moved out of
`serverWatchStream__sendLoop.lean`, so that it is checked without the server): the liveness of the
ids after a response is sent (`idLive_snoc_*`, `idsLive_*`), a buffered index's id (`pend_id`), a
source not yet sent (`src_fresh`), and every received `-1` sent (`neg1_sent`, `createdAfter`'s
last conjunct). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchSendHist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

/-- An mvcc response sent leaves every id's liveness as it was. -/
theorem idLive_snoc_src (D : List WatchRespM) (m : WatchRespM)
    (h : m.src ≠ none) (X : w64) : idLive (D ++ [m]) X ↔ idLive D X := by
  unfold idLive
  simp [List.filter_append, h]

/-- A control response sent decides its own id's liveness. -/
theorem idLive_snoc_ctrl (D : List WatchRespM) (m : WatchRespM)
    (h : m.src = none) (X : w64) :
    idLive (D ++ [m]) X ↔
      (if m.watchId = X then (m.created && !m.canceled) = true else idLive D X) := by
  unfold idLive
  by_cases hx : m.watchId = X
  · simp [List.filter_append, h, hx]
  · simp [List.filter_append, h, hx]

/-- The announced ids after a created response for `X` is sent (`ids[X]` set): live. -/
theorem idsLive_created (D : List WatchRespM) (m : WatchRespM)
    (IM : GMap w64 Unit) (X : w64) (hsrc : m.src = none) (hX : m.watchId = X)
    (hL : ∀ Y, Y ≠ W64 (-1) → ((IM !! Y).isSome = true ↔ idLive D Y))
    (hok : X ≠ W64 (-1) → (m.created && !m.canceled) = true) :
    ∀ Y, Y ≠ W64 (-1) → (((<[X := ()]> IM) !! Y).isSome = true ↔ idLive (D ++ [m]) Y) := by
  intro Y hY
  rw [idLive_snoc_ctrl _ _ hsrc]
  by_cases h : Y = X
  · subst h; simp [GMap.lookup_insert, hX, hok hY]
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)]
    simp only [hX, Ne.symm h, ↓reduceIte]
    exact hL Y hY

/-- The announced ids after a canceled response for `X ≠ -1` is sent (`ids[X]` deleted). -/
theorem idsLive_canceled (D : List WatchRespM) (m : WatchRespM)
    (IM : GMap w64 Unit) (X : w64) (hsrc : m.src = none) (hX : m.watchId = X)
    (hc : m.canceled = true)
    (hL : ∀ Y, Y ≠ W64 (-1) → ((IM !! Y).isSome = true ↔ idLive D Y)) :
    ∀ Y, Y ≠ W64 (-1) →
      (((GMap.delete X IM) !! Y).isSome = true ↔ idLive (D ++ [m]) Y) := by
  intro Y hY
  rw [idLive_snoc_ctrl _ _ hsrc]
  by_cases h : Y = X
  · subst h; simp [GMap.lookup_delete, hX, hc]
  · rw [GMap.lookup_delete_ne _ (Ne.symm h)]
    simp only [hX, Ne.symm h, ↓reduceIte]
    exact hL Y hY

/-- The announced ids after a control response for `-1` is sent: as they were. -/
theorem idsLive_neg1 (D : List WatchRespM) (m : WatchRespM)
    (IM : GMap w64 Unit) (hsrc : m.src = none) (hX : m.watchId = W64 (-1))
    (hL : ∀ Y, Y ≠ W64 (-1) → ((IM !! Y).isSome = true ↔ idLive D Y)) :
    ∀ Y, Y ≠ W64 (-1) → ((IM !! Y).isSome = true ↔ idLive (D ++ [m]) Y) := by
  intro Y hY
  rw [idLive_snoc_ctrl _ _ hsrc]
  have : m.watchId ≠ Y := by rw [hX]; exact Ne.symm hY
  simp only [this, ↓reduceIte]
  exact hL Y hY

/-- The announced ids after an mvcc response is sent: as they were. -/
theorem idsLive_src (D : List WatchRespM) (m : WatchRespM)
    (IM : GMap w64 Unit) (hsrc : m.src ≠ none)
    (hL : ∀ Y, Y ≠ W64 (-1) → ((IM !! Y).isSome = true ↔ idLive D Y)) :
    ∀ Y, Y ≠ W64 (-1) → ((IM !! Y).isSome = true ↔ idLive (D ++ [m]) Y) := by
  intro Y hY
  rw [idLive_snoc_src _ _ hsrc]
  exact hL Y hY

/-- A pending index of `X` names a response of id `X`. -/
theorem pend_id {rcv : List mvcc.api.WResp} {S : List Nat} {pend : w64 → List Nat}
    {ids : w64 → Bool} {ex : Option w64} (hI : SendInv rcv S pend ids ex) {X : w64}
    {n : Nat} {t : List Nat} (hp : pend X = n :: t) {x : mvcc.api.WResp} (hx : rcv[n]? = some x) :
    x.id = X := by
  have hs := hI.split X
  have hm : n ∈ idxOf rcv X := by rw [hs, hp]; simp
  obtain ⟨-, hid⟩ := mem_idxOf hm
  obtain ⟨y, hy, hyX⟩ := idOf_eq_id hid
  rw [hx] at hy; cases hy; exact hyX

/-- **No response sent so far came from a received index not yet sent** (K1b). -/
theorem src_fresh {rcv : List mvcc.api.WResp} {S : List Nat} {D : List WatchRespM}
    (hD : SrcsOk rcv S D) (n : Nat) (hn : n ∉ S) :
    ∀ m' ∈ D, ∀ y, m'.src ≠ some (n, y) := by
  intro m' hm' y hs
  have h1 := hD.mem (List.mem_filterMap.2 ⟨m', hm', hs⟩)
  obtain ⟨i, hi, hix⟩ := List.mem_filterMap.1 h1
  cases h : rcv[i]? with
  | none => rw [h] at hix; cases hix
  | some x =>
    rw [h] at hix
    cases hix
    exact hn hi

/-- **Every received response of id `-1` was sent** (unit W-K): the send loop never buffers one
(`SendInv.noPend` at `-1`), so it is among the sent ones (`hD`), with its index. -/
theorem neg1_sent {rcv : List mvcc.api.WResp} {S : List Nat} {pend : w64 → List Nat}
    {ids : w64 → Bool} {D : List WatchRespM} (hI : SendInv rcv S pend ids none)
    (hD : SrcsOk rcv S D) :
    ∀ (n : Nat) (x : mvcc.api.WResp), rcv[n]? = some x → x.id = W64 (-1) →
      ∃ m' ∈ D, m'.srcDone = some (n, x) := by
  intro n x hnx hid
  have hn : n < rcv.length := (List.getElem?_eq_some_iff.1 hnx).1
  have hin : n ∈ idxOf rcv (W64 (-1)) := by
    unfold idxOf; rw [List.mem_filter]
    refine ⟨List.mem_range.2 hn, ?_⟩
    unfold idOf; simp [hnx, hid]
  have hp : pend (W64 (-1)) = [] := hI.noPend _ (Or.inr rfl) (by simp)
  rw [hI.split, hp, List.append_nil, List.mem_filter] at hin
  have hmem : (n, x) ∈ srcOf rcv S := by
    unfold srcOf
    exact List.mem_filterMap.2 ⟨n, hin.1, by simp [hnx]⟩
  rw [← hD.1] at hmem
  obtain ⟨m', hm', hsrc⟩ := List.mem_filterMap.1 hmem
  exact ⟨m', hm', hsrc⟩

/-- The responses sent after a receipt at its index (`n = rcv.length`), or a flushed one: a whole message. -/
theorem srcOf_send (rcv : List mvcc.api.WResp) (S : List Nat) (n : Nat) (x : mvcc.api.WResp)
    (hx : rcv[n]? = some x) (D : List WatchRespM) (m : WatchRespM) (hm : m.src = some (n, x))
    (hfr : m.fragment = false) (hD : SrcsOk rcv S D) :
    SrcsOk rcv (S ++ [n]) (D ++ [m]) := by
  have hd : m.srcDone = some (n, x) := by rw [WatchRespM.srcDone_whole hfr, hm]
  have e : (D ++ [m]).filterMap WatchRespM.srcDone = srcOf rcv (S ++ [n]) := by
    rw [List.filterMap_append, hD.1, srcOf_append rcv S n x hx]
    simp [hd]
  refine ⟨e, fun m' hm' p hp => ?_, lastDone_snoc hfr⟩
  rw [List.filterMap_append]
  rcases List.mem_append.1 hm' with h | h
  · exact List.mem_append_left _ (hD.2.1 m' h p hp)
  · rw [List.mem_singleton] at h; subst h
    rw [hm] at hp; cases hp
    simp [hd]

/-- A control response sent leaves the sources as they were. -/
theorem srcOf_ctrl (rcv : List mvcc.api.WResp) (S : List Nat) (D : List WatchRespM)
    (m : WatchRespM) (hm : m.src = none) (hfr : m.fragment = false) (hD : SrcsOk rcv S D) :
    SrcsOk rcv S (D ++ [m]) := by
  have e : (D ++ [m]).filterMap WatchRespM.srcDone = D.filterMap WatchRespM.srcDone := by
    rw [List.filterMap_append]; simp [WatchRespM.srcDone_none hm]
  refine ⟨e.trans hD.1, fun m' hm' p hp => ?_, lastDone_snoc hfr⟩
  rw [e]
  rcases List.mem_append.1 hm' with h | h
  · exact hD.2.1 m' h p hp
  · rw [List.mem_singleton] at h; subst h; rw [hm] at hp; cases hp

/-! ### A response sent as fragments (#101 item 11: `sendFragments`) -/

/-- **The `i`th message of a cut of a complete response `M`**: `M`'s source, `Fragment` set on all but the last. -/
theorem fragmentsOf_at {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms)
    (hfr : M.fragment = false) {i : Nat} {f : WatchRespM} (hi : ms[i]? = some f) :
    f.src = M.src ∧ f.fragment = decide (i + 1 < ms.length) := by
  rcases h with rfl | ⟨-, -, hf⟩
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [hfr]
    | succ k => simp at hi
  · have e := (hf i f hi).2
    exact ⟨(congrArg WatchRespM.src e).trans rfl, (congrArg WatchRespM.fragment e).trans rfl⟩

theorem fragmentsOf_ne {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms) : ms ≠ [] := by
  rcases h with rfl | ⟨hne, -⟩
  · simp
  · exact hne

/-- Every message of a cut has the response's source. -/
theorem fragmentsOf_src {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms)
    (hfr : M.fragment = false) : ∀ f ∈ ms, f.src = M.src := by
  intro f hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  exact (fragmentsOf_at h hfr hi).1

/-- A cut is its fragments with more to come, then its last message, `Fragment` unset. -/
theorem fragmentsOf_snoc {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms)
    (hfr : M.fragment = false) :
    ∃ init last, ms = init ++ [last] ∧ (∀ f ∈ init, f.fragment = true) ∧ last.fragment = false ∧
      last.src = M.src := by
  obtain ⟨init, last, e⟩ : ∃ init last, ms = init ++ [last] :=
    ⟨_, _, (List.dropLast_concat_getLast (fragmentsOf_ne h)).symm⟩
  subst e
  refine ⟨init, last, rfl, fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
    have hil : i < init.length := (List.getElem?_eq_some_iff.1 hi).1
    have := (fragmentsOf_at h hfr (i := i) (f := f) (by rw [List.getElem?_append_left hil]; exact hi)).2
    rw [this]
    simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
    omega
  · have := (fragmentsOf_at h hfr (i := init.length) (f := last) (by simp)).2
    rw [this]
    simp
  · exact (fragmentsOf_at h hfr (i := init.length) (f := last) (by simp)).1

/-- A cut completes its response once, at its last message. -/
theorem fragmentsOf_srcDone {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms)
    (hfr : M.fragment = false) :
    ms.filterMap WatchRespM.srcDone = [M].filterMap WatchRespM.srcDone := by
  obtain ⟨init, last, rfl, hi, hl, hs⟩ := fragmentsOf_snoc h hfr
  have hinit : init.filterMap WatchRespM.srcDone = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro f hf
    simp [WatchRespM.srcDone, hi f hf]
  have e1 : last.srcDone = M.srcDone := by
    rw [WatchRespM.srcDone_whole hl, WatchRespM.srcDone_whole hfr, hs]
  rw [List.filterMap_append, hinit, List.nil_append]
  simp only [List.filterMap_cons, List.filterMap_nil, e1]

/-- **The sources, a response sent as fragments**: as if sent whole. -/
theorem SrcsOk.frag {rcv : List mvcc.api.WResp} {S : List Nat} {D : List WatchRespM} {M : WatchRespM}
    {ms : List WatchRespM} (hD : SrcsOk rcv S (D ++ [M])) (h : fragmentsOf M ms) (hfr : M.fragment = false) :
    SrcsOk rcv S (D ++ ms) := by
  have e : (D ++ ms).filterMap WatchRespM.srcDone = (D ++ [M]).filterMap WatchRespM.srcDone := by
    rw [List.filterMap_append, List.filterMap_append, fragmentsOf_srcDone h hfr]
  refine ⟨e.trans hD.1, fun m' hm' p hp => ?_, ?_⟩
  · rw [e]
    rcases List.mem_append.1 hm' with h' | h'
    · exact hD.2.1 m' (List.mem_append_left _ h') p hp
    · rw [fragmentsOf_src h hfr m' h'] at hp
      exact hD.2.1 M (List.mem_append_right _ (List.mem_singleton_self _)) p hp
  · obtain ⟨init, last, rfl, -, hl, -⟩ := fragmentsOf_snoc h hfr
    rw [← List.append_assoc]
    exact lastDone_snoc hl

/-- **The ids' liveness, a response sent as fragments**: as if sent whole (`idLive` sees no mvcc message). -/
theorem idLive_frag {D : List WatchRespM} {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms)
    (hfr : M.fragment = false) (hs : M.src ≠ none) (X : w64) :
    idLive (D ++ ms) X ↔ idLive (D ++ [M]) X := by
  rw [idLive_append_src D ms X (fun f hf => by rw [fragmentsOf_src h hfr f hf]; exact hs),
    idLive_snoc_src D M hs]

/-- **The history, a response sent as fragments**: as if sent whole (each fragment has the response's source and
follows the same live ids). -/
theorem SendHist.frag {rcv : List mvcc.api.WResp} {D : List WatchRespM} {S : List Nat} {M : WatchRespM}
    {ms : List WatchRespM} (hH : SendHist rcv (D ++ [M]) S) (h : fragmentsOf M ms) (hfr : M.fragment = false)
    (hs : M.src ≠ none) : SendHist rcv (D ++ ms) S := by
  intro i m' n' y X k hi hsrc hX hl hk hkS
  by_cases hlt : i < D.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (by omega)] at hl
    exact hH i m' n' y X k (by rw [List.getElem?_append_left hlt]; exact hi) hsrc hX
      (by rw [List.take_append_of_le_length (by omega)]; exact hl) hk hkS
  · rw [List.getElem?_append_right (by omega)] at hi
    have hf := fragmentsOf_at h hfr hi
    rw [List.take_append, List.take_of_length_le (by omega),
      idLive_append_src D _ X (fun f hf' => by
        rw [fragmentsOf_src h hfr f (List.mem_of_mem_take hf')]; exact hs)] at hl
    exact hH D.length M n' y X k (by simp) (by rw [← hf.1]; exact hsrc) hX
      (by rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]; exact hl) hk hkS

end v3rpc
end EtcdGrove
end Perennial
