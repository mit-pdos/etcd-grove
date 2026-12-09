/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component, decision (c) of 2026-12-09: the WAL history lent to raft; branch
`robust-scaffold-rndur/2026-12-09`, not for landing).** The crash of a born WAL (`WalAbs.made md (c :: H) m`) whose
history `walHistH` raft's durable invariant (`rnDurInvK`) owns for the whole run: the store's born arm only lends it,
and gets it back at a crash through `rnDurK_crash.law`'s callback, which returns a prefix `Hs.take j` (`n ≤ j ≤ |Hs|`,
`n` the synced mark) of the history raft held then. The next generation's abstract state is recomputed from that
prefix (`walAbsOfHist`), not taken from the store's ghost state.

This first part is pure:
- `walReadsOf Hs`: the abstract history a WAL history describes, one entry per operation, the `j`-th what the
  prefix `j` reads back as (`walRead`; `walFresh` where a read fails, which `walHistAbs_readsOf`'s premise excludes);
- `walAbsOfHist md Hs n := .made md (walReadsOf Hs) n`;
- `walAbsOfHist_crash`: a crash's prefix `j` of the history (`n ≤ j ≤ |Hs|`) is a `walAbsCrash` successor of the
  history's abstract state, at the prefix's own abstract state; with `walHistAbs_readsOf` (every prefix reads) and
  `walReadsOf_eq` (a `walHistAbs` abstract history is `walReadsOf`'s), the state the store's born arm describes when
  raft's history is the store's;
- `walAbsOfHist_contents`, `walAbsOfHist_rest`: the recomputed state at rest reads what its history reads.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **The abstract history a WAL history describes** (`walHistAbs`'s, when every prefix reads): the `i`-th entry is
what the prefix `i + 1` reads back as. -/
def walReadsOf (Hs : WalHist) : List StorContents :=
  (List.range Hs.length).map (fun i => (walRead (Hs.take (i + 1))).getD EtcdGrove.walFresh)

/-- **The abstract state of a born WAL from its history** `Hs` at the synced mark `n`. -/
def walAbsOfHist (md : WalMeta) (Hs : WalHist) (n : Nat) : WalAbs := .made md (walReadsOf Hs) n

@[simp] theorem walReadsOf_length (Hs : WalHist) : (walReadsOf Hs).length = Hs.length := by
  simp [walReadsOf]

theorem walReadsOf_getElem? (Hs : WalHist) (i : Nat) :
    (walReadsOf Hs)[i]? = if i < Hs.length then some ((walRead (Hs.take (i + 1))).getD EtcdGrove.walFresh)
      else none := by
  unfold walReadsOf
  rw [List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-- A prefix's abstract history is the history's prefix. -/
theorem walReadsOf_take (Hs : WalHist) (j : Nat) : walReadsOf (Hs.take j) = (walReadsOf Hs).take j := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, walReadsOf_getElem?, walReadsOf_getElem?, List.length_take]
  by_cases hij : i < j
  · by_cases hiH : i < Hs.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_min.mpr ⟨hij, hiH⟩)), ite_eq_left_of_eq_true _ _ (eq_true hij), ite_eq_left_of_eq_true _ _ (eq_true hiH), List.take_take,
        Nat.min_eq_left (by omega : i + 1 ≤ j)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hiH (Nat.lt_min.mp h).2)), ite_eq_left_of_eq_true _ _ (eq_true hij), ite_eq_right_of_eq_false _ _ (eq_false hiH)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hij (Nat.lt_min.mp h).1)), ite_eq_right_of_eq_false _ _ (eq_false hij)]

/-- **Every prefix reads**: then the history describes `walReadsOf` (`walHistAbs`). -/
theorem walHistAbs_readsOf {Hs : WalHist}
    (hr : ∀ j, 1 ≤ j → j ≤ Hs.length → (walRead (Hs.take j)).isSome) : walHistAbs Hs (walReadsOf Hs) := by
  refine ⟨walReadsOf_length Hs, ?_⟩
  intro j h1 h2
  rw [walReadsOf_getElem?, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.sub_add_cancel h1]
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp (hr j h1 h2)
  rw [hσ]; rfl

/-- **A `walHistAbs` abstract history is `walReadsOf`'s**: so the store's born arm at `made md H m` with history `Hs`
is `walAbsOfHist md Hs m`. -/
theorem walReadsOf_eq {Hs : WalHist} {H : List StorContents} (h : walHistAbs Hs H) : walReadsOf Hs = H := by
  apply List.ext_getElem?
  intro i
  rw [walReadsOf_getElem?]
  split
  · rename_i hi
    have := h.2 (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at this
    have hH : i < H.length := by rw [h.1]; exact hi
    rw [this, List.getElem?_eq_getElem hH]
    rfl
  · rename_i hi
    rw [List.getElem?_eq_none (by rw [h.1]; omega)]

/-- **The crash of a born WAL, recomputed from the prefix** (decision (c)): the prefix `j` a crash keeps of the history
`Hs` raft held (`rnDurK_crash.law`'s callback: `n ≤ j ≤ |Hs|`, `n` the synced mark) is a `walAbsCrash` successor of
the history's abstract state, the next generation's state being the prefix's own, at rest. -/
theorem walAbsOfHist_crash (md : WalMeta) {Hs : WalHist} {n j : Nat} (hnj : n ≤ j) (hj : j ≤ Hs.length) :
    walAbsCrash (walAbsOfHist md Hs n) (walAbsOfHist md (Hs.take j) j) := by
  refine ⟨j, hnj, by simpa using hj, ?_⟩
  simp only [walAbsOfHist, walReadsOf_take]

/-- The recomputed state is at rest at its history's length (a crashed prefix's: `j = |Hs.take j|`). -/
theorem walAbsOfHist_rest (md : WalMeta) (Hs : WalHist) : (walAbsOfHist md Hs Hs.length).rest := by
  simp [walAbsOfHist, WalAbs.rest]

/-- **The recomputed state reads what its history reads**: a non-empty history reading `σ` has the contents `σ`
(`WalAbs.contents?`, what `absOf`'s image takes). -/
theorem walAbsOfHist_contents (md : WalMeta) {Hc : WalHist} {σ : StorContents} (m : Nat) (hne : Hc ≠ [])
    (hσ : walRead Hc = some σ) : (walAbsOfHist md Hc m).contents? = some σ := by
  simp only [walAbsOfHist, WalAbs.contents?]
  have hpos : 0 < Hc.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, walReadsOf_length, walReadsOf_getElem?, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    Nat.sub_add_cancel hpos, List.take_length, hσ]
  rfl

/-- A non-empty history's recomputed state is born (`made md (c :: H) m`), the store's born arm's shape. -/
theorem walAbsOfHist_cons (md : WalMeta) {Hc : WalHist} (m : Nat) (hne : Hc ≠ []) :
    ∃ c H, walAbsOfHist md Hc m = .made md (c :: H) m := by
  have hpos : 0 < (walReadsOf Hc).length := by
    rw [walReadsOf_length]; exact List.length_pos_iff.mpr hne
  obtain ⟨c, H, hcH⟩ := List.exists_cons_of_length_pos hpos
  exact ⟨c, H, by simp only [walAbsOfHist, hcH]⟩

end pure

end Robust
end EtcdGrove
end Perennial
