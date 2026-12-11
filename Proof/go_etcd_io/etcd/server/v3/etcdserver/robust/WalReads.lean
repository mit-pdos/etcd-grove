/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, decision (c) of 2026-12-09: the WAL history lent to raft; not for landing).** The abstract
state of a WAL recomputed from its history, pure, below the WAL store (`WalStore.lean`, whose representation states its
abstract history as `walReadsOf`'s) and its crash laws (`WalStoreCrash.lean`, `WalBornCrash.lean`):

- `walReadsOf Hs`: the abstract history a WAL history describes, one entry per operation, the `i`-th what the prefix
  `i + 1` reads back as (`walRead`; `walFresh` where a read fails: raft's invariant guarantees the reads only of the
  prefixes at or above the synced mark, `CrashReadsHold`, so no "every prefix reads" is asked);
- `walAbsOfHist md Hs n := .made md (walReadsOf Hs) n`;
- `walAbsOfHist_crash`: a crash's prefix `j` of the history (`n ≤ j ≤ |Hs|`, `n` the synced mark:
  `rnDurK_crash.law`'s callback) is a `walAbsCrash` successor of the history's abstract state, at the prefix's own;
- `walReadsOf_take`, `walAbsOfHist_rest`, `walAbsOfHist_contents` (the state at rest reads what its history reads),
  `walAbsOfHist_cons`.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHist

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

/-- A history whose synced prefix reads non-blank (`walRead (Hc.take m)` not `none` nor the blank `walFresh`) is born
(F12 T5: born excludes a blank synced prefix). -/
theorem walAbsOfHist_born (md : WalMeta) {Hc : WalHist} {m : Nat} (hm : 0 < m) (hmc : m ≤ Hc.length)
    (hnb : ∀ σ, walRead (Hc.take m) = some σ → σ ≠ EtcdGrove.walFresh) (hrd : (walRead (Hc.take m)).isSome) :
    (walAbsOfHist md Hc m).born := by
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hrd
  have h1 : ((walReadsOf Hc).take m)[m - 1]? = some σ := by
    rw [List.getElem?_take, if_pos (by omega), walReadsOf_getElem?, if_pos (by omega), Nat.sub_add_cancel hm, hσ]
    rfl
  show ∃ c ∈ (walReadsOf Hc).take m, c ≠ EtcdGrove.walFresh
  exact ⟨σ, List.mem_of_getElem? h1, hnb σ hσ⟩

/-- **The member's abstract state at a recomputed WAL** (`absOf`): a non-empty history reading `σ`, with the backend
`D` durable, is the image `⟨σ, D, S⟩`. -/
theorem absOf_walAbsOfHist (S : RaftState) (md : WalMeta) {Hc : WalHist} {σ : StorContents} (m : Nat) {d : DataAbs}
    {D : backend.Data} (hne : Hc ≠ []) (hσ : walRead Hc = some σ) (hD : d.db = some D) :
    absOf S (walAbsOfHist md Hc m) d = .image ⟨σ, D, S⟩ := by
  have hc := walAbsOfHist_contents md m hne hσ
  simp only [walAbsOfHist, WalAbs.contents?] at hc
  simp only [walAbsOfHist, absOf, hc, hD]

end pure

end Robust
end EtcdGrove
end Perennial
