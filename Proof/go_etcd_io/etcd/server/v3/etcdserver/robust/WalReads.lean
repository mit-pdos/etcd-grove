/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, decision (c) of 2026-12-09: the WAL history lent to raft; not for landing).** The abstract
state of a WAL recomputed from its history, pure, below the WAL store (`WalStore.lean`, whose representation states its
abstract history as `walReadsOf`'s) and its crash laws (`WalStoreCrash.lean`, `WalBornCrash.lean`):

- `walNz Hs`: the history's operations that write a record (ledger 2026-12-11, "option 4 amended (A)"; a `Save` of no
  entries and the empty hard state writes nothing, and changes no read, `walRead_walNz`);
- `walReadsOf Hs`: the abstract history a WAL history describes, one entry per writing operation, each what the history
  up to it reads back as (`walRead`; `walFresh` where a read fails: raft's invariant guarantees the reads only of the
  prefixes at or above the synced mark, `CrashReadsHold`, so no "every prefix reads" is asked);
- `walAbsOfHist md Hs n := .made md (walReadsOf Hs) |walNz (Hs.take n)|`;
- `walAbsOfHist_crash`: a crash's prefix `j` of the history (`n ≤ j ≤ |Hs|`, `n` the synced mark:
  `rnDurK_crash.law`'s callback) is a `walAbsCrash` successor of the history's abstract state, at the prefix's own;
- `walReadsOf_take`, `walReadsOf_mem` (each entry a prefix's read), `walRead_take_mem` (each prefix's read `walFresh` or
  an entry), `walAbsOfHist_rest`, `walAbsOfHist_contents` (the state at rest reads what its history reads),
  `walAbsOfHist_nz_nil`, `walAbsOfHist_cons`.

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

/-- (ledger 2026-12-11, "option 4 amended (A)") **The operation writes a record**: every one but a `Save` of no entries
and the empty hard state, for which `wal.go`'s `Save` writes nothing (`walZeroB`'s complement, `storage/wal/Abs.lean`, over
the model's entries). -/
def walWrites : WalOp → Bool
  | .save h es => !(es.isEmpty && decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0))
  | _ => true

/-- **The history's operations that write a record** (`walNzH` over the model's entries). -/
def walNz (Hs : WalHist) : WalHist := Hs.filter walWrites

/-- **The abstract history of a list of writing operations**: the `i`-th entry is what the prefix `i + 1` reads back as
(`walFresh` where the read fails). -/
def walReadsOfOps (N : WalHist) : List StorContents :=
  (List.range N.length).map (fun i => (walRead (N.take (i + 1))).getD EtcdGrove.walFresh)

/-- **The abstract history a WAL history describes** (ledger 2026-12-11, "option 4 amended (A)"): one entry per
operation that writes a record (`walNz`), the `i`-th what the history up to that operation reads back as (a `Save` that
writes nothing changes no read, `walRead_walNz`). Until the amendment one entry per operation: then a history of
`Save`s that wrote nothing was born for K1, and a lone snapshot record was blank, unlike Go's `Unsaved`. -/
def walReadsOf (Hs : WalHist) : List StorContents := walReadsOfOps (walNz Hs)

/-- **The abstract state of a born WAL from its history** `Hs` at the synced mark `n` (the operations up to `n` that
write a record). -/
def walAbsOfHist (md : WalMeta) (Hs : WalHist) (n : Nat) : WalAbs :=
  .made md (walReadsOf Hs) (walNz (Hs.take n)).length

/-! ### `walNz` -/

theorem walNz_nil : walNz [] = [] := rfl

theorem walNz_cons (o : WalOp) (Hs : WalHist) :
    walNz (o :: Hs) = if walWrites o then o :: walNz Hs else walNz Hs := by
  unfold walNz; rw [List.filter_cons]

theorem walNz_append (A B : WalHist) : walNz (A ++ B) = walNz A ++ walNz B := by
  unfold walNz; rw [List.filter_append]

theorem walNz_length_le (Hs : WalHist) : (walNz Hs).length ≤ Hs.length := List.length_filter_le _ _

theorem walNz_prefix {A B : WalHist} (h : A <+: B) : walNz A <+: walNz B := h.filter _

/-- The writing operations of a prefix are a prefix of the writing operations. -/
theorem walNz_take (Hs : WalHist) (j : Nat) : walNz (Hs.take j) = (walNz Hs).take (walNz (Hs.take j)).length :=
  (List.prefix_iff_eq_take.1 (walNz_prefix (List.take_prefix j Hs)))

theorem walNz_take_mono (Hs : WalHist) {a b : Nat} (h : a ≤ b) :
    (walNz (Hs.take a)).length ≤ (walNz (Hs.take b)).length := by
  have hp : Hs.take a <+: Hs.take b := by
    rw [show Hs.take a = (Hs.take b).take a by rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_prefix _ _
  exact (walNz_prefix hp).length_le

/-- A prefix of the writing operations is the writing operations of a non-empty prefix of the history. -/
theorem walNz_take_succ (Hs : WalHist) (i : Nat) (hi : i < (walNz Hs).length) :
    ∃ k, 1 ≤ k ∧ k ≤ Hs.length ∧ (walNz Hs).take (i + 1) = walNz (Hs.take k) := by
  induction Hs generalizing i with
  | nil => simp [walNz] at hi
  | cons o Hs ih =>
    rw [walNz_cons] at hi ⊢
    by_cases hw : walWrites o = true
    · rw [if_pos hw] at hi ⊢
      rcases i with _ | i
      · refine ⟨1, Nat.le_refl _, by simp, ?_⟩
        simp [walNz_cons, hw, walNz_nil]
      · obtain ⟨k, hk1, hk2, hk⟩ := ih i (by simpa using hi)
        refine ⟨k + 1, by omega, by simp; omega, ?_⟩
        rw [List.take_succ_cons, List.take_succ_cons, walNz_cons, if_pos hw, hk]
    · rw [if_neg hw] at hi ⊢
      obtain ⟨k, hk1, hk2, hk⟩ := ih i hi
      refine ⟨k + 1, by omega, by simp; omega, ?_⟩
      rw [List.take_succ_cons, walNz_cons, if_neg hw, hk]

/-! ### A `Save` that writes nothing changes no read -/

theorem walWrites_false {o : WalOp} (h : walWrites o = false) :
    ∃ hs, o = .save hs [] ∧ hsEmptyP hs := by
  rcases o with ⟨hs, es⟩ | ⟨m, al⟩ | hs
  · simp only [walWrites, Bool.not_eq_false', Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    exact ⟨hs, by rw [h.1], h.2⟩
  · simp [walWrites] at h
  · simp [walWrites] at h

theorem walLastHS_foldl_walNz (Hs : WalHist) (p : HardStateM) :
    (walNz Hs).foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) p =
      Hs.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) p := by
  induction Hs generalizing p with
  | nil => rfl
  | cons o Hs ih =>
    rw [walNz_cons]
    split
    · simp only [List.foldl_cons]; exact ih _
    · rename_i hw
      obtain ⟨hs, rfl, he⟩ := walWrites_false (by simpa using hw)
      simp only [List.foldl_cons]
      rw [ih, phsNext_empty p hs he]

theorem walLastHS_walNz (Hs : WalHist) : walLastHS (walNz Hs) = walLastHS Hs := by
  unfold walLastHS; exact walLastHS_foldl_walNz Hs hsZero

theorem walDropsAfter_walNz (m : SnapshotMetadataM) (R : WalHist) :
    walDropsAfter m (walNz R) = walDropsAfter m R := by
  induction R with
  | nil => rfl
  | cons o R ih =>
    rw [walNz_cons]
    split
    · simp only [walDropsAfter, List.any_cons] at ih ⊢; rw [ih]
    · rename_i hw
      obtain ⟨hs, rfl, -⟩ := walWrites_false (by simpa using hw)
      simp only [walDropsAfter, List.any_cons] at ih ⊢; rw [ih]

theorem walLive_walNz (Hs : WalHist) : walLive (walNz Hs) = walNz (walLive Hs) := by
  induction Hs with
  | nil => rfl
  | cons o Hs ih =>
    rcases o with ⟨hs, es⟩ | ⟨m, al⟩ | hs
    · rw [walNz_cons]
      split
      · rename_i hw; simp only [walLive]; rw [ih, walNz_cons, if_pos hw]
      · rename_i hw; simp only [walLive]; rw [ih, walNz_cons, if_neg hw]
    · rw [walNz_cons, if_pos (by rfl)]
      simp only [walLive, walDropsAfter_walNz]
      split
      · exact ih
      · rw [ih, walNz_cons, if_pos (by rfl)]
    · rw [walNz_cons, if_pos (by rfl)]
      simp only [walLive]; exact ih

theorem walFoldChkFrom_walNz (L : WalHist) (σ : StorContents) (d : Bool) :
    walFoldChkFrom σ (walNz L) d = walFoldChkFrom σ L d := by
  induction L generalizing σ d with
  | nil => rfl
  | cons o L ih =>
    rw [walNz_cons]
    split
    · rcases o with ⟨hs, es⟩ | ⟨m, al⟩ | hs
      · simp only [walFoldChkFrom, ih]
      · simp only [walFoldChkFrom, ih]
      · simp only [walFoldChkFrom, ih]
    · rename_i hw
      obtain ⟨hs, rfl, he⟩ := walWrites_false (by simpa using hw)
      rw [ih]
      simp only [walFoldChkFrom, List.foldlM_nil]
      rw [phsNext_empty σ.hs hs he]
      rfl

/-- **A `Save` that writes nothing changes no read**: the history's writing operations read as the history. -/
theorem walRead_walNz (I : WalHist) : walRead (walNz I) = walRead I := by
  unfold walRead
  rw [walLastHS_walNz, walLive_walNz, walNz, List.filter_filter]
  rw [show (fun o => walKeep (uint.nat (walLastHS I).Commit') o && walWrites o) =
      (fun o => walWrites o && walKeep (uint.nat (walLastHS I).Commit') o) from by funext o; exact Bool.and_comm _ _]
  rw [← List.filter_filter]
  exact walFoldChkFrom_walNz _ _ _

theorem walRead_nil_fresh : walRead [] = some EtcdGrove.walFresh := by
  first | rfl | simp [walRead, walLive, walFoldChkFrom]

/-! ### The abstract history -/

@[simp] theorem walReadsOfOps_length (N : WalHist) : (walReadsOfOps N).length = N.length := by
  simp [walReadsOfOps]

theorem walReadsOfOps_getElem? (N : WalHist) (i : Nat) :
    (walReadsOfOps N)[i]? = if i < N.length then some ((walRead (N.take (i + 1))).getD EtcdGrove.walFresh)
      else none := by
  unfold walReadsOfOps
  rw [List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem walReadsOfOps_take (N : WalHist) (j : Nat) : walReadsOfOps (N.take j) = (walReadsOfOps N).take j := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, walReadsOfOps_getElem?, walReadsOfOps_getElem?, List.length_take]
  by_cases hij : i < j
  · by_cases hiH : i < N.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_min.mpr ⟨hij, hiH⟩)), ite_eq_left_of_eq_true _ _ (eq_true hij), ite_eq_left_of_eq_true _ _ (eq_true hiH), List.take_take,
        Nat.min_eq_left (by omega : i + 1 ≤ j)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hiH (Nat.lt_min.mp h).2)), ite_eq_left_of_eq_true _ _ (eq_true hij), ite_eq_right_of_eq_false _ _ (eq_false hiH)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hij (Nat.lt_min.mp h).1)), ite_eq_right_of_eq_false _ _ (eq_false hij)]

@[simp] theorem walReadsOf_length (Hs : WalHist) : (walReadsOf Hs).length = (walNz Hs).length := by
  simp [walReadsOf]

theorem walReadsOf_nil : walReadsOf [] = [] := rfl

/-- **Each entry is the read of a non-empty prefix of the history.** -/
theorem walReadsOf_getElem?_some {Hs : WalHist} {i : Nat} {τ : StorContents} (h : (walReadsOf Hs)[i]? = some τ) :
    ∃ k, 1 ≤ k ∧ k ≤ Hs.length ∧ (walRead (Hs.take k)).getD EtcdGrove.walFresh = τ := by
  unfold walReadsOf at h
  rw [walReadsOfOps_getElem?] at h
  split at h
  · rename_i hi
    obtain ⟨k, hk1, hk2, hk⟩ := walNz_take_succ Hs i hi
    refine ⟨k, hk1, hk2, ?_⟩
    rw [← walRead_walNz, ← hk]; exact Option.some.inj h
  · cases h

/-- **Entry `i` is the read at the prefix holding `i + 1` writing operations.** -/
theorem walReadsOf_getElem?_count {Hs : WalHist} {i : Nat} {τ : StorContents} (h : (walReadsOf Hs)[i]? = some τ) :
    ∃ k, 1 ≤ k ∧ k ≤ Hs.length ∧ (walNz (Hs.take k)).length = i + 1 ∧
      (walRead (Hs.take k)).getD EtcdGrove.walFresh = τ := by
  unfold walReadsOf at h
  rw [walReadsOfOps_getElem?] at h
  split at h
  · rename_i hi
    obtain ⟨k, hk1, hk2, hk⟩ := walNz_take_succ Hs i hi
    refine ⟨k, hk1, hk2, ?_, ?_⟩
    · rw [← hk, List.length_take]; omega
    rw [← walRead_walNz, ← hk]; exact Option.some.inj h
  · cases h

theorem walReadsOf_mem {Hs : WalHist} {τ : StorContents} (h : τ ∈ walReadsOf Hs) :
    ∃ k, 1 ≤ k ∧ k ≤ Hs.length ∧ (walRead (Hs.take k)).getD EtcdGrove.walFresh = τ := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  exact walReadsOf_getElem?_some (by rw [List.getElem?_eq_getElem hi, he])

/-- **Every read of a prefix is the fresh one or an entry**: a prefix with no writing operation reads as `walFresh`;
otherwise as the entry of its last writing operation. -/
theorem walRead_take_mem {Hs : WalHist} {j : Nat} {σ : StorContents} (h : walRead (Hs.take j) = some σ) :
    σ = EtcdGrove.walFresh ∨ σ ∈ walReadsOf Hs := by
  rw [← walRead_walNz] at h
  rcases hN : walNz (Hs.take j) with _ | ⟨o, N⟩
  · rw [hN, walRead_nil_fresh] at h; exact .inl (Option.some.inj h).symm
  · right
    have ht := walNz_take Hs j
    have hl : (walNz (Hs.take j)).length ≤ (walNz Hs).length := (walNz_prefix (List.take_prefix j Hs)).length_le
    rw [hN] at hl ht
    have hpos : 0 < (o :: N).length := by simp
    have he : (walReadsOf Hs)[(o :: N).length - 1]? = some σ := by
      unfold walReadsOf
      rw [walReadsOfOps_getElem?, if_pos (by omega), Nat.sub_add_cancel hpos, ← ht, ← hN, h]; rfl
    exact List.mem_of_getElem? he

/-- A prefix's abstract history is the history's, up to the prefix's writing operations. -/
theorem walReadsOf_take (Hs : WalHist) (j : Nat) :
    walReadsOf (Hs.take j) = (walReadsOf Hs).take (walNz (Hs.take j)).length := by
  unfold walReadsOf
  rw [← walReadsOfOps_take]
  congr 1
  exact walNz_take Hs j

theorem walReadsOfOps_snoc (N : WalHist) (o : WalOp) :
    walReadsOfOps (N ++ [o]) = walReadsOfOps N ++ [(walRead (N ++ [o])).getD EtcdGrove.walFresh] := by
  apply List.ext_getElem?
  intro i
  rw [walReadsOfOps_getElem?, List.length_append, List.length_singleton]
  rcases Nat.lt_or_ge i N.length with hi | hi
  · rw [if_pos (by omega), List.getElem?_append_left (by rw [walReadsOfOps_length]; exact hi),
      walReadsOfOps_getElem?, if_pos hi, List.take_append_of_le_length (by omega)]
  · rw [List.getElem?_append_right (by rw [walReadsOfOps_length]; exact hi), walReadsOfOps_length]
    rcases Nat.lt_or_ge i (N.length + 1) with hi' | hi'
    · have hii : i = N.length := by omega
      subst hii
      rw [if_pos hi', Nat.sub_self, List.take_of_length_le (by simp)]
      rfl
    · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)]

/-- **An operation that writes a record adds one entry**: what the history with it reads. -/
theorem walReadsOf_snoc_writes (Hs : WalHist) {o : WalOp} (ho : walWrites o = true) :
    walReadsOf (Hs ++ [o]) = walReadsOf Hs ++ [(walRead (Hs ++ [o])).getD EtcdGrove.walFresh] := by
  unfold walReadsOf
  have e : walNz (Hs ++ [o]) = walNz Hs ++ [o] := by
    rw [walNz_append]; simp [walNz, ho]
  rw [e, walReadsOfOps_snoc, ← e, walRead_walNz]

/-- **An operation that writes nothing adds no entry.** -/
theorem walReadsOf_snoc_zero (Hs : WalHist) {o : WalOp} (ho : walWrites o = false) :
    walReadsOf (Hs ++ [o]) = walReadsOf Hs := by
  unfold walReadsOf
  rw [walNz_append]; simp [walNz, ho]

/-- A history with a snapshot record has a writing operation. -/
theorem walNz_ne_nil_of_snap {Hs : WalHist} {m : SnapshotMetadataM} {al : Bool} (h : WalOpG.snap m al ∈ Hs) :
    walNz Hs ≠ [] := by
  intro h0
  have : WalOpG.snap m al ∈ walNz Hs := List.mem_filter.2 ⟨h, rfl⟩
  rw [h0] at this; cases this

/-- A pending drop needs a snapshot record, so a writing operation. -/
theorem walNz_ne_nil_of_needsDrop {Hs : WalHist} (h : walNeedsDrop Hs = true) : walNz Hs ≠ [] := by
  unfold walNeedsDrop walNeedsDropFrom at h
  obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 h
  have hmem : o ∈ Hs := by
    have := List.takeWhile_sublist _ |>.subset ho
    rw [List.drop_zero, List.mem_reverse] at this; exact this
  rcases o with ⟨hh, es⟩ | ⟨m, al⟩ | hh
  · simp at hs
  · exact walNz_ne_nil_of_snap hmem
  · simp at hs

/-- The last entry is the history's read, when an operation wrote a record. -/
theorem walReadsOf_getLast? {Hs : WalHist} {σ : StorContents} (hne : walNz Hs ≠ []) (hσ : walRead Hs = some σ) :
    (walReadsOf Hs).getLast? = some σ := by
  have hpos : 0 < (walNz Hs).length := List.length_pos_iff.mpr hne
  unfold walReadsOf
  rw [List.getLast?_eq_getElem?, walReadsOfOps_length, walReadsOfOps_getElem?, if_pos (by omega),
    Nat.sub_add_cancel hpos, List.take_length, walRead_walNz, hσ]
  rfl

/-- **The crash of a born WAL, recomputed from the prefix** (decision (c)): the prefix `j` a crash keeps of the history
`Hs` raft held (`rnDurK_crash.law`'s callback: `n ≤ j ≤ |Hs|`, `n` the synced mark) is a `walAbsCrash` successor of
the history's abstract state, the next generation's state being the prefix's own, at rest. -/
theorem walAbsOfHist_crash (md : WalMeta) {Hs : WalHist} {n j : Nat} (hnj : n ≤ j) (hj : j ≤ Hs.length) :
    walAbsCrash (walAbsOfHist md Hs n) (walAbsOfHist md (Hs.take j) j) := by
  refine ⟨(walNz (Hs.take j)).length, walNz_take_mono Hs hnj, ?_, ?_⟩
  · rw [walReadsOf_length]; exact (walNz_prefix (List.take_prefix j Hs)).length_le
  · simp only [walAbsOfHist, walReadsOf_take, List.take_take, Nat.min_self]

/-- The recomputed state is at rest at its history's length (a crashed prefix's: `j = |Hs.take j|`). -/
theorem walAbsOfHist_rest (md : WalMeta) (Hs : WalHist) : (walAbsOfHist md Hs Hs.length).rest := by
  simp [walAbsOfHist, WalAbs.rest, List.take_length]

/-- **The recomputed state reads what its history reads**: a history with a writing operation, reading `σ`, has the
contents `σ` (`WalAbs.contents?`, what `absOf`'s image takes). -/
theorem walAbsOfHist_contents (md : WalMeta) {Hc : WalHist} {σ : StorContents} (m : Nat) (hne : walNz Hc ≠ [])
    (hσ : walRead Hc = some σ) : (walAbsOfHist md Hc m).contents? = some σ := by
  simp only [walAbsOfHist, WalAbs.contents?]
  exact walReadsOf_getLast? hne hσ

/-- A history with no writing operation has no contents (`made md [] _`): K1's fresh case. -/
theorem walAbsOfHist_nz_nil (md : WalMeta) {Hc : WalHist} (m : Nat) (h : walNz Hc = []) :
    walAbsOfHist md Hc m = .made md [] 0 := by
  have hm : (walNz (Hc.take m)).length = 0 := by
    have := (walNz_prefix (List.take_prefix m Hc)).length_le; rw [h] at this; simpa using this
  simp only [walAbsOfHist, walReadsOf, h, hm]; rfl

/-- A history with a writing operation's recomputed state is born (`made md (c :: H) m`), the store's born arm's
shape. -/
theorem walAbsOfHist_cons (md : WalMeta) {Hc : WalHist} (m : Nat) (hne : walNz Hc ≠ []) :
    ∃ c H, walAbsOfHist md Hc m = .made md (c :: H) (walNz (Hc.take m)).length := by
  have hpos : 0 < (walReadsOf Hc).length := by
    rw [walReadsOf_length]; exact List.length_pos_iff.mpr hne
  obtain ⟨c, H, hcH⟩ := List.exists_cons_of_length_pos hpos
  exact ⟨c, H, by simp only [walAbsOfHist, hcH]⟩

/-- **The member's abstract state at a recomputed WAL** (`absOf`): a history with a writing operation reading `σ`, with
the backend `D` durable, is the image `⟨σ, D, S⟩`. -/
theorem absOf_walAbsOfHist (S : RaftState) (md : WalMeta) {Hc : WalHist} {σ : StorContents} (m : Nat) {d : DataAbs}
    {D : backend.Data} (hne : walNz Hc ≠ []) (hσ : walRead Hc = some σ) (hD : d.db = some D) :
    absOf S (walAbsOfHist md Hc m) d = .image ⟨σ, D, S⟩ := by
  have hc := walAbsOfHist_contents md m hne hσ
  simp only [walAbsOfHist, WalAbs.contents?] at hc
  simp only [walAbsOfHist, absOf, hc, hD]

end pure

end Robust
end EtcdGrove
end Perennial
