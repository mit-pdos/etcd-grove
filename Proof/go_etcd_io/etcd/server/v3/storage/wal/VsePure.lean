/- Lean-first (no Rocq counterpart).

# `validSnapshotEntries`' fold, pure (W8 of `notes/wal-fsext-plan.md`)

`validSnapshotEntries` (S/wal.go:723-791) decodes every segment from the first and keeps, of the records
it reads, the snapshot records (`MustUnmarshalMessage`, in order: `vseSnaps`) and the last state record
(`MustUnmarshalState`: `vseHs`, from `&raftpb.HardState{}`); then it keeps the snapshots at or below that
state's commit (`vseOut`). On the records of the WAL's segments from the `p`-th on (`walReadFiles_running`,
with `kk = 0` the first named segment `lay.first`), that is `walValidSnaps` of the history from the
segment's start (`vseOut_segs`): `Create`'s zero snapshot record when `p = 0`, then the snapshot records of
the operations; the last state record is the history's last non-empty hard state (a cut's header repeats
the last one, `cutHdrDs`).

The decode loop's invariant (`VsLoop`) is `RdLoop`'s without `ReadAll`'s fold: what the reader reads from
the start is the records handled then what it reads from the decoder's state.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllPure
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncFold
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncDecoder

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The snapshot records' (index, term), in order (the arm `case SnapshotType`). -/
def vseSnaps (U : WalUnmarshal) (ds : List (w64 × List w8)) : List (w64 × w64) :=
  ds.filterMap (fun td => if td.1 = snapshotType then U.decSnap td.2 else none)

/-- The arm `case StateType`: the state replaced by the record's. -/
def vseHsStep (U : WalUnmarshal) (h : HardStateM) (td : w64 × List w8) : HardStateM :=
  if td.1 = stateType then (U.decState td.2).getD h else h

/-- The last state record's hard state, from `h`. -/
def vseHs (U : WalUnmarshal) (h : HardStateM) (ds : List (w64 × List w8)) : HardStateM :=
  ds.foldl (vseHsStep U) h

/-- **The collecting loop's step** (R3-38): the arm `case SnapshotType` appends the record's snapshot; the
arm `case SnapDropType` keeps, of those collected, the ones at or below the drop's commit (wal.go:1092-1105
at the fork's `fc5c79be4`, the in-place compaction); every other record leaves them. -/
def vseCollStep (U : WalUnmarshal) (A : List (w64 × w64)) (td : w64 × List w8) : List (w64 × w64) :=
  if td.1 = snapshotType then A ++ (U.decSnap td.2).toList
  else if td.1 = snapDropType then
    match U.decDrop td.2 with
    | some h => A.filter (fun p => decide (uint.nat p.1 ≤ uint.nat h.Commit'))
    | none => A
  else A

/-- **The snapshots collected** from the records `ds` (`snaps` after the decode loop). -/
def vseColl (U : WalUnmarshal) (ds : List (w64 × List w8)) : List (w64 × w64) :=
  ds.foldl (vseCollStep U) []

/-- **`validSnapshotEntries`' result** on the records `ds`: the snapshots collected (none a later drop
record dropped) at or below the last state's commit. -/
def vseOut (U : WalUnmarshal) (ds : List (w64 × List w8)) : List (w64 × w64) :=
  (vseColl U ds).filter (fun p => decide (uint.nat p.1 ≤ uint.nat (vseHs U hsZero ds).Commit'))

/-- The operations' snapshot (index, term) pairs, in order. -/
def snapsOf (H : WalHist) : List (w64 × w64) :=
  H.filterMap (fun o => match o with | .snap m _ => some (m.Index', m.Term') | _ => none)

/-- `walLastHS`'s step. -/
def lhsStep (p : HardStateM) (o : WalOp) : HardStateM :=
  match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p

theorem walLastHS_eq (H : WalHist) : walLastHS H = H.foldl lhsStep hsZero := rfl

theorem vseSnaps_append (U : WalUnmarshal) (a b : List (w64 × List w8)) :
    vseSnaps U (a ++ b) = vseSnaps U a ++ vseSnaps U b := by
  simp [vseSnaps, List.filterMap_append]

theorem vseHs_append (U : WalUnmarshal) (h : HardStateM) (a b : List (w64 × List w8)) :
    vseHs U h (a ++ b) = vseHs U (vseHs U h a) b := by
  simp [vseHs, List.foldl_append]

theorem phsNext_self (h : HardStateM) : phsNext h h = h := by
  unfold phsNext; split <;> rfl

theorem phsNext_zero (h : HardStateM) : phsNext hsZero h = h := by
  unfold phsNext
  split
  · rename_i hh
    obtain ⟨t, v, c⟩ := h
    simp only at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    rfl
  · rfl

theorem vseSnaps_opDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (o : WalOp) :
    vseSnaps U (opDs M o) = snapsOf [o] := by
  cases o with
  | save h es =>
    have he : vseSnaps U (es.map (fun e => (entryType, M.encEntry e))) = [] := by
      unfold vseSnaps
      rw [List.filterMap_eq_nil_iff]
      intro td htd
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 htd
      simp [entryType, snapshotType]
    simp only [opDs, vseSnaps_append, he, List.nil_append, snapsOf, List.filterMap_cons,
      List.filterMap_nil]
    split
    · rfl
    · simp [vseSnaps, stateType, snapshotType]
  | snap m al =>
    simp [opDs, vseSnaps, snapsOf, hU.snap m]
  | drop h =>
    simp [opDs, vseSnaps, snapsOf, snapDropType, snapshotType]

theorem vseHs_opDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (h : HardStateM) (o : WalOp)
    (hN : normOp h o = o) :
    vseHs U h (opDs M o) = lhsStep h o := by
  cases o with
  | save h' es =>
    have he' : ∀ (l : List EntryM) h0, vseHs U h0 (l.map (fun e => (entryType, M.encEntry e))) = h0 := by
      intro l
      induction l with
      | nil => intro h0; rfl
      | cons e l ih =>
        intro h0
        unfold vseHs at ih ⊢
        simp only [List.map_cons, List.foldl_cons]
        rw [show vseHsStep U h0 (entryType, M.encEntry e) = h0 by simp [vseHsStep, entryType, stateType]]
        exact ih h0
    have he := he' es
    simp only [opDs, vseHs_append, he, lhsStep]
    by_cases hc : es = [] ∧ hsEmptyP h'
    · rw [if_pos hc, phsNext_of_hsEmptyP hc.2]; rfl
    · rw [if_neg hc]
      have hst : vseHs U h [(stateType, M.encState h')] = h' := by
        simp [vseHs, vseHsStep, hU.state]
      rw [hst]
      by_cases hE : hsEmptyP h'
      · have hes : es ≠ [] := fun h0 => hc ⟨h0, hE⟩
        simp only [normOp, if_pos (And.intro hes hE), WalOpG.save.injEq] at hN
        rw [hN.1, phsNext_self]
      · unfold phsNext; unfold hsEmptyP at hE; rw [if_neg hE]
  | snap m al =>
    simp [opDs, vseHs, vseHsStep, lhsStep, snapshotType, stateType]
  | drop h =>
    simp [opDs, vseHs, vseHsStep, lhsStep, snapDropType, stateType]

theorem vseSnaps_ops {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) :
    ∀ S : WalHist, vseSnaps U (S.flatMap (opDs M)) = snapsOf S
  | [] => rfl
  | o :: S => by
    rw [List.flatMap_cons, vseSnaps_append, vseSnaps_opDs hU, vseSnaps_ops hU S]
    simp [snapsOf, List.filterMap_cons]
    cases o <;> simp

theorem vseHs_ops {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) :
    ∀ (S : WalHist) (h : HardStateM), normFrom h S = S →
      vseHs U h (S.flatMap (opDs M)) = S.foldl lhsStep h
  | [], _, _ => rfl
  | o :: S, h, hN => by
    simp only [normFrom, List.cons.injEq] at hN
    rw [List.flatMap_cons, vseHs_append, vseHs_opDs hU _ _ hN.1]
    have e : opHS h o = lhsStep h o := by cases o <;> rfl
    rw [e] at hN
    rw [vseHs_ops hU S _ hN.2]
    rfl

theorem snapsOf_append (a b : WalHist) : snapsOf (a ++ b) = snapsOf a ++ snapsOf b := by
  simp [snapsOf, List.filterMap_append]

/-- The header records: `Create`'s (the zero snapshot), a cut's (the last state again). -/
theorem vseSnaps_hdr {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (first : Bool)
    (P : WalHist) :
    vseSnaps U (segHdrDs M md first P) = if first then [(W64 0, W64 0)] else [] := by
  cases first
  · simp only [segHdrDs, cutHdrDs, vseSnaps, Bool.false_eq_true, ↓reduceIte]
    split <;> simp [crcType, metadataType, stateType, snapshotType]
  · simp [segHdrDs, hdrDs, vseSnaps, crcType, metadataType, snapshotType, hU.snap0]

theorem vseHs_hdr {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (first : Bool)
    (P : WalHist) (h : HardStateM) :
    vseHs U h (segHdrDs M md first P) = if first then h else phsNext h (walLastHS P) := by
  cases first
  · simp only [segHdrDs, cutHdrDs, Bool.false_eq_true, ↓reduceIte]
    unfold phsNext
    split
    · rename_i hE
      unfold hsEmptyP at hE
      rw [if_pos hE]
      simp [vseHs, vseHsStep, crcType, metadataType, stateType]
    · rename_i hE
      unfold hsEmptyP at hE
      rw [if_neg hE]
      simp [vseHs, vseHsStep, crcType, metadataType, stateType, hU.state]
  · simp [segHdrDs, hdrDs, vseHs, vseHsStep, crcType, metadataType, snapshotType, stateType]

theorem vseSnaps_segsDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist),
    vseSnaps U (segsDs M md first P Ss).flatten =
      (if first ∧ Ss ≠ [] then [(W64 0, W64 0)] else []) ++ snapsOf Ss.flatten
  | _, _, [] => by simp [segsDs, snapsOf, vseSnaps]
  | first, P, S :: Ss => by
    simp only [segsDs, List.flatten_cons, vseSnaps_append, vseSnaps_hdr hU, vseSnaps_ops hU,
      vseSnaps_segsDs hU md false (P ++ S) Ss, snapsOf_append]
    cases first <;> simp

/-- The last state record over the segments, from the state `h` before them (`h` the history's last
state before them: `walLastHS P`; for a cut file any state `phsNext` maps to it). -/
theorem vseHs_segsDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist) (h : HardStateM),
    (first = true → h = walLastHS P) → (first = false → phsNext h (walLastHS P) = walLastHS P) →
    normFrom (walLastHS P) Ss.flatten = Ss.flatten →
    vseHs U h (segsDs M md first P Ss).flatten = if Ss = [] then h else walLastHS (P ++ Ss.flatten)
  | _, _, [], _, _, _, _ => by simp [segsDs, vseHs]
  | first, P, S :: Ss, h, h1, h2, hN => by
    rw [List.flatten_cons] at hN
    have hN2 := normFrom_append_fix hN
    have hlP : (walLastHS P) = P.foldl opHS hsZero := walLastHS_eq_foldl P
    have hN3 : normFrom (walLastHS (P ++ S)) Ss.flatten = Ss.flatten := by
      rw [walLastHS_eq_foldl, List.foldl_append, ← hlP]; exact hN2.2
    simp only [segsDs, List.flatten_cons, vseHs_append, vseHs_hdr hU]
    have hst : (if first then h else phsNext h (walLastHS P)) = walLastHS P := by
      cases first
      · exact h2 rfl
      · exact h1 rfl
    rw [hst, vseHs_ops hU S _ hN2.1, vseHs_segsDs hU md false (P ++ S) Ss _ (by nofun)
      (fun _ => by
        rw [show S.foldl lhsStep (walLastHS P) = walLastHS (P ++ S) by
          rw [walLastHS_eq, walLastHS_eq, List.foldl_append]]
        exact phsNext_self _) hN3]
    simp only [reduceCtorEq, ↓reduceIte]
    split
    · rename_i hSs
      subst hSs
      simp [walLastHS_eq, List.foldl_append]
    · rw [List.append_assoc]

/-! ## The collection over the history (R3-38) -/

/-- **No drop record of `R` drops the snapshot `p`** (wal.go:1097-1101: kept at `index ≤ drop.Commit`). -/
def vseKeepT (R : WalHist) (p : w64 × w64) : Bool :=
  R.all fun o => match o with
    | .drop h => decide (uint.nat p.1 ≤ uint.nat h.Commit')
    | _ => true

theorem vseKeepT_append (A B : WalHist) (p : w64 × w64) :
    vseKeepT (A ++ B) p = (vseKeepT A p && vseKeepT B p) := by
  simp [vseKeepT, List.all_append]

theorem vseKeepT_snap (R : WalHist) (m : SnapshotMetadataM) :
    vseKeepT R (m.Index', m.Term') = !walDropsAfter m R := by
  induction R with
  | nil => rfl
  | cons o R ih =>
    unfold vseKeepT walDropsAfter at *
    rw [List.all_cons, List.any_cons, ih]
    cases o with
    | drop h =>
      have e : decide (uint.nat m.Index' ≤ uint.nat h.Commit') =
          !decide (uint.nat h.Commit' < uint.nat m.Index') := by
        by_cases hc : uint.nat h.Commit' < uint.nat m.Index'
        · rw [decide_eq_true hc, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false hc, decide_eq_true (by omega)]; rfl
      dsimp only
      rw [e, Bool.not_or]
    | save h es => simp
    | snap m' al => simp

theorem vseKeepT_nil : vseKeepT [] = fun _ => true := rfl

theorem vseFilter_true (A : List (w64 × w64)) : A.filter (fun _ => true) = A :=
  List.filter_eq_self.2 (by simp)

theorem vseKeepT_cons_save (h : HardStateM) (es : List EntryM) (S : WalHist) :
    vseKeepT (.save h es :: S) = vseKeepT S := by
  funext p; simp [vseKeepT]

theorem vseKeepT_zero (R : WalHist) (t : w64) : vseKeepT R (W64 0, t) = true := by
  unfold vseKeepT
  rw [List.all_eq_true]
  intro o _
  cases o <;> simp

/-- The records of a list `ds` with no snapshot or drop record leave the collection. -/
theorem vseColl_neutral (U : WalUnmarshal) :
    ∀ (ds : List (w64 × List w8)) (A : List (w64 × w64)),
      (∀ td ∈ ds, td.1 ≠ snapshotType ∧ td.1 ≠ snapDropType) → ds.foldl (vseCollStep U) A = A
  | [], _, _ => rfl
  | td :: ds, A, h => by
    rw [List.foldl_cons]
    have h1 := h td List.mem_cons_self
    have e : vseCollStep U A td = A := by simp [vseCollStep, h1.1, h1.2]
    rw [e]
    exact vseColl_neutral U ds A (fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- **The snapshots of the live history of a concatenation**: the left part's, those the right part's
drop records keep, then the right part's. -/
theorem snapsOf_walLive_append (B : WalHist) : ∀ A : WalHist,
    snapsOf (walLive (A ++ B)) = (snapsOf (walLive A)).filter (vseKeepT B) ++ snapsOf (walLive B)
  | [] => by simp [walLive, snapsOf]
  | o :: A => by
    have ih := snapsOf_walLive_append B A
    cases o with
    | save h es =>
      simp only [List.cons_append, walLive]
      simpa [snapsOf] using ih
    | drop h =>
      simp only [List.cons_append, walLive]
      exact ih
    | snap m al =>
      simp only [List.cons_append, walLive]
      have hd : walDropsAfter m (A ++ B) = (walDropsAfter m A || walDropsAfter m B) := by
        simp [walDropsAfter, List.any_append]
      rw [hd]
      cases hA : walDropsAfter m A <;> cases hB : walDropsAfter m B <;>
        simp [snapsOf, vseKeepT_snap, hB] at ih ⊢ <;> exact ih

/-- **The collection over the operations `S`'s records**, from `A`: those of `A` no drop record of `S`
drops, then the snapshots of `S`'s live history. -/
theorem vseColl_ops {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) :
    ∀ (S : WalHist) (A : List (w64 × w64)),
      (S.flatMap (opDs M)).foldl (vseCollStep U) A = A.filter (vseKeepT S) ++ snapsOf (walLive S)
  | [], A => by simp [vseKeepT_nil, walLive, snapsOf, vseFilter_true]
  | o :: S, A => by
    rw [List.flatMap_cons, List.foldl_append]
    cases o with
    | save h es =>
      rw [vseColl_neutral U _ A (by
        intro td htd
        simp only [opDs, List.mem_append, List.mem_map] at htd
        rcases htd with ⟨e, -, rfl⟩ | htd
        · simp [entryType, snapshotType, snapDropType]
        · split at htd
          · simp at htd
          · simp only [List.mem_singleton] at htd
            subst htd
            simp [stateType, snapshotType, snapDropType]), vseColl_ops hU S A]
      simp [vseKeepT_cons_save, walLive, snapsOf]
    | snap m al =>
      have e : (opDs M (.snap m al)).foldl (vseCollStep U) A = A ++ [(m.Index', m.Term')] := by
        simp [opDs, vseCollStep, hU.snap m al]
      rw [e, vseColl_ops hU S, List.filter_append]
      have hk : vseKeepT (.snap m al :: S) = vseKeepT S := by
        funext p; simp [vseKeepT]
      rw [hk]
      simp only [walLive]
      cases hd : walDropsAfter m S <;> simp [vseKeepT_snap, hd, snapsOf]
    | drop h =>
      have e : (opDs M (.drop h)).foldl (vseCollStep U) A =
          A.filter (fun p => decide (uint.nat p.1 ≤ uint.nat h.Commit')) := by
        simp [opDs, vseCollStep, hU.drop h, snapDropType, snapshotType]
      rw [e, vseColl_ops hU S, List.filter_filter]
      have hk : vseKeepT (.drop h :: S) =
          fun p => (decide (uint.nat p.1 ≤ uint.nat h.Commit') && vseKeepT S p) := by
        funext p; simp [vseKeepT]
      rw [hk]
      simp only [walLive]
      congr 1
      congr 1
      funext p
      exact Bool.and_comm _ _

/-- The header records: `Create`'s adds the zero snapshot, a cut's nothing. -/
theorem vseColl_hdr {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (first : Bool)
    (P : WalHist) (A : List (w64 × w64)) :
    (segHdrDs M md first P).foldl (vseCollStep U) A = A ++ (if first then [(W64 0, W64 0)] else []) := by
  cases first
  · simp only [segHdrDs, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    apply vseColl_neutral
    intro td htd
    simp only [cutHdrDs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htd
    rcases htd with (rfl | rfl) | htd
    · simp [crcType, snapshotType, snapDropType]
    · simp [metadataType, snapshotType, snapDropType]
    · split at htd
      · simp at htd
      · simp only [List.mem_singleton] at htd
        subst htd
        simp [stateType, snapshotType, snapDropType]
  · simp [segHdrDs, hdrDs, vseCollStep, crcType, metadataType, snapshotType, snapDropType, hU.snap0]

/-- **The collection over the segments' records**, from `A`. -/
theorem vseColl_segsDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist) (A : List (w64 × w64)),
    (segsDs M md first P Ss).flatten.foldl (vseCollStep U) A =
      (A ++ (if first ∧ Ss ≠ [] then [(W64 0, W64 0)] else [])).filter (vseKeepT Ss.flatten) ++
        snapsOf (walLive Ss.flatten)
  | _, _, [], A => by simp [segsDs, vseKeepT_nil, walLive, snapsOf, vseFilter_true]
  | first, P, S :: Ss, A => by
    simp only [segsDs, List.flatten_cons, List.foldl_append, vseColl_hdr hU, vseColl_ops hU,
      vseColl_segsDs hU md false (P ++ S) Ss]
    have hk : vseKeepT (S ++ Ss.flatten) = fun p => (vseKeepT Ss.flatten p && vseKeepT S p) := by
      funext p; rw [vseKeepT_append, Bool.and_comm]
    rw [snapsOf_walLive_append, hk]
    simp only [List.filter_append, List.filter_filter, Bool.false_eq_true, false_and, ↓reduceIte,
      List.filter_nil, List.append_nil, ne_eq, reduceCtorEq, not_false_eq_true, and_true,
      List.append_assoc]

/-- **`validSnapshotEntries`' result on the WAL's records from the `p`-th segment on** (see the file
header): `walValidSnaps` of the history from the segment's start. -/
theorem vseOut_segs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (Ss : List WalHist)
    (p : Nat) (hp : p < Ss.length) (hk : 0 < p → (Ss.take p).flatten ≠ [])
    (hNo : normH Ss.flatten = Ss.flatten) :
    vseOut U (segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten =
      walValidSnaps Ss.flatten (Ss.take p).flatten.length := by
  have hne : Ss.drop p ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hI : Ss.flatten = (Ss.take p).flatten ++ (Ss.drop p).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hhs : vseHs U hsZero (segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten =
      walLastHS Ss.flatten := by
    rw [vseHs_segsDs hU md _ _ _ hsZero _ _ (normFrom_suffix_fix (by rw [← hI]; exact hNo)), if_neg hne, ← hI]
    · intro h0
      have hp0 : p = 0 := of_decide_eq_true h0
      subst hp0; rfl
    · intro _; exact phsNext_zero _
  have hdrop : Ss.flatten.drop (Ss.take p).flatten.length = (Ss.drop p).flatten := by
    rw [hI, List.drop_left]
  unfold vseOut vseColl walValidSnaps
  rw [hhs, vseColl_segsDs hU md, hdrop, List.filter_append]
  have h0 : ∀ (l : List (w64 × w64)), (∀ x ∈ l, x.1 = W64 0) →
      l.filter (vseKeepT (Ss.drop p).flatten) = l := by
    intro l hl
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨a, b⟩ := x
    have ha : a = W64 0 := hl _ hx
    subst ha
    exact vseKeepT_zero _ _
  rw [h0 _ (by intro x hx; split at hx <;> simp_all)]
  simp only [List.nil_append]
  congr 1
  · by_cases hp0 : p = 0
    · subst hp0
      have hSs : Ss ≠ [] := by intro h; subst h; simp at hp
      simp [hSs]
    · have hk' := hk (by omega)
      have hl : (Ss.take p).flatten.length ≠ 0 := fun h => hk' (List.eq_nil_of_length_eq_zero h)
      simp only [hp0, decide_false, Bool.false_eq_true, false_and, ↓reduceIte, if_neg hl,
        List.filter_nil]
  · unfold snapsOf
    rw [List.filter_filterMap]
    congr 1
    funext o
    cases o <;> simp [Option.filter]

/-- A torn `Save`'s trailing entry records change neither the snapshots nor the state read. -/
theorem vseOut_pend (U : WalUnmarshal) (M : WalMarshal) (ds : List (w64 × List w8)) (es : List EntryM) :
    vseOut U (ds ++ es.map (fun e => (entryType, M.encEntry e))) = vseOut U ds := by
  have hh : ∀ (l : List EntryM) h0, vseHs U h0 (l.map (fun e => (entryType, M.encEntry e))) = h0 := by
    intro l
    induction l with
    | nil => intro h0; rfl
    | cons e l ih =>
      intro h0
      unfold vseHs at ih ⊢
      simp only [List.map_cons, List.foldl_cons]
      rw [show vseHsStep U h0 (entryType, M.encEntry e) = h0 by simp [vseHsStep, entryType, stateType]]
      exact ih h0
  have hc : vseColl U (ds ++ es.map (fun e => (entryType, M.encEntry e))) = vseColl U ds := by
    unfold vseColl
    rw [List.foldl_append]
    apply vseColl_neutral
    intro td htd
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 htd
    simp [entryType, snapshotType, snapDropType]
  unfold vseOut
  rw [hc, vseHs_append, hh]

/-- **`validSnapshotEntries`' result on what its reader reads from every named segment** (the WAL's
static relation at the pin, its tail idle and not torn): `walValidSnaps` of the history from the read position. -/
theorem vseOut_running {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr)
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hnt : ¬ TailTorn C Mr d lay) :
    vseOut U ((walDecodeFiles C (lay.segs.map segImg) 0#32).recs.map (fun r => (r.typ, r.data))) =
      walValidSnaps (histM d) d.cut := by
  have hne : lay.segs ≠ [] := hab.nonempty
  have hkk : 0 < lay.segs.length := List.length_pos_iff.2 hne
  obtain ⟨hcp, hlt, hfl⟩ := hab.cuts
  obtain ⟨hcut, -⟩ := hab.cut
  have hle : ∀ b ∈ lay.cuts, b ≤ (histM d).length := fun b hb => cut_le_length (hcp b hb)
  obtain ⟨es, -, hrun⟩ := walReadFiles_running_nt hC hab hex hwr 0 hkk hnt
  rw [List.drop_zero, Nat.add_zero] at hrun
  rw [hrun, List.map_append, chainRecs_map]
  unfold pendDs
  rw [vseOut_pend]
  generalize hSs : segsOf (histM d) lay.cuts = Ss at *
  have hSsl : Ss.length = lay.cuts.length + 1 := by rw [← hSs]; simp [segsOf]
  have hflat : Ss.flatten = histM d := by
    rw [← hSs]; exact segsOf_flatten _ _ (hlt.imp Nat.le_of_lt) hle
  have hp : lay.first < Ss.length := by omega
  have hk := length_flatten_take_segsOf (I := histM d) hlt hle (p := lay.first) (by omega)
  rw [hSs] at hk
  have hk0 : 0 < lay.first → (Ss.take lay.first).flatten ≠ [] := by
    intro hp0 hnil
    have h0 := congrArg List.length hnil
    rw [hk, List.length_nil] at h0
    obtain ⟨q, hq⟩ : ∃ q, lay.first = q + 1 := ⟨lay.first - 1, by omega⟩
    have hq' : q < lay.cuts.length := by omega
    rw [hq, segStart_succ hq'] at h0
    have := hab.cutPos _ (List.getElem_mem hq')
    omega
  have hout := vseOut_segs hU d.metadata Ss lay.first hp hk0 (by
    rw [hflat]; exact normFrom_idem _ _)
  rw [hflat, hk, ← hcut] at hout
  rw [← hout]
  congr 1
  by_cases hp0 : lay.first = 0
  · rw [hp0]
    simp only [List.take_zero, List.drop_zero, decide_true, List.flatten_nil]
    have h0 : (recsOfSegs C Mr d.metadata []).length = 0 := by simp [recsOfSegs, segsDs, chainRecs]
    rw [h0, List.drop_zero, recsOfSegs_map]
  · have hpre : Ss.take lay.first ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this; omega
    have e := recsOfSegs_drop_map C Mr d.metadata hpre (Ss.drop lay.first)
    rw [List.take_append_drop] at e
    rw [e, decide_eq_false hp0]

/-! ## The decode loop's invariant -/

/-- **The decode loop's pure invariant** (`RdLoop` without `ReadAll`'s fold): from the reader's start
`R0`, the records `acc` handled, the decoder at `(fs, off, c)`. -/
structure VsLoop (C : WalCodec) (R0 : DecOut) (acc : List WalRec) (fs : List (List w8)) (off : Nat)
    (c : w32) : Prop where
  recs : R0.recs = acc ++ (rdRest C fs off c).recs
  stop : R0.stop = (rdRest C fs off c).stop

theorem vsLoop_start (C : WalCodec) (fs : List (List w8)) :
    VsLoop C (rdRest C fs 0 0#32) [] fs 0 0#32 := ⟨rfl, rfl⟩

/-- **A record step** (the reader accepts `r`). -/
theorem vsLoop_ok {C : WalCodec} {R0 : DecOut} {acc : List WalRec} {fs fs' : List (List w8)}
    {off off' : Nat} {c c' : w32} {r : WalRec} (hL : VsLoop C R0 acc fs off c)
    (h : goDecode C fs off c = .ok r fs' off' c') (hok : ¬ (r.typ = crcType ∧ crcRecBad c' r)) :
    r ∈ R0.recs ∧ VsLoop C R0 (acc ++ [r]) fs' off' (rdCrc c' r) := by
  have he := rdRest_ok h hok
  have hrecs : R0.recs = (acc ++ [r]) ++ (rdRest C fs' off' (rdCrc c' r)).recs := by
    rw [hL.recs, he]; simp
  refine ⟨?_, hrecs, ?_⟩
  · rw [hrecs]; simp
  · rw [hL.stop, he]

/-- **A stop**: the reader read exactly the records handled. -/
theorem vsLoop_stop {C : WalCodec} {R0 : DecOut} {acc : List WalRec} {fs fs' : List (List w8)}
    {off off' : Nat} {c c' : w32} {s' : WalStop} (hL : VsLoop C R0 acc fs off c)
    (h : goDecode C fs off c = .stop s' fs' off' c') : R0.recs = acc := by
  obtain ⟨h1, -, -⟩ := rdRest_stop h
  rw [hL.recs, h1, List.append_nil]

/-- The records handled are among the reader's. -/
theorem vsLoop_sub {C : WalCodec} {R0 : DecOut} {acc : List WalRec} {fs : List (List w8)}
    {off : Nat} {c : w32} (hL : VsLoop C R0 acc fs off c) : acc <+: R0.recs := by
  rw [hL.recs]; exact List.prefix_append _ _

end pure

end WalFs
end EtcdGrove
end Perennial
