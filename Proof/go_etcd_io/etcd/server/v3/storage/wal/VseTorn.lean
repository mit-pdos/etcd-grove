/- Lean-first (no Rocq counterpart).

# `validSnapshotEntries`' fold on a torn tail, pure (TORN step 4, `notes/torn-wal.md`)

On a torn tail the reader reads the records of the history's segments, a pending entry run, then records
past the torn head: each of type 0, or a record of the target, which `TgtPre` says is a record of one of the
pre-crash history's operations, written after some state (`RecOfOp`). `validSnapshotEntries` looks only at
state, snapshot and drop records (`vseHsStep`, `vseCollStep`); such a record of the target is the one record
of an operation that `normOp` leaves alone (`TornOp`: a state record's `save` with no entries, a snapshot, a
drop), so the fold is `walValidSnaps` of the history extended by those operations (`vseOut_torn`), each the
one it came from up to its entries (`walOpVse`, the comparison the ledger amendment pre-approved: against
the operation normalized, `normOp p o'`).

One premise is not yet carried by `TgtPre`: a state record of the target holds a non-empty state
(`vseRec_of_recOfOp`'s `hne`). An empty one (the state record of a `Save` of entries written while the running
state was empty) makes the reader's last state the empty one, which no operation of the history does
(`phsNext` ignores an empty state); since `TgtPre` keeps membership only, not the order or the state the
record was written after, it cannot exclude it (`notes/torn-wal.md`, "Step 4").
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VsePure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Abs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **An operation a torn tail's record stands for**: a state record's `save` (no entries, a non-empty
state), a snapshot, a drop. -/
def TornOp : WalOp → Prop
  | .save h es => es = [] ∧ ¬ hsEmptyP h
  | .snap _ _ => True
  | .drop _ => True

/-- **What `validSnapshotEntries` reads of an operation**: a `save`'s entries forgotten. -/
def walOpVse : WalOp → WalOp
  | .save h _ => .save h []
  | o => o

theorem tornOp_norm {o : WalOp} (ho : TornOp o) (p : HardStateM) : normOp p o = o := by
  cases o with
  | save h es =>
    obtain ⟨rfl, -⟩ := ho
    simp [normOp]
  | snap m al => rfl
  | drop h => rfl

theorem normFrom_tornOps : ∀ (os : WalHist), (∀ o ∈ os, TornOp o) → ∀ p, normFrom p os = os
  | [], _, _ => rfl
  | o :: os, h, p => by
    simp only [normFrom, List.cons.injEq]
    exact ⟨tornOp_norm (h o List.mem_cons_self) p,
      normFrom_tornOps os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) _⟩

/-- A record `validSnapshotEntries` ignores (`vseHsStep`, `vseCollStep`). -/
def VseNeutral (td : w64 × List w8) : Prop :=
  td.1 ≠ stateType ∧ td.1 ≠ snapshotType ∧ td.1 ≠ snapDropType

theorem vseHsStep_neutral (U : WalUnmarshal) (h : HardStateM) {td : w64 × List w8} (hn : VseNeutral td) :
    vseHsStep U h td = h := by
  simp [vseHsStep, hn.1]

theorem vseCollStep_neutral (U : WalUnmarshal) (A : List (w64 × w64)) {td : w64 × List w8}
    (hn : VseNeutral td) : vseCollStep U A td = A := by
  simp [vseCollStep, hn.2.1, hn.2.2]

/-- **The records past the head, as operations** (step (i)-(ii) of the plan): records each neutral or the one
record of a `TornOp` with `Q` fold as those operations' records. -/
theorem vseFold_rest {U : WalUnmarshal} {M : WalMarshal} (Q : WalOp → Prop) :
    ∀ (rest : List (w64 × List w8)),
      (∀ td ∈ rest, VseNeutral td ∨ ∃ o, TornOp o ∧ Q o ∧ opDs M o = [td]) →
      ∃ os : WalHist, (∀ o ∈ os, TornOp o ∧ Q o) ∧
        (∀ A, rest.foldl (vseCollStep U) A = (os.flatMap (opDs M)).foldl (vseCollStep U) A) ∧
        (∀ h, rest.foldl (vseHsStep U) h = (os.flatMap (opDs M)).foldl (vseHsStep U) h)
  | [], _ => ⟨[], by simp, fun _ => rfl, fun _ => rfl⟩
  | td :: rest, hr => by
    obtain ⟨os, hos, hc, hh⟩ := vseFold_rest Q rest (fun t ht => hr t (List.mem_cons_of_mem _ ht))
    rcases hr td List.mem_cons_self with hn | ⟨o, ho, hq, hd⟩
    · refine ⟨os, hos, fun A => ?_, fun h => ?_⟩
      · rw [List.foldl_cons, vseCollStep_neutral U A hn]; exact hc A
      · rw [List.foldl_cons, vseHsStep_neutral U h hn]; exact hh h
    · refine ⟨o :: os, ?_, fun A => ?_, fun h => ?_⟩
      · intro o' ho'
        rcases List.mem_cons.1 ho' with rfl | ho'
        · exact ⟨ho, hq⟩
        · exact hos o' ho'
      · rw [List.flatMap_cons, hd, List.foldl_cons, List.singleton_append, List.foldl_cons]; exact hc _
      · rw [List.flatMap_cons, hd, List.foldl_cons, List.singleton_append, List.foldl_cons]; exact hh _

/-- **A record of the target, as an operation** (step (i)): a record of `normOp p o'` is neutral (an entry
record) or the one record of a `TornOp` that is `normOp p o'` up to its entries, given a state record's state
is not empty (`hne`). -/
theorem vseRec_of_recOfOp {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) {td : w64 × List w8}
    {o' : WalOp} (hm : td ∈ opDs M o')
    (hne : td.1 = stateType → ∀ h, U.decState td.2 = some h → ¬ hsEmptyP h) :
    VseNeutral td ∨ ∃ o, TornOp o ∧ walOpVse o = walOpVse o' ∧ opDs M o = [td] := by
  cases o' with
  | save h es =>
    simp only [opDs, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨e, -, rfl⟩ | hm
    · left; simp [VseNeutral, entryType, stateType, snapshotType, snapDropType]
    · split at hm
      · simp at hm
      · simp only [List.mem_singleton] at hm
        subst hm
        have hE : ¬ hsEmptyP h := hne rfl h (hU.state h)
        right
        refine ⟨.save h [], ⟨rfl, hE⟩, rfl, ?_⟩
        simp [opDs, hE]
  | snap m al =>
    simp only [opDs, List.mem_singleton] at hm
    subst hm
    exact .inr ⟨.snap m al, trivial, rfl, rfl⟩
  | drop h =>
    simp only [opDs, List.mem_singleton] at hm
    subst hm
    exact .inr ⟨.drop h, trivial, rfl, rfl⟩

/-- A type-0 record (a torn record the reader accepts, `RestEnc`) is neutral. -/
theorem vseNeutral_zero (d : List w8) : VseNeutral (0#64, d) := by
  simp [VseNeutral, stateType, snapshotType, snapDropType]

/-- The last segment extended by operations: its records then theirs. -/
theorem segsDs_extendLast (M : WalMarshal) (md : List w8) (first : Bool) (P : WalHist) (A : List WalHist)
    (S os : WalHist) :
    (segsDs M md first P (A ++ [S ++ os])).flatten =
      (segsDs M md first P (A ++ [S])).flatten ++ os.flatMap (opDs M) := by
  rw [segsDs_append, segsDs_append]
  simp [segsDs, List.flatMap_append]

/-- **`validSnapshotEntries`' result on the segments' records then operations' records** (step (iii)):
`walValidSnaps` of the history extended by the operations. -/
theorem vseOut_segsOps {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (Ss : List WalHist)
    (p : Nat) (hp : p < Ss.length) (hk : 0 < p → (Ss.take p).flatten ≠ [])
    (hNo : normH Ss.flatten = Ss.flatten) (os : WalHist) (hos : ∀ o ∈ os, TornOp o) :
    vseOut U ((segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten ++ os.flatMap (opDs M)) =
      walValidSnaps (Ss.flatten ++ os) (Ss.take p).flatten.length := by
  have hne0 : Ss.drop p ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨R, hR⟩ : ∃ R, Ss.drop p = R := ⟨_, rfl⟩
  have hne : R ≠ [] := hR ▸ hne0
  rw [hR]
  have hRe : R = R.dropLast ++ [R.getLast hne] := (List.dropLast_concat_getLast hne).symm
  have hSs : Ss = Ss.take p ++ R := by rw [← hR, List.take_append_drop]
  have htl : (Ss.take p).length = p := by rw [List.length_take]; omega
  have htake : (Ss.take p ++ (R.dropLast ++ [R.getLast hne ++ os])).take p = Ss.take p :=
    List.take_left' htl
  have hdrop : (Ss.take p ++ (R.dropLast ++ [R.getLast hne ++ os])).drop p = R.dropLast ++ [R.getLast hne ++ os] :=
    List.drop_left' htl
  have hflat : (Ss.take p ++ (R.dropLast ++ [R.getLast hne ++ os])).flatten = Ss.flatten ++ os := by
    conv => rhs; rw [hSs, hRe]
    simp [List.flatten_append, List.append_assoc]
  have hlen : p < (Ss.take p ++ (R.dropLast ++ [R.getLast hne ++ os])).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hNo' : normH (Ss.take p ++ (R.dropLast ++ [R.getLast hne ++ os])).flatten =
      (Ss.take p ++ (R.dropLast ++ [R.getLast hne ++ os])).flatten := by
    rw [hflat, normH_append, hNo, normFrom_tornOps os hos]
  have h := vseOut_segs hU md _ p hlen (by rw [htake]; exact hk) hNo'
  rw [htake, hdrop, hflat] at h
  rw [← h, segsDs_extendLast]
  conv => lhs; rw [hRe]

/-- **`validSnapshotEntries`' fold on a torn tail** (the plan's step 4): on the segments' records, a pending
entry run, then records each neutral or the one record of a `TornOp` with `Q`, the result is `walValidSnaps`
of the history extended by such operations. -/
theorem vseOut_torn {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (Ss : List WalHist)
    (p : Nat) (hp : p < Ss.length) (hk : 0 < p → (Ss.take p).flatten ≠ [])
    (hNo : normH Ss.flatten = Ss.flatten) (es : List EntryM) (rest : List (w64 × List w8))
    (Q : WalOp → Prop) (hr : ∀ td ∈ rest, VseNeutral td ∨ ∃ o, TornOp o ∧ Q o ∧ opDs M o = [td]) :
    ∃ os : WalHist, (∀ o ∈ os, TornOp o ∧ Q o) ∧
      vseOut U ((segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten ++
        es.map (fun e => (entryType, M.encEntry e)) ++ rest) =
        walValidSnaps (Ss.flatten ++ os) (Ss.take p).flatten.length := by
  obtain ⟨os, hos, hc, hh⟩ := vseFold_rest (U := U) (M := M) Q rest hr
  refine ⟨os, hos, ?_⟩
  rw [← vseOut_segsOps hU md Ss p hp hk hNo os (fun o ho => (hos o ho).1)]
  generalize (segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten = X
  have hpn : ∀ td ∈ es.map (fun e => (entryType, M.encEntry e)), VseNeutral td := by
    intro td htd
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 htd
    simp [VseNeutral, entryType, stateType, snapshotType, snapDropType]
  have hpc : ∀ A, (es.map (fun e => (entryType, M.encEntry e))).foldl (vseCollStep U) A = A := by
    intro A
    apply vseColl_neutral
    intro td htd; exact ⟨(hpn td htd).2.1, (hpn td htd).2.2⟩
  have hph : ∀ h, (es.map (fun e => (entryType, M.encEntry e))).foldl (vseHsStep U) h = h := by
    intro h
    induction es generalizing h with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.foldl_cons, vseHsStep_neutral U h (hpn _ List.mem_cons_self)]
      exact ih (fun td htd => hpn td (List.mem_cons_of_mem _ htd)) (fun A => by
        rw [vseColl_neutral U _ A (fun td htd =>
          ⟨(hpn td (List.mem_cons_of_mem _ htd)).2.1, (hpn td (List.mem_cons_of_mem _ htd)).2.2⟩)]) h
  unfold vseOut vseColl vseHs
  simp only [List.foldl_append, hpc, hph, hc, hh]

end pure

end WalFs
end EtcdGrove
end Perennial

end
