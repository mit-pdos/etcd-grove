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

/-! ## An empty state record of the target (the premise fix, TORN-6) -/

/-- **An empty state record**: a state record whose state is empty (`Save` of entries while the running state was
empty writes one, `opDs`, `normOp`). The reader takes it as its last state (`vseHsStep`); `walLastHS` ignores it. -/
def EmptySt (U : WalUnmarshal) (td : w64 × List w8) : Prop :=
  td.1 = stateType ∧ ∃ h, U.decState td.2 = some h ∧ hsEmptyP h

/-- **A record of `normOp p o'`, classified**: neutral, the one record of a `TornOp` that is `normOp p o'` up to its
entries, or an empty state record, written only when the state it was written after, `p`, is empty. -/
theorem vseRec_of_normOp {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) {td : w64 × List w8}
    {p : HardStateM} {o' : WalOp} (hm : td ∈ opDs M (normOp p o')) :
    VseNeutral td ∨ (∃ o, TornOp o ∧ walOpVse o = walOpVse (normOp p o') ∧ opDs M o = [td]) ∨
      (EmptySt U td ∧ hsEmptyP p) := by
  by_cases hE : EmptySt U td
  · right; right
    refine ⟨hE, ?_⟩
    obtain ⟨ht, h, hd, he⟩ := hE
    cases o' with
    | save h0 es =>
      by_cases hc : es ≠ [] ∧ hsEmptyP h0
      · simp only [normOp, if_pos hc] at hm
        simp only [opDs, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨e, -, rfl⟩ | hm
        · simp [entryType, stateType] at ht
        · split at hm
          · simp at hm
          · simp only [List.mem_singleton] at hm
            subst hm
            rw [hU.state p] at hd
            cases hd; exact he
      · simp only [normOp, if_neg hc] at hm
        simp only [opDs, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨e, -, rfl⟩ | hm
        · simp [entryType, stateType] at ht
        · split at hm
          · simp at hm
          · rename_i hn
            simp only [List.mem_singleton] at hm
            subst hm
            rw [hU.state h0] at hd
            cases hd
            exfalso
            exact hn ⟨Classical.byContradiction fun hes => hc ⟨hes, he⟩, he⟩
    | snap m al =>
      simp only [normOp, opDs, List.mem_singleton] at hm
      subst hm; simp [snapshotType, stateType] at ht
    | drop h0 =>
      simp only [normOp, opDs, List.mem_singleton] at hm
      subst hm; simp [snapDropType, stateType] at ht
  · rcases vseRec_of_recOfOp hU hm (fun ht h hd he => hE ⟨ht, h, hd, he⟩) with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- A state record moves the reader's state to its own, whatever the state before (given it decodes). -/
theorem vseHsStep_state (U : WalUnmarshal) (h h' : HardStateM) {td : w64 × List w8} (ht : td.1 = stateType)
    (hd : U.decState td.2 = some h') : vseHsStep U h td = h' := by
  simp [vseHsStep, ht, hd]

theorem vseHsStep_nonstate (U : WalUnmarshal) (h : HardStateM) {td : w64 × List w8} (ht : td.1 ≠ stateType) :
    vseHsStep U h td = h := by
  simp [vseHsStep, ht]

theorem vseCollStep_state (U : WalUnmarshal) (A : List (w64 × w64)) {td : w64 × List w8} (ht : td.1 = stateType) :
    vseCollStep U A td = A := by
  have h1 : td.1 ≠ snapshotType := by rw [ht]; simp [stateType, snapshotType]
  have h2 : td.1 ≠ snapDropType := by rw [ht]; simp [stateType, snapDropType]
  simp [vseCollStep, h1, h2]

theorem vseColl_filter_nonstate (U : WalUnmarshal) :
    ∀ (R : List (w64 × List w8)) (A : List (w64 × w64)),
      (R.filter (fun td => decide (td.1 ≠ stateType))).foldl (vseCollStep U) A = R.foldl (vseCollStep U) A
  | [], _ => rfl
  | td :: R, A => by
    by_cases ht : td.1 = stateType
    · rw [List.filter_cons_of_neg (by simp [ht]), List.foldl_cons, vseCollStep_state U A ht]
      exact vseColl_filter_nonstate U R A
    · rw [List.filter_cons_of_pos (by simp [ht]), List.foldl_cons, List.foldl_cons]
      exact vseColl_filter_nonstate U R _

theorem vseHs_nonstate (U : WalUnmarshal) :
    ∀ (R : List (w64 × List w8)) (h : HardStateM), (∀ td ∈ R, td.1 ≠ stateType) → R.foldl (vseHsStep U) h = h
  | [], _, _ => rfl
  | td :: R, h, hR => by
    rw [List.foldl_cons, vseHsStep_nonstate U h (hR td List.mem_cons_self)]
    exact vseHs_nonstate U R h (fun t ht => hR t (List.mem_cons_of_mem _ ht))

/-- **The records past the head without their empty state records**: the same collected snapshots, and the same
last commit from any start that is empty when one of them is there (the reader's last state is an empty
one, or the last non-empty one). -/
theorem vseRest_dropEmpty {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (Q : WalOp → Prop) :
    ∀ (rest : List (w64 × List w8)),
      (∀ td ∈ rest, VseNeutral td ∨ (∃ o, TornOp o ∧ Q o ∧ opDs M o = [td]) ∨ EmptySt U td) →
      ∃ rest' : List (w64 × List w8), (∀ td ∈ rest', VseNeutral td ∨ ∃ o, TornOp o ∧ Q o ∧ opDs M o = [td]) ∧
        (∀ A, rest.foldl (vseCollStep U) A = rest'.foldl (vseCollStep U) A) ∧
        (∀ h, ((∃ td ∈ rest, EmptySt U td) → hsEmptyP h) →
          (rest.foldl (vseHsStep U) h).Commit' = (rest'.foldl (vseHsStep U) h).Commit') := by
  intro rest
  obtain ⟨R, rfl⟩ : ∃ R, rest = R.reverse := ⟨rest.reverse, by simp⟩
  induction R with
  | nil => intro _; exact ⟨[], by simp, fun _ => rfl, fun _ _ => rfl⟩
  | cons td R ih =>
    intro hr
    rw [List.reverse_cons] at hr ⊢
    generalize R.reverse = L at ih hr ⊢
    have hrL : ∀ t ∈ L, VseNeutral t ∨ (∃ o, TornOp o ∧ Q o ∧ opDs M o = [t]) ∨ EmptySt U t :=
      fun t ht => hr t (List.mem_append_left _ ht)
    rcases hr td (List.mem_append_right _ List.mem_cons_self) with hn | ⟨o, ho, hq, hd⟩ | hE
    · obtain ⟨L', hL', hc, hh⟩ := ih hrL
      refine ⟨L' ++ [td], ?_, fun A => ?_, fun h hh0 => ?_⟩
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hL' t ht
        · rw [List.mem_singleton.1 ht]; exact .inl hn
      · rw [List.foldl_append, List.foldl_append, hc A]
      · rw [List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, vseHsStep_neutral U _ hn]
        refine hh h (fun ⟨t, ht, he⟩ => hh0 ⟨t, List.mem_append_left _ ht, he⟩)
    · obtain ⟨L', hL', hc, hh⟩ := ih hrL
      refine ⟨L' ++ [td], ?_, fun A => ?_, fun h hh0 => ?_⟩
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hL' t ht
        · rw [List.mem_singleton.1 ht]; exact .inr ⟨o, ho, hq, hd⟩
      · rw [List.foldl_append, List.foldl_append, hc A]
      · rw [List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        by_cases ht : td.1 = stateType
        · -- the state record of a `TornOp`: the reader's state is its own, whatever the start
          obtain ⟨h', hd'⟩ : ∃ h', U.decState td.2 = some h' := by
            cases o with
            | save hs es =>
              obtain ⟨rfl, hne⟩ := ho
              simp only [opDs, List.map_nil, List.nil_append] at hd
              split at hd
              · simp at hd
              · simp only [List.cons.injEq, and_true] at hd
                subst hd; exact ⟨hs, hU.state hs⟩
            | snap m al =>
              simp only [opDs, List.cons.injEq, and_true] at hd
              subst hd; simp [snapshotType, stateType] at ht
            | drop hs =>
              simp only [opDs, List.cons.injEq, and_true] at hd
              subst hd; simp [snapDropType, stateType] at ht
          rw [vseHsStep_state U _ h' ht hd', vseHsStep_state U _ h' ht hd']
        · rw [vseHsStep_nonstate U _ ht, vseHsStep_nonstate U _ ht]
          refine hh h (fun ⟨t, ht', he⟩ => hh0 ⟨t, List.mem_append_left _ ht', he⟩)
    · -- an empty state record: the reader's last state is empty, as it is with no state record at all
      refine ⟨L.filter (fun t => decide (t.1 ≠ stateType)), ?_, fun A => ?_, fun h hh0 => ?_⟩
      · intro t ht
        obtain ⟨htL, hts⟩ := List.mem_filter.1 ht
        rcases hrL t htL with h1 | h1 | ⟨h1, -⟩
        · exact .inl h1
        · exact .inr h1
        · exact absurd h1 (of_decide_eq_true hts)
      · rw [List.foldl_append, vseColl_filter_nonstate U L A]
        simp only [List.foldl_cons, List.foldl_nil, vseCollStep_state U _ hE.1]
      · have he : hsEmptyP h := hh0 ⟨td, List.mem_append_right _ List.mem_cons_self, hE⟩
        obtain ⟨h', hd', he'⟩ := hE.2
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, vseHsStep_state U _ h' hE.1 hd']
        rw [vseHs_nonstate U _ h (fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2)]
        rw [he'.2.2, he.2.2]

/-- **`validSnapshotEntries`' fold on a torn tail, with empty state records** (`vseOut_torn` generalized): the
records past the head may also be empty state records, when the history's last state is empty (`hE`: such a
record is written only after an empty running state, `vseRec_of_normOp`, and the history is a prefix of what it
was written after). -/
theorem vseOut_tornE {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) (Ss : List WalHist)
    (p : Nat) (hp : p < Ss.length) (hk : 0 < p → (Ss.take p).flatten ≠ [])
    (hNo : normH Ss.flatten = Ss.flatten) (es : List EntryM) (rest : List (w64 × List w8))
    (Q : WalOp → Prop)
    (hr : ∀ td ∈ rest, VseNeutral td ∨ (∃ o, TornOp o ∧ Q o ∧ opDs M o = [td]) ∨ EmptySt U td)
    (hE : (∃ td ∈ rest, EmptySt U td) → hsEmptyP (walLastHS Ss.flatten)) :
    ∃ os : WalHist, (∀ o ∈ os, TornOp o ∧ Q o) ∧
      vseOut U ((segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten ++
        es.map (fun e => (entryType, M.encEntry e)) ++ rest) =
        walValidSnaps (Ss.flatten ++ os) (Ss.take p).flatten.length := by
  obtain ⟨rest', hr', hc, hh⟩ := vseRest_dropEmpty hU Q rest hr
  obtain ⟨os, hos, heq⟩ := vseOut_torn hU md Ss p hp hk hNo es rest' Q hr'
  refine ⟨os, hos, ?_⟩
  rw [← heq]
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
  have hph : ∀ h, (es.map (fun e => (entryType, M.encEntry e))).foldl (vseHsStep U) h = h := by
    intro h
    apply vseHs_nonstate
    intro td htd
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 htd
    simp [entryType, stateType]
  generalize hX : (segsDs M md (decide (p = 0)) (Ss.take p).flatten (Ss.drop p)).flatten = X at hhs ⊢
  unfold vseOut vseColl vseHs at *
  simp only [List.foldl_append, hph, hc]
  rw [hh _ (fun h => by rw [hhs]; exact hE h)]

end pure

end WalFs
end EtcdGrove
end Perennial

end
