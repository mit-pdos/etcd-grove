/- Lean-first (no Rocq counterpart).

# `ReadAll`'s handle, the index bounds (W3/W5 of `notes/wal-fsext-plan.md`, twenty-seventh session)

What `walOpenWF`'s `walHandleIn` needs of `w.enti`/`w.snapi` after the loop (obligation (d)), pure, over
the records' `(type, data)` (`raIdxT`, `raIdx`'s step on them):

* `raIdxT_snap_le`: `w.snapi` is at least every snapshot record's index read; `entG_le`: `w.enti` at
  least the last entry record's index (`entG`, the entries' fold of `walLastIdx`);
* `segsDs_entG`, `snap_mem_segsDs`: on the records of segments, those folds are the operations';
* `readAll_idxD`: the history's `walLastIdx` and `walMaxSnapIdx` below the indices, given the
  operations before the read below `w.snapi`; with no index `2^64 - 1` in the history
  (`walHasMaxIdx`, the invariant's `WalsBounded`), `max(enti, snapi) + 1 < 2^64`;
* `raStep_matched`: a matched start has its snapshot record among those read.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllWFPure

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Fs WalEnc go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `raIdx`'s step on a record's `(type, data)`. -/
def raIdxT (U : WalUnmarshal) (s : w64 × w64) (ix : w64 × w64) (td : w64 × List w8) : w64 × w64 :=
  raIdx U s ix ⟨td.1, 0#32, td.2⟩

theorem foldl_raIdx_map (U : WalUnmarshal) (s : w64 × w64) :
    ∀ (L : List WalRec) (ix : w64 × w64),
      L.foldl (raIdx U s) ix = (L.map (fun r => (r.typ, r.data))).foldl (raIdxT U s) ix
  | [], _ => rfl
  | r :: L, ix => by
    simp only [List.foldl_cons, List.map_cons]
    exact foldl_raIdx_map U s L _

/-- The entries' fold of `walLastIdx` on records: an entry record sets it to its index. -/
def entG (U : WalUnmarshal) (v : Nat) (td : w64 × List w8) : Nat :=
  if td.1 = entryType then
    match U.decEntry td.2 with
    | some e => uint.nat e.Index'
    | none => v
  else v

theorem raIdxT_snd_mono (U : WalUnmarshal) (s : w64 × w64) (ix : w64 × w64) (td : w64 × List w8) :
    uint.nat ix.2 ≤ uint.nat (raIdxT U s ix td).2 := by
  unfold raIdxT raIdx
  simp only
  split
  · split <;> simp
  · split
    · split
      · simp only
        split <;> omega
      · simp
    · simp

/-- **`w.snapi` is at least every snapshot record's index read** (and its start). -/
theorem raIdxT_snap_le (U : WalUnmarshal) (s : w64 × w64) :
    ∀ (L : List (w64 × List w8)) (ix : w64 × w64),
      uint.nat ix.2 ≤ uint.nat (L.foldl (raIdxT U s) ix).2 ∧
      ∀ td ∈ L, td.1 = snapshotType → ∀ p, U.decSnap td.2 = some p →
        uint.nat p.1 ≤ uint.nat (L.foldl (raIdxT U s) ix).2
  | [], ix => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | td :: L, ix => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := raIdxT_snap_le U s L (raIdxT U s ix td)
    refine ⟨Nat.le_trans (raIdxT_snd_mono U s ix td) h1, fun td' htd' ht p hp => ?_⟩
    rcases List.mem_cons.1 htd' with rfl | htd'
    · refine Nat.le_trans ?_ h1
      have hne : td'.1 ≠ entryType := by rw [ht]; decide
      unfold raIdxT raIdx
      simp only [if_neg hne, if_pos ht, hp]
      split <;> omega
    · exact h2 td' htd' ht p hp

/-- **`w.enti` is at least the last entry record's index read**. -/
theorem entG_le (U : WalUnmarshal) (s : w64 × w64) :
    ∀ (L : List (w64 × List w8)) (ix : w64 × w64) (v : Nat), v ≤ uint.nat ix.1 →
      L.foldl (entG U) v ≤ uint.nat (L.foldl (raIdxT U s) ix).1
  | [], _, _, h => h
  | td :: L, ix, v, h => by
    simp only [List.foldl_cons]
    apply entG_le U s L
    unfold entG raIdxT raIdx
    simp only
    by_cases he : td.1 = entryType
    · rw [if_pos he, if_pos he]
      cases U.decEntry td.2 <;> simp [h]
    · rw [if_neg he, if_neg he]
      split
      · split
        · simp only; split <;> omega
        · exact h
      · exact h

/-- The entries' fold from any start is at most the start or the fold from another. -/
theorem entG_start (U : WalUnmarshal) :
    ∀ (L : List (w64 × List w8)) (v w : Nat), L.foldl (entG U) v ≤ max v (L.foldl (entG U) w)
  | [], v, w => Nat.le_max_left _ _
  | td :: L, v, w => by
    simp only [List.foldl_cons]
    by_cases he : td.1 = entryType
    · unfold entG
      rw [if_pos he, if_pos he]
      cases U.decEntry td.2 with
      | none => exact entG_start U L v w
      | some e => exact Nat.le_max_right _ _
    · unfold entG
      rw [if_neg he, if_neg he]
      exact entG_start U L v w

/-- The entries' fold of `walLastIdx` on operations. -/
def lastEntF (x : Nat) (o : WalOp) : Nat :=
  match o with
  | .save _ es => (es.getLast?.map (fun e => uint.nat e.Index')).getD x
  | .snap _ _ => x
  | .drop _ => x

theorem walLastIdx_eq (P : WalHist) :
    walLastIdx P = max (P.foldl lastEntF 0) (walMaxSnapIdx P) := rfl

theorem entG_entries {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) :
    ∀ (es : List EntryM) (v : Nat),
      (es.map (fun e => (entryType, M.encEntry e))).foldl (entG U) v =
        (es.getLast?.map (fun e => uint.nat e.Index')).getD v
  | [], v => rfl
  | e :: es, v => by
    simp only [List.map_cons, List.foldl_cons]
    have h1 : entG U v (entryType, M.encEntry e) = uint.nat e.Index' := by
      unfold entG; simp [hU.entry e]
    rw [h1, entG_entries hU es, List.getLast?_cons]
    cases es.getLast? <;> rfl

theorem entG_nonEntry (U : WalUnmarshal) :
    ∀ (L : List (w64 × List w8)) (v : Nat), (∀ td ∈ L, td.1 ≠ entryType) → L.foldl (entG U) v = v
  | [], _, _ => rfl
  | td :: L, v, h => by
    simp only [List.foldl_cons]
    have h1 : entG U v td = v := by unfold entG; rw [if_neg (h td (List.mem_cons_self ..))]
    rw [h1]
    exact entG_nonEntry U L v (fun td' h' => h td' (List.mem_cons_of_mem _ h'))

theorem entG_opDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (o : WalOp) (v : Nat) :
    (opDs M o).foldl (entG U) v = lastEntF v o := by
  cases o with
  | save h es =>
    simp only [opDs, List.foldl_append, lastEntF]
    rw [entG_entries hU es]
    apply entG_nonEntry
    intro td htd
    split at htd
    · cases htd
    · simp only [List.mem_singleton] at htd; subst htd; exact (by simp [entryType, stateType, snapshotType, metadataType, crcType])
  | snap m al =>
    simp only [opDs, List.foldl_cons, List.foldl_nil, lastEntF]
    unfold entG; rw [if_neg (by simp [entryType, stateType, snapshotType, metadataType, crcType])]
  | drop h =>
    simp only [opDs, List.foldl_cons, List.foldl_nil, lastEntF]
    unfold entG; rw [if_neg (by simp [entryType, snapDropType])]

theorem entG_hdr (M : WalMarshal) (U : WalUnmarshal) (md : List w8) (first : Bool) (P : WalHist)
    (v : Nat) : (segHdrDs M md first P).foldl (entG U) v = v := by
  apply entG_nonEntry
  intro td htd
  unfold segHdrDs at htd
  split at htd
  · simp only [hdrDs, List.mem_cons, List.not_mem_nil, or_false] at htd
    rcases htd with rfl | rfl | rfl <;> exact (by simp [entryType, stateType, snapshotType, metadataType, crcType])
  · simp only [cutHdrDs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htd
    rcases htd with (rfl | rfl) | htd
    · exact (by simp [entryType, stateType, snapshotType, metadataType, crcType])
    · exact (by simp [entryType, stateType, snapshotType, metadataType, crcType])
    · split at htd
      · cases htd
      · simp only [List.mem_singleton] at htd; subst htd; exact (by simp [entryType, stateType, snapshotType, metadataType, crcType])

/-- **On the records of segments, the entries' fold is the operations'**. -/
theorem segsDs_entG {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist) (v : Nat),
      (segsDs M md first P Ss).flatten.foldl (entG U) v = Ss.flatten.foldl lastEntF v
  | _, _, [], v => rfl
  | first, P, S :: Ss, v => by
    simp only [segsDs, List.flatten_cons, List.foldl_append, entG_hdr]
    rw [segsDs_entG hU md false (P ++ S) Ss]
    congr 1
    clear Ss
    induction S generalizing v with
    | nil => rfl
    | cons o S ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      rw [entG_opDs hU o v, ih]

/-- **Every snapshot operation's record is among the segments' records**. -/
theorem snap_mem_segsDs (M : WalMarshal) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist) (m : SnapshotMetadataM) (al : Bool),
      WalOpG.snap m al ∈ Ss.flatten → (snapshotType, M.encSnap m al) ∈ (segsDs M md first P Ss).flatten
  | _, _, [], _, _, h => by cases h
  | first, P, S :: Ss, m, al, h => by
    simp only [segsDs, List.flatten_cons, List.mem_append] at h ⊢
    rcases h with h | h
    · left; right
      exact List.mem_flatMap.2 ⟨_, h, by simp [opDs]⟩
    · right; exact snap_mem_segsDs M md false (P ++ S) Ss m al h

/-- What each record of the segments is: a header record, or one of an operation's. -/
theorem segsDs_mem (M : WalMarshal) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist),
      ∀ td ∈ (segsDs M md first P Ss).flatten,
        td ∈ hdrDs M md ∨ (∃ hs, td ∈ cutHdrDs M md hs) ∨ ∃ o ∈ Ss.flatten, td ∈ opDs M o
  | _, _, [] => by simp [segsDs]
  | first, P, S :: Ss => by
    intro td htd
    simp only [segsDs, List.flatten_cons, List.mem_append] at htd
    rcases htd with (htd | htd) | htd
    · unfold segHdrDs at htd
      split at htd
      · exact Or.inl htd
      · exact Or.inr (Or.inl ⟨_, htd⟩)
    · obtain ⟨o, ho, h⟩ := List.mem_flatMap.1 htd
      exact Or.inr (Or.inr ⟨o, by simp [ho], h⟩)
    · rcases segsDs_mem M md false (P ++ S) Ss td htd with h | h | ⟨o, ho, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨o, by simp [ho], h⟩)

/-- The snapshot maximum's fold below a bound. -/
theorem snapMax_le : ∀ (P : WalHist) (x X : Nat), x ≤ X →
    (∀ m al, WalOpG.snap m al ∈ P → uint.nat m.Index' ≤ X) →
    P.foldl (fun x o => match o with
      | .save _ _ => x
      | .snap m _ => max x (uint.nat m.Index')
      | .drop _ => x) x ≤ X
  | [], _, _, h, _ => h
  | o :: P, x, X, h, hm => by
    simp only [List.foldl_cons]
    apply snapMax_le P _ X _ (fun m al h' => hm m al (List.mem_cons_of_mem _ h'))
    cases o with
    | save _ _ => exact h
    | snap m al => exact Nat.max_le.2 ⟨h, hm m al (List.mem_cons_self ..)⟩
    | drop _ => exact h

theorem walMaxSnapIdx_append (P Q : WalHist) (X : Nat) (hP : walMaxSnapIdx P ≤ X)
    (hQ : ∀ m al, WalOpG.snap m al ∈ Q → uint.nat m.Index' ≤ X) : walMaxSnapIdx (P ++ Q) ≤ X := by
  unfold walMaxSnapIdx at hP ⊢
  rw [List.foldl_append]
  exact snapMax_le Q _ X hP hQ

/-- The snapshot high-water mark covers both its initial accumulator and every
snapshot index seen by the fold. -/
private theorem snapMax_ge : ∀ (P : WalHist) (x : Nat),
    let y := P.foldl (fun n op => match op with
      | .save _ _ => n
      | .snap m _ => max n (uint.nat m.Index')
      | .drop _ => n) x
    x ≤ y ∧ ∀ m al, WalOpG.snap m al ∈ P → uint.nat m.Index' ≤ y
  | [], _ => ⟨Nat.le_refl _, by simp⟩
  | op :: P, x => by
    cases op with
    | save hs es =>
      obtain ⟨hx, hm⟩ := snapMax_ge P x
      exact ⟨hx, fun m al h => hm m al (by simpa using h)⟩
    | snap md a =>
      obtain ⟨hx, hm⟩ := snapMax_ge P (max x (uint.nat md.Index'))
      refine ⟨Nat.le_trans (Nat.le_max_left ..) hx, fun m al h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · cases h; exact Nat.le_trans (Nat.le_max_right ..) hx
      · exact hm _ _ h
    | drop hs =>
      obtain ⟨hx, hm⟩ := snapMax_ge P x
      exact ⟨hx, fun m al h => hm m al (by simpa using h)⟩

/-- With the current cut naming rule, every snapshot in the skipped prefix is
strictly below the index used for `Open`. Legacy segment names can violate
this inequality, which is why a physical prefix search is needed on upgrade. -/
theorem readAll_prefix_snap_lt {I : WalHist} {k start : Nat}
    (hb : walLastIdx (I.take k) < start) {m : SnapshotMetadataM} {al : Bool}
    (hm : WalOpG.snap m al ∈ I.take k) : uint.nat m.Index' < start := by
  have h : uint.nat m.Index' ≤ walMaxSnapIdx (I.take k) := (snapMax_ge _ 0).2 m al hm
  rw [walLastIdx_eq] at hb
  omega

/-- When the selected segment's name bounds its prefix, the start snapshot
chosen by `ValidSnapshotEntries` survives in the suffix. Index zero can also
be the creation header, which a read starting at the first segment sees. -/
theorem readAll_selected_start {I : WalHist} {k cut : Nat} {s : w64 × w64}
    (hs : walNewestPair (walValidSnaps I cut) = some s) (hck : cut ≤ k)
    (hb : k = 0 ∨ walLastIdx (I.take k) < uint.nat s.1) :
    (k = 0 ∧ cut = 0 ∧ s = (W64 0, W64 0)) ∨
      ∃ m al, WalOpG.snap m al ∈ walLive (I.drop k) ∧ (m.Index', m.Term') = s ∧
        uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit' := by
  have hm := walNewestPair_mem hs
  unfold walValidSnaps at hm
  rcases List.mem_append.1 hm with h | h
  · by_cases hc : cut = 0
    · simp [hc] at h
      subst s
      exact Or.inl ⟨hb.resolve_right (by simp), hc, rfl⟩
    · simp [hc] at h
  · obtain ⟨op, hop, hp⟩ := List.mem_filterMap.1 h
    cases op with
    | save hs es => cases hp
    | drop hs => cases hp
    | snap m al =>
      change (if uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit' then some (m.Index', m.Term') else none) = some s at hp
      split at hp
      · next hmc =>
        have he := Option.some.inj hp
        refine Or.inr ⟨m, al, ?_, he, hmc⟩
        have e : I.drop cut = (I.drop cut).take (k - cut) ++ I.drop k := by
          conv => lhs; rw [← List.take_append_drop (k - cut) (I.drop cut)]
          rw [List.drop_drop]; congr 2; omega
        rw [e, walLive_append] at hop
        rcases List.mem_append.1 hop with hpre | hpost
        · have hpre' := walLiveP_mem hpre
          rcases hb with rfl | hb
          · have : cut = 0 := by omega
            subst this; simp at hpre'
          · have hx : (I.drop cut).take (k - cut) = (I.take k).drop cut := by
              rw [List.take_drop, Nat.add_sub_cancel' hck]
            rw [hx] at hpre'
            have ha := readAll_prefix_snap_lt hb (List.mem_of_mem_drop hpre')
            rw [← he] at ha
            exact absurd ha (Nat.lt_irrefl _)
        · exact hpost
      · cases hp

/-- The indices' fold below a bound `B` when every index read is. -/
theorem raIdxT_lt (U : WalUnmarshal) (s : w64 × w64) (B : Nat) :
    ∀ (L : List (w64 × List w8)) (ix : w64 × w64),
      (∀ td ∈ L, td.1 = entryType → ∀ e, U.decEntry td.2 = some e → uint.nat e.Index' < B) →
      (∀ td ∈ L, td.1 = snapshotType → ∀ p, U.decSnap td.2 = some p → uint.nat p.1 < B) →
      uint.nat ix.1 < B → uint.nat ix.2 < B →
      uint.nat (L.foldl (raIdxT U s) ix).1 < B ∧ uint.nat (L.foldl (raIdxT U s) ix).2 < B
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | td :: L, ix, he, hs, h1, h2 => by
    simp only [List.foldl_cons]
    apply raIdxT_lt U s B L _ (fun td' h' => he td' (List.mem_cons_of_mem _ h'))
      (fun td' h' => hs td' (List.mem_cons_of_mem _ h'))
    · unfold raIdxT raIdx
      simp only
      split
      · rename_i hte
        cases hd : U.decEntry td.2 with
        | none => exact h1
        | some e => exact he td (List.mem_cons_self ..) hte e hd
      · split
        · rename_i _ hts
          cases hd : U.decSnap td.2 with
          | none => exact h1
          | some p =>
            have := hs td (List.mem_cons_self ..) hts p hd
            simp only; split <;> omega
        · exact h1
    · unfold raIdxT raIdx
      simp only
      split
      · split <;> exact h2
      · split
        · rename_i _ hts
          cases hd : U.decSnap td.2 with
          | none => exact h2
          | some p =>
            have := hs td (List.mem_cons_self ..) hts p hd
            simp only; split <;> omega
        · exact h2

/-- **The history's indices below `w.enti`/`w.snapi`** (see the file header): the records read are
those of the segments `Ss` after the operations `P` (`I = P ++ Ss.flatten`), `P`'s indices below
`w.snapi`. With no index `2^64 - 1` in `I`, the maximum plus one does not wrap. -/
theorem readAll_idxD {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8)
    (s : w64 × w64) (first : Bool) (P : WalHist) (Ss : List WalHist) (I : WalHist)
    (hI : I = P ++ Ss.flatten)
    (ix : w64 × w64) (hix : (segsDs M md first P Ss).flatten.foldl (raIdxT U s) (W64 0, W64 0) = ix)
    (hP : walLastIdx P ≤ uint.nat ix.2) :
    (walLastIdx I ≤ max (uint.nat ix.1) (uint.nat ix.2) ∧ walMaxSnapIdx I ≤ uint.nat ix.2) ∧
      (¬ walHasMaxIdx I → max (uint.nat ix.1) (uint.nat ix.2) + 1 < 2 ^ 64) := by
  generalize hD : (segsDs M md first P Ss).flatten = D at hix
  have hsn := raIdxT_snap_le U s D (W64 0, W64 0)
  rw [hix] at hsn
  have hsnap : ∀ m al, WalOpG.snap m al ∈ Ss.flatten → uint.nat m.Index' ≤ uint.nat ix.2 := by
    intro m al hm
    have hmem := snap_mem_segsDs M md first P Ss m al hm
    rw [hD] at hmem
    exact hsn.2 _ hmem rfl _ (hU.snap m al)
  have hms : walMaxSnapIdx I ≤ uint.nat ix.2 := by
    rw [hI]
    apply walMaxSnapIdx_append P _ _ _ hsnap
    rw [walLastIdx_snap] at hP
    exact Nat.le_trans (Nat.le_max_right _ _) hP
  refine ⟨⟨?_, hms⟩, ?_⟩
  · rw [walLastIdx_eq]
    refine Nat.max_le.2 ⟨?_, Nat.le_trans hms (Nat.le_max_right _ _)⟩
    rw [hI, List.foldl_append, ← segsDs_entG hU md first P Ss, hD]
    have h1 := entG_start U D (P.foldl lastEntF 0) 0
    have h2 := entG_le U s D (W64 0, W64 0) 0 (Nat.zero_le _)
    rw [hix] at h2
    have h3 : P.foldl lastEntF 0 ≤ walLastIdx P := by rw [walLastIdx_eq]; exact Nat.le_max_left _ _
    omega
  · intro hnm
    have hB := raIdxT_lt U s (2 ^ 64 - 1) D (W64 0, W64 0) ?_ ?_ (by simp) (by simp)
    · rw [hix] at hB
      have : uint.nat ix.1 < 2 ^ 64 - 1 := hB.1
      have : uint.nat ix.2 < 2 ^ 64 - 1 := hB.2
      omega
    · intro td htd ht e he
      rw [← hD] at htd
      rcases segsDs_mem M md first P Ss td htd with h | ⟨hs, h⟩ | ⟨o, ho, h⟩
      · simp only [hdrDs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
      · simp only [cutHdrDs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | h
        · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        · split at h
          · cases h
          · simp only [List.mem_singleton] at h; subst h; exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
      · cases o with
        | save hs es =>
          simp only [opDs, List.mem_append, List.mem_map] at h
          rcases h with ⟨e', he', rfl⟩ | h
          · rw [hU.entry e'] at he
            have he2 := Option.some.inj he
            subst he2
            have hidx : uint.nat e'.Index' ≠ 2 ^ 64 - 1 := fun h =>
              hnm ⟨WalOpG.save hs es, by rw [hI]; exact List.mem_append_right _ ho, e', he', h⟩
            have : uint.nat e'.Index' < 2 ^ 64 := (show uint.nat e'.Index' < 2 ^ 64 from e'.Index'.isLt)
            omega
          · split at h
            · cases h
            · simp only [List.mem_singleton] at h; subst h; exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        | snap m al =>
          simp only [opDs, List.mem_singleton] at h; subst h; exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        | drop hd =>
          simp only [opDs, List.mem_singleton] at h; subst h; exact absurd ht (by simp [entryType, snapDropType])
    · intro td htd ht p hp
      rw [← hD] at htd
      rcases segsDs_mem M md first P Ss td htd with h | ⟨hs, h⟩ | ⟨o, ho, h⟩
      · simp only [hdrDs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        · rw [hU.snap0] at hp; cases hp; simp
      · simp only [cutHdrDs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | h
        · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        · split at h
          · cases h
          · simp only [List.mem_singleton] at h; subst h; exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
      · cases o with
        | save hs es =>
          simp only [opDs, List.mem_append, List.mem_map] at h
          rcases h with ⟨e', -, rfl⟩ | h
          · exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
          · split at h
            · cases h
            · simp only [List.mem_singleton] at h; subst h; exact absurd ht (by simp [entryType, stateType, snapshotType, metadataType, crcType])
        | snap m al =>
          simp only [opDs, List.mem_singleton] at h
          subst h
          rw [hU.snap m] at hp
          cases hp
          have hidx : uint.nat m.Index' ≠ 2 ^ 64 - 1 := fun h =>
            hnm ⟨WalOpG.snap m al, by rw [hI]; exact List.mem_append_right _ ho, h⟩
          have : uint.nat m.Index' < 2 ^ 64 := (show uint.nat m.Index' < 2 ^ 64 from m.Index'.isLt)
          simp only
          omega
        | drop hd =>
          simp only [opDs, List.mem_singleton] at h; subst h; exact absurd ht (by simp [snapshotType, snapDropType])

theorem raSnap_sets_match {s : w64 × w64} {st st' : RAState} {p : w64 × w64}
    (h : raSnap s st p = .ok st') (h0 : st.matched = false) (h1 : st'.matched = true) : p.1 = s.1 := by
  simp only [raSnap] at h
  by_cases hp : p.1 = s.1
  · exact hp
  · rw [if_neg hp] at h; cases h; simp [h0] at h1

/-- Only a snapshot record of the start's index sets `match`. -/
theorem raStep_sets_match {U : WalUnmarshal} {s : w64 × w64} {st st' : RAState} {td : w64 × List w8}
    (h : raStep U s st td = .ok st') (h0 : st.matched = false) (h1 : st'.matched = true) :
    td.1 = snapshotType ∧ ∃ p, U.decSnap td.2 = some p ∧ p.1 = s.1 := by
  unfold raStep at h
  by_cases ha : td.1 = entryType
  · rw [if_pos ha] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next st2 h2 => cases h; rw [(raEnt_keep h2).2.2.1, h0] at h1; cases h1
  rw [if_neg ha] at h
  by_cases hb : td.1 = stateType
  · rw [if_pos hb] at h
    split at h
    · cases h
    · cases h; unfold raSt at h1; split at h1 <;> simp [h0] at h1
  rw [if_neg hb] at h
  by_cases hc : td.1 = metadataType
  · rw [if_pos hc] at h
    split at h
    · split at h
      · cases h; rw [h0] at h1; cases h1
      · cases h
    · cases h; simp [h0] at h1
  rw [if_neg hc] at h
  by_cases hd : td.1 = crcType
  · rw [if_pos hd] at h; cases h; rw [h0] at h1; cases h1
  rw [if_neg hd] at h
  by_cases he : td.1 = snapshotType
  · rw [if_pos he] at h
    split at h
    · cases h
    · next p hp => exact ⟨he, p, hp, raSnap_sets_match h h0 h1⟩
  rw [if_neg he] at h
  by_cases hf : td.1 = snapDropType
  · rw [if_pos hf] at h
    split at h
    · cases h
    · simp only [raDrop] at h
      repeat' split at h
      all_goals cases h
      all_goals simp [h0] at h1
  rw [if_neg hf] at h; cases h

/-- (R3-38) **The pending drop does not depend on the read's position** (the contract's §9, review
(2b)): a read from a position `k` at or before `Open`'s at the newest valid pair `s` sees, before `k`,
only snapshot records below `s`'s index (a cut names its next file above every snapshot record before
it, wal.go:1266-1272), so none above the commit. -/
theorem walNeedsDropFrom_open (I : WalHist) (k : Nat) (s : w64 × w64) :
    k ≤ walOpenPos I s.1 → some s = walNewestPair (walValidSnaps I k) → ¬ walHasMaxIdx I →
    walNeedsDropFrom I k = walNeedsDrop I := by
  intro hk hs hnm
  obtain ⟨hc, -⟩ := validSnaps_bounds hs
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rfl
  -- the last file start named at most `s.1` is at or after `k`
  have hnb : k ≤ walNameBound I (uint.nat s.1) false := Nat.le_trans hk (Nat.min_le_right _ _)
  unfold walNameBound at hnb
  rw [if_neg hnm] at hnb
  have aux : ∀ (l : List Nat), 0 < k → k ≤ l.getLast?.getD 0 → ∃ b ∈ l, k ≤ b := by
    intro l h1 h2
    cases h : l.getLast? with
    | none => rw [h] at h2; simp at h2; omega
    | some b => rw [h] at h2; exact ⟨b, List.mem_of_getLast? h, h2⟩
  obtain ⟨b, hbm, hnb⟩ := aux _ hk0 hnb
  rw [List.mem_filter] at hbm
  have hbl : walLastIdx (I.take b) + 1 ≤ uint.nat s.1 := by have h2 := hbm.2; simp at h2; exact h2.2
  -- every snapshot record before `k` is below `s.1`, so not above the commit
  have hpre : ∀ o ∈ (I.take k).reverse, snapAboveB (uint.nat (walLastHS I).Commit') o = false := by
    intro o ho
    cases o with
    | snap m al =>
      have hm : WalOpG.snap m al ∈ I.take b := by
        rw [List.mem_reverse] at ho
        have : I.take k = (I.take b).take k := by rw [List.take_take, Nat.min_eq_left hnb]
        rw [this] at ho; exact List.mem_of_mem_take ho
      have := readAll_prefix_snap_lt (I := I) (k := b) (start := uint.nat s.1) (by omega) hm
      simp only [snapAboveB, decide_eq_false_iff_not]; omega
    | _ => rfl
  have key : ∀ (A Bl : WalHist) (q pr : WalOp → Bool), (∀ o ∈ Bl, pr o = false) →
      ((A ++ Bl).takeWhile q).any pr = (A.takeWhile q).any pr := by
    intro A Bl q pr hB
    induction A with
    | nil =>
      simp only [List.nil_append, List.takeWhile_nil, List.any_nil, List.any_eq_false]
      intro o ho; simp [hB o ((List.takeWhile_sublist q).subset ho)]
    | cons a A ih =>
      simp only [List.cons_append, List.takeWhile_cons]
      split
      · simp only [List.any_cons, ih]
      · rfl
  have hrev : I.reverse = (I.drop k).reverse ++ (I.take k).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [walNeedsDrop, walNeedsDropFrom_eq, walNeedsDropFrom_eq, List.drop_zero, hrev, key _ _ _ _ hpre]

/-- **A matched start has its snapshot record among those read** (`raStep`'s only `matched := true`). -/
theorem raStep_matched (U : WalUnmarshal) (s : w64 × w64) :
    ∀ (L : List (w64 × List w8)) (st0 st : RAState), L.foldlM (raStep U s) st0 = .ok st →
      st0.matched = false → st.matched = true →
      ∃ td ∈ L, td.1 = snapshotType ∧ ∃ p, U.decSnap td.2 = some p ∧ p.1 = s.1
  | [], st0, st, h, h0, h1 => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rw [h0] at h1; cases h1
  | td :: L, st0, st, h, h0, h1 => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hst : raStep U s st0 td with
    | error e => rw [hst] at h; cases h
    | ok st1 =>
      rw [hst] at h
      by_cases hm : st1.matched = true
      · -- the step set it
        exact ⟨td, List.mem_cons_self .., raStep_sets_match hst h0 hm⟩
      · obtain ⟨td', h', rest⟩ := raStep_matched U s L st1 st h (by simpa using hm) h1
        exact ⟨td', List.mem_cons_of_mem _ h', rest⟩

/-- **`ReadAll`'s indices after the loop** (obligation (d) of `walOpenWF`): the loop read the WAL's
records from its segment `kk` (`g`, named at most the start's index, `hsel`) on, and matched the
start; then the history's `walLastIdx`/`walMaxSnapIdx` are below `w.enti`/`w.snapi` (the operations
before the segment by its name bound, `WalAbsD.nameBound`, below the start's index, which the matched
snapshot record raised `w.snapi` to), and with no index `2^64 - 1` in the history the maximum plus one
does not wrap. -/
theorem readAll_idx {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr)
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat) (g : SegG)
    (hg : lay.segs[kk]? = some g) (s : w64 × w64)
    (hsel : ∀ sq ix, g.name = walFileName sq ix → ix < 2 ^ 64 → ix ≤ uint.nat s.1)
    {acc : List WalRec} (hacc : (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
      (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length = acc)
    {st : RAState} (hf : (acc.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st)
    (hm : st.matched = true) {ix : w64 × w64} (hix : acc.foldl (raIdx U s) (W64 0, W64 0) = ix) :
    (walLastIdx (histM d) ≤ max (uint.nat ix.1) (uint.nat ix.2) ∧
        walMaxSnapIdx (histM d) ≤ uint.nat ix.2) ∧
      (¬ walHasMaxIdx (histM d) → max (uint.nat ix.1) (uint.nat ix.2) + 1 < 2 ^ 64) := by
  have hkk : kk < lay.segs.length := (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨hcp, hlt, hfl⟩ := hab.cuts
  have hle : ∀ b ∈ lay.cuts, b ≤ (histM d).length := fun b hb => cut_le_length (hcp b hb)
  have hp : lay.first + kk ≤ lay.cuts.length := by omega
  have hk := length_flatten_take_segsOf (I := histM d) hlt hle hp
  have hflat : (segsOf (histM d) lay.cuts).flatten = histM d :=
    segsOf_flatten _ _ (hlt.imp Nat.le_of_lt) hle
  rw [foldl_raIdx_map] at hix
  -- the matched start's snapshot record among those read
  obtain ⟨tds, htds, hts, pm, hpm, hpms⟩ :=
    raStep_matched U s _ raInit st hf rfl hm
  generalize hSs : segsOf (histM d) lay.cuts = Ss at hk hflat hacc
  generalize hpp : lay.first + kk = p at hk hp hacc
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have hmap : acc.map (fun r => (r.typ, r.data)) = (segsDs Mr d.metadata true [] Ss).flatten := by
      rw [← hacc]
      simp only [List.take_zero]
      have e0 : (recsOfSegs C Mr d.metadata []).length = 0 := rfl
      rw [e0, List.drop_zero, recsOfSegs_map]
    rw [hmap] at hix
    refine readAll_idxD hU d.metadata s true [] Ss (histM d) (by rw [← hflat]; rfl) ix hix ?_
    show walLastIdx [] ≤ _
    exact Nat.zero_le _
  · have hpre : Ss.take p ≠ [] := by
      intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · subst h; simp [segsOf] at hSs
    have hmap : acc.map (fun r => (r.typ, r.data)) =
        (segsDs Mr d.metadata false (Ss.take p).flatten (Ss.drop p)).flatten := by
      rw [← hacc]
      have := recsOfSegs_drop_map C Mr d.metadata hpre (Ss.drop p)
      rw [List.take_append_drop] at this
      exact this
    have hI : histM d = (Ss.take p).flatten ++ (Ss.drop p).flatten := by
      rw [← hflat, ← List.flatten_append, List.take_append_drop]
    have hP : (Ss.take p).flatten = (histM d).take (segStart lay.cuts p) := by
      rw [← hk, hI, List.take_left]
    rw [hmap] at hix htds
    refine readAll_idxD hU d.metadata s false _ (Ss.drop p) (histM d) hI ix hix ?_
    obtain ⟨sq, ixn, hnm, hixn, hnb⟩ := hab.nameBound kk g hg
    rw [hpp] at hnb
    have h1 := hnb h0
    have h2 := hsel sq ixn hnm hixn
    have h3 := (raIdxT_snap_le U s _ (W64 0, W64 0)).2 tds htds hts pm hpm
    rw [hix] at h3
    rw [hP]
    rw [hpms] at h3
    omega

/-- A read of all the filename-selected segments of a WAL written with the
current naming rule matches the requested valid snapshot before EOF (the commits monotone: a live
record of the start, `walLive`, is read and not dropped). -/
theorem readAll_eof_matched {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr)
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat) (g : SegG)
    (hg : lay.segs[kk]? = some g) (s : w64 × w64)
    (hsel : ∀ sq ix, g.name = walFileName sq ix → ix < 2 ^ 64 → ix ≤ uint.nat s.1)
    {acc : List WalRec} (hacc : (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
      (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length = acc)
    {st : RAState} (hf : (acc.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st)
    (hs : walNewestPair (walValidSnaps (histM d) d.cut) = some s)
    (hmono : cmonoFrom hsZero (histM d)) : st.matched = true := by
  have hkk : kk < lay.segs.length := (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨hcp, hlt, hfl⟩ := hab.cuts
  obtain ⟨hcut, -⟩ := hab.cut
  have hle : ∀ b ∈ lay.cuts, b ≤ (histM d).length := fun b hb => cut_le_length (hcp b hb)
  have hp : lay.first + kk ≤ lay.cuts.length := by omega
  have hck : d.cut ≤ segStart lay.cuts (lay.first + kk) := by
    rw [hcut]; exact segStart_mono hlt (by omega) hp
  have hk := length_flatten_take_segsOf (I := histM d) hlt hle hp
  have hflat : (segsOf (histM d) lay.cuts).flatten = histM d :=
    segsOf_flatten _ _ (hlt.imp Nat.le_of_lt) hle
  have hNo : normFrom hsZero (histM d) = histM d := normFrom_idem _ _
  obtain ⟨hc, hbd⟩ := validSnaps_bounds hs.symm
  generalize hSs : segsOf (histM d) lay.cuts = Ss at hk hflat hacc
  generalize hpp : lay.first + kk = p at hk hp hacc hck
  have hne : Ss ≠ [] := by rintro rfl; simp [segsOf] at hSs
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have hmap : acc.map (fun r => (r.typ, r.data)) = (segsDs Mr d.metadata true [] Ss).flatten := by
      rw [← hacc]
      simp only [List.take_zero]
      have e0 : (recsOfSegs C Mr d.metadata []).length = 0 := rfl
      rw [e0, List.drop_zero, recsOfSegs_map]
    rw [hmap] at hf
    have hk0 : segStart lay.cuts 0 = 0 := rfl
    rw [hk0] at hck
    obtain ⟨st0, hu, -, hh0, he0, -, hm0, hm0', -, hf'⟩ :=
      raStep_zero U Mr hU d.metadata s Ss (by rw [hflat]; exact hNo) hne hf
    obtain ⟨-, -, -, -, hmt⟩ := goOps_read (σ0 := ⟨hsZero, none, entryID.mk s.2 s.1, []⟩) hc hu
      he0.symm hh0.symm rfl (fun h0 => by rw [hm0 h0]; simp) (by rw [hh0, hflat]; exact hmono)
      (by rw [hflat]; intro m al hm hmc; exact hbd m al (walLive_drop_mono hck hm) hmc) hf'
    rw [hmt]
    rcases readAll_selected_start (k := 0) hs hck (Or.inl rfl) with ⟨-, -, rfl⟩ | ⟨m, al, hm, he, hmc⟩
    · rw [hm0' rfl rfl]
    · rw [List.drop_zero] at hm
      simp only [Bool.or_eq_true, List.any_eq_true]
      right
      refine ⟨WalOpG.snap m al, List.mem_filter.2 ⟨by rw [hflat]; exact hm, by simp [walKeep, hmc]⟩, ?_⟩
      have h1 : m.Index' = s.1 := by rw [← he]
      simp [snapAt, h1]
  · have hpre : Ss.take p ≠ [] := by
      intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · exact hne h
    have hmap : acc.map (fun r => (r.typ, r.data)) =
        (segsDs Mr d.metadata false (Ss.take p).flatten (Ss.drop p)).flatten := by
      rw [← hacc]
      have := recsOfSegs_drop_map C Mr d.metadata hpre (Ss.drop p)
      rw [List.take_append_drop] at this
      exact this
    have hI : histM d = (Ss.take p).flatten ++ (Ss.drop p).flatten := by
      rw [← hflat, ← List.flatten_append, List.take_append_drop]
    have hP : (Ss.take p).flatten = (histM d).take (segStart lay.cuts p) := by
      rw [← hk, hI, List.take_left]
    have hD : (Ss.drop p).flatten = (histM d).drop (segStart lay.cuts p) := by
      rw [← hk, hI, List.drop_left]
    obtain ⟨sq, ix, hname, hix, hbound⟩ := hab.nameBound kk g hg
    rw [hpp] at hbound
    have hb := hbound h0
    have hi := hsel sq ix hname hix
    have hb' : walLastIdx ((histM d).take (segStart lay.cuts p)) < uint.nat s.1 := by omega
    rcases readAll_selected_start hs hck (Or.inr hb') with ⟨-, -, he⟩ | ⟨m, al, hm, he, hmc⟩
    · rw [he] at hb'; simp at hb'
    rw [hmap, raStep_segs U Mr hU s d.metadata (Ss.drop p) (Ss.take p).flatten raInit
      (fun h0 => by cases h0) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (normFrom_suffix_fix (by rw [← List.flatten_append, List.take_append_drop, hflat]; exact hNo))] at hf
    have hDne : Ss.drop p ≠ [] := by
      intro h1; rw [← hD, h1] at hm; simp [walLive] at hm
    rw [if_neg hDne] at hf
    have hcm := cmonoFrom_suffix hmono (segStart lay.cuts p)
    rw [← hP, ← hD] at hcm
    obtain ⟨-, -, -, -, hmt⟩ := goOps_read
      (σ0 := ⟨walLastHS (Ss.take p).flatten, none, entryID.mk s.2 s.1, []⟩) hc rfl rfl rfl rfl
      (fun h0 => by cases h0) hcm
      (by rw [hD]; intro m al hm hmc; exact hbd m al (walLive_drop_mono hck hm) hmc) hf
    rw [hmt]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨WalOpG.snap m al, List.mem_filter.2 ⟨by rw [hD]; exact hm, by simp [walKeep, hmc]⟩, ?_⟩
    have h1 : m.Index' = s.1 := by rw [← he]
    simp [snapAt, h1]

/-- (R3-38) **The drop `ReadAll` leaves pending** (wal.go:850-854: `match && snapSinceDrop >
state.Commit`, `match` holding): after the read of the WAL's records from its segment `kk`, a snapshot
record above the last commit after the last drop record, from the read's position, which is the whole
history's (`walNeedsDropFrom_open`). -/
theorem readAll_drop {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr)
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (kk : Nat) (g : SegG)
    (hg : lay.segs[kk]? = some g) (s : w64 × w64)
    (hsel : ∀ sq ix, g.name = walFileName sq ix → ix < 2 ^ 64 → ix ≤ uint.nat s.1)
    {acc : List WalRec} (hacc : (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
      (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length = acc)
    {st : RAState} (hf : (acc.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st)
    (hs : walNewestPair (walValidSnaps (histM d) d.cut) = some s)
    (hpos : segStart lay.cuts (lay.first + kk) ≤ walOpenPos (histM d) s.1)
    (hnmx : ¬ walHasMaxIdx (histM d)) :
    st.hs = walLastHS (histM d) ∧
      decide (uint.nat st.hs.Commit' < uint.nat st.ssd) = walNeedsDrop (histM d) := by
  have hkk : kk < lay.segs.length := (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨hcp, hlt, hfl⟩ := hab.cuts
  obtain ⟨hcut, -⟩ := hab.cut
  have hle : ∀ b ∈ lay.cuts, b ≤ (histM d).length := fun b hb => cut_le_length (hcp b hb)
  have hp : lay.first + kk ≤ lay.cuts.length := by omega
  have hck : d.cut ≤ segStart lay.cuts (lay.first + kk) := by
    rw [hcut]; exact segStart_mono hlt (by omega) hp
  have hk := length_flatten_take_segsOf (I := histM d) hlt hle hp
  have hflat : (segsOf (histM d) lay.cuts).flatten = histM d :=
    segsOf_flatten _ _ (hlt.imp Nat.le_of_lt) hle
  have hNo : normFrom hsZero (histM d) = histM d := normFrom_idem _ _
  generalize hSs : segsOf (histM d) lay.cuts = Ss at hk hflat hacc
  generalize hpp : lay.first + kk = p at hk hp hacc hck hpos
  have hne : Ss ≠ [] := by rintro rfl; simp [segsOf] at hSs
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have hmap : acc.map (fun r => (r.typ, r.data)) = (segsDs Mr d.metadata true [] Ss).flatten := by
      rw [← hacc]
      simp only [List.take_zero]
      have e0 : (recsOfSegs C Mr d.metadata []).length = 0 := rfl
      rw [e0, List.drop_zero, recsOfSegs_map]
    rw [hmap] at hf
    obtain ⟨st0, -, -, hh0, -, -, -, -, hss0, hf'⟩ :=
      raStep_zero U Mr hU d.metadata s Ss (by rw [hflat]; exact hNo) hne hf
    have hhs : st.hs = walLastHS (histM d) := by
      rw [(goOps_hs hf').1, hh0, hflat, walLastHS_eq_foldl]
    refine ⟨hhs, ?_⟩
    rw [goOps_ssd hf', hss0, hflat, hhs]
    exact ssd_needs (histM d) 0
  · have hpre : Ss.take p ≠ [] := by
      intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · exact hne h
    have hmap : acc.map (fun r => (r.typ, r.data)) =
        (segsDs Mr d.metadata false (Ss.take p).flatten (Ss.drop p)).flatten := by
      rw [← hacc]
      have := recsOfSegs_drop_map C Mr d.metadata hpre (Ss.drop p)
      rw [List.take_append_drop] at this
      exact this
    have hI : histM d = (Ss.take p).flatten ++ (Ss.drop p).flatten := by
      rw [← hflat, ← List.flatten_append, List.take_append_drop]
    have hP : (Ss.take p).flatten = (histM d).take (segStart lay.cuts p) := by
      rw [← hk, hI, List.take_left]
    have hD : (Ss.drop p).flatten = (histM d).drop (segStart lay.cuts p) := by
      rw [← hk, hI, List.drop_left]
    obtain ⟨sq, ix, hname, hix, hbound⟩ := hab.nameBound kk g hg
    rw [hpp] at hbound
    have hb := hbound h0
    have hi := hsel sq ix hname hix
    have hb' : walLastIdx ((histM d).take (segStart lay.cuts p)) < uint.nat s.1 := by omega
    rcases readAll_selected_start hs hck (Or.inr hb') with ⟨-, -, he⟩ | ⟨m, al, hm, he, hmc⟩
    · rw [he] at hb'; simp at hb'
    rw [hmap, raStep_segs U Mr hU s d.metadata (Ss.drop p) (Ss.take p).flatten raInit
      (fun h0 => by cases h0) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (normFrom_suffix_fix (by rw [← List.flatten_append, List.take_append_drop, hflat]; exact hNo))] at hf
    have hDne : Ss.drop p ≠ [] := by
      intro h1; rw [← hD, h1] at hm; simp [walLive] at hm
    rw [if_neg hDne] at hf
    have hhs : st.hs = walLastHS (histM d) := by
      rw [(goOps_hs hf).1, walLastHS_eq_foldl, walLastHS_eq_foldl, hI, List.foldl_append]
    refine ⟨hhs, ?_⟩
    rw [goOps_ssd hf, hD, hhs]
    show decide (_ < uint.nat (((histM d).drop (segStart lay.cuts p)).foldl ssdStep (W64 0))) = _
    rw [ssd_needs]
    have hk0 : segStart lay.cuts p ≠ 0 := by
      intro h1
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have hq' : q < lay.cuts.length := by omega
      rw [hq, segStart_succ hq'] at h1
      have := hab.cutPos _ (List.getElem_mem hq')
      omega
    apply walNeedsDropFrom_open _ _ s hpos _ hnmx
    obtain ⟨l1, hl1⟩ := walValidSnaps_suffix (histM d) hck hk0
    rw [hl1] at hs
    symm
    apply walNewestPair_suffix hs (x := (m.Index', m.Term')) _ (by rw [he])
    unfold walValidSnaps
    rw [if_neg hk0, List.nil_append]
    apply List.mem_filterMap.2 ⟨WalOpG.snap m al, hm, ?_⟩
    simp only
    rw [if_pos hmc]

end pure

end WalFs
end EtcdGrove
end Perennial

end
