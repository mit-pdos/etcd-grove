/- Lean-first (no Rocq counterpart).

# `ReadAll`'s decode loop, pure (W3/W5 of `notes/wal-fsext-plan.md`, phase 1 of the eighteenth session's plan)

The loop `for err = decoder.Decode(rec); err == nil; err = decoder.Decode(rec) { switch … }`
(S/wal.go:523-596) as an invariant over the decoder's state `(fs, off, c)` (`RdLoop`): what the
reader reads from the start (`R0 = rdRest C fs₀ 0 0#32`, which is `walDecodeFiles`: `rdRest_start`)
is the records handled so far (`acc`) then what it reads from the decoder's state; the fold of `acc`
(`raStep`, `WalEncFold.lean`) is the loop's variables `st`; and the indices `w.enti`/`w.snapi` it
writes are `raIdx`'s fold of `acc`. A record step (`rdLoop_ok`, over `rdRest_ok`: the decoder
accepted `r`, the reader did not reject it as a CRC record) appends it; a stop (`rdLoop_stop`, over
`rdRest_stop`) ends the reader with what was handled.

No arm panics (`MustUnmarshalEntry`, `MustUnmarshalState`, `pbutil.MustUnmarshalMessage`): every record
the reader reads from the WAL's segments is a header's or an operation's (`recsOfSegs_dec`), whose
data the unmarshalling `U` decodes (`RecDec`, from `U.Ok Mr`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllPure
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncDecoder

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-! ## The records decode -/

/-- **The arms decode the record `r`** (no `Must…` panics on it). -/
def RecDec (U : WalUnmarshal) (r : WalRec) : Prop :=
  (r.typ = entryType → ∃ e, U.decEntry r.data = some e) ∧
  (r.typ = stateType → ∃ h, U.decState r.data = some h) ∧
  (r.typ = snapshotType → ∃ p, U.decSnap r.data = some p) ∧
  (r.typ = snapDropType → ∃ h, U.decDrop r.data = some h)

/-- A record type with a datum the arms decode. -/
def DsDec (U : WalUnmarshal) (td : w64 × List w8) : Prop :=
  (td.1 = entryType → ∃ e, U.decEntry td.2 = some e) ∧
  (td.1 = stateType → ∃ h, U.decState td.2 = some h) ∧
  (td.1 = snapshotType → ∃ p, U.decSnap td.2 = some p) ∧
  (td.1 = snapDropType → ∃ h, U.decDrop td.2 = some h)

theorem mem_chainRecs {C : WalCodec} {r : WalRec} :
    ∀ {c : w32} {ds : List (w64 × List w8)}, r ∈ chainRecs C c ds → (r.typ, r.data) ∈ ds
  | _, [] => by simp [chainRecs]
  | c, (t, d) :: ds => by
    intro h
    simp only [chainRecs, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_chainRecs h)

theorem dsDec_opDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (o : WalOp) :
    ∀ td ∈ opDs M o, DsDec U td := by
  intro td htd
  cases o with
  | save h es =>
    simp only [opDs, List.mem_append, List.mem_map] at htd
    rcases htd with ⟨e, -, rfl⟩ | htd
    · exact ⟨fun _ => ⟨e, hU.entry e⟩, fun h => by simp [entryType, stateType] at h,
        fun h => by simp [entryType, snapshotType] at h,
            fun h => by simp [entryType, snapDropType] at h⟩
    · split at htd
      · simp at htd
      · simp only [List.mem_singleton] at htd
        subst htd
        exact ⟨fun h => by simp [entryType, stateType] at h, fun _ => ⟨h, hU.state h⟩,
          fun h => by simp [stateType, snapshotType] at h,
            fun h => by simp [stateType, snapDropType] at h⟩
  | snap m al =>
    simp only [opDs, List.mem_singleton] at htd
    subst htd
    exact ⟨fun h => by simp [entryType, snapshotType] at h,
      fun h => by simp [stateType, snapshotType] at h, fun _ => ⟨_, hU.snap m al⟩,
      fun h => by simp [snapshotType, snapDropType] at h⟩
  | drop h =>
    simp only [opDs, List.mem_singleton] at htd
    subst htd
    exact ⟨fun h => by simp [entryType, snapDropType] at h,
      fun h => by simp [stateType, snapDropType] at h, fun h => by simp [snapshotType, snapDropType] at h,
      fun _ => ⟨h, hU.drop h⟩⟩

theorem dsDec_segsDs {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist),
    ∀ td ∈ (segsDs M md first P Ss).flatten, DsDec U td
  | _, _, [] => by simp [segsDs]
  | first, P, S :: Ss => by
    intro td htd
    simp only [segsDs, List.flatten_cons, List.mem_append] at htd
    rcases htd with (htd | htd) | htd
    · unfold segHdrDs at htd
      split at htd
      · simp only [hdrDs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at htd
        rcases htd with rfl | rfl | rfl
        · exact ⟨fun h => by simp [crcType, entryType] at h, fun h => by simp [crcType, stateType] at h,
            fun h => by simp [crcType, snapshotType] at h,
            fun h => by simp [crcType, snapDropType] at h⟩
        · exact ⟨fun h => by simp [metadataType, entryType] at h,
            fun h => by simp [metadataType, stateType] at h,
            fun h => by simp [metadataType, snapshotType] at h,
            fun h => by simp [metadataType, snapDropType] at h⟩
        · exact ⟨fun h => by simp [snapshotType, entryType] at h,
            fun h => by simp [snapshotType, stateType] at h, fun _ => ⟨_, hU.snap0⟩,
            fun h => by simp [snapshotType, snapDropType] at h⟩
      · simp only [cutHdrDs, List.mem_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at htd
        rcases htd with (rfl | rfl) | htd
        · exact ⟨fun h => by simp [crcType, entryType] at h, fun h => by simp [crcType, stateType] at h,
            fun h => by simp [crcType, snapshotType] at h,
            fun h => by simp [crcType, snapDropType] at h⟩
        · exact ⟨fun h => by simp [metadataType, entryType] at h,
            fun h => by simp [metadataType, stateType] at h,
            fun h => by simp [metadataType, snapshotType] at h,
            fun h => by simp [metadataType, snapDropType] at h⟩
        · split at htd
          · simp at htd
          · simp only [List.mem_singleton] at htd
            subst htd
            exact ⟨fun h => by simp [entryType, stateType] at h, fun _ => ⟨_, hU.state _⟩,
              fun h => by simp [stateType, snapshotType] at h,
            fun h => by simp [stateType, snapDropType] at h⟩
    · simp only [List.mem_flatMap] at htd
      obtain ⟨o, -, ho⟩ := htd
      exact dsDec_opDs hU o td ho
    · exact dsDec_segsDs hU md false (P ++ S) Ss td htd

/-- **Every record of the WAL's segments decodes.** -/
theorem recsOfSegs_dec {C : WalCodec} {U : WalUnmarshal} {M : WalMarshal} (hU : U.Ok M)
    (md : List w8) (Ss : List WalHist) : ∀ r ∈ recsOfSegs C M md Ss, RecDec U r := by
  intro r hr
  exact dsDec_segsDs hU md true [] Ss _ (mem_chainRecs hr)

/-- **What the reader reads from the pinned segments decodes** (over `walReadFiles_running`). -/
theorem readFiles_dec {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr)
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length) :
    ∀ r ∈ (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs, RecDec U r := by
  obtain ⟨es, -, Y, -, hYe, -, hrun⟩ := walReadFiles_running hC hab hex hwr kk hkk
  rw [hrun]
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact recsOfSegs_dec hU _ _ r (List.mem_of_mem_drop hr)
    · have h := mem_chainRecs hr
      simp only [pendDs, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨e, -, h1, h2⟩ := h
      refine ⟨fun _ => ⟨e, by rw [← h2, hU.entry]⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [h] at h1; simp [entryType, stateType] at h1
      · rw [h] at h1; simp [entryType, snapshotType] at h1
      · rw [h] at h1; simp [entryType, snapDropType] at h1
  · rcases hYe r hr with h0 | ⟨⟨h1, h2, h3, h4⟩, -⟩
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h0] at h <;>
        simp [entryType, stateType, snapshotType, snapDropType] at h
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨e, he⟩ := h1 h; exact ⟨e, by rw [he, hU.entry]⟩
      · obtain ⟨x, hx⟩ := h2 h; exact ⟨x, by rw [hx, hU.state]⟩
      · rcases h3 h with ⟨m, al, hx⟩ | hx
        · exact ⟨_, by rw [hx, hU.snap]⟩
        · exact ⟨_, by rw [hx, hU.snap0]⟩
      · obtain ⟨x, hx⟩ := h4 h; exact ⟨x, by rw [hx, hU.drop]⟩

/-! ## The metadata records

Every metadata record of the WAL's segments carries the WAL's metadata (`hdrDs`, `cutHdrDs`), so
the metadata arm's check (`metadata != nil && !bytes.Equal(metadata, rec.Data)`, S/wal.go:549)
never fails, and its `metadata != nil` (a nil slice for empty data) does not matter. -/

/-- **The metadata record `r` carries `md`.** -/
def RecMd (md : List w8) (r : WalRec) : Prop := r.typ = metadataType → r.data = md

theorem dsMd_opDs {M : WalMarshal} (md : List w8) (o : WalOp) :
    ∀ td ∈ opDs M o, td.1 = metadataType → td.2 = md := by
  intro td htd ht
  cases o with
  | save h es =>
    simp only [opDs, List.mem_append, List.mem_map] at htd
    rcases htd with ⟨e, -, rfl⟩ | htd
    · simp [entryType, metadataType] at ht
    · split at htd
      · simp at htd
      · simp only [List.mem_singleton] at htd
        subst htd
        simp [stateType, metadataType] at ht
  | snap m al =>
    simp only [opDs, List.mem_singleton] at htd
    subst htd
    simp [snapshotType, metadataType] at ht
  | drop h =>
    simp only [opDs, List.mem_singleton] at htd
    subst htd
    simp [snapDropType, metadataType] at ht

theorem dsMd_segsDs {M : WalMarshal} (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist),
    ∀ td ∈ (segsDs M md first P Ss).flatten, td.1 = metadataType → td.2 = md
  | _, _, [] => by simp [segsDs]
  | first, P, S :: Ss => by
    intro td htd ht
    simp only [segsDs, List.flatten_cons, List.mem_append] at htd
    rcases htd with (htd | htd) | htd
    · unfold segHdrDs at htd
      split at htd
      · simp only [hdrDs, List.mem_cons, List.not_mem_nil, or_false] at htd
        rcases htd with rfl | rfl | rfl
        · simp [crcType, metadataType] at ht
        · rfl
        · simp [snapshotType, metadataType] at ht
      · simp only [cutHdrDs, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at htd
        rcases htd with (rfl | rfl) | htd
        · simp [crcType, metadataType] at ht
        · rfl
        · split at htd
          · simp at htd
          · simp only [List.mem_singleton] at htd
            subst htd
            simp [stateType, metadataType] at ht
    · simp only [List.mem_flatMap] at htd
      obtain ⟨o, -, ho⟩ := htd
      exact dsMd_opDs md o td ho ht
    · exact dsMd_segsDs md false (P ++ S) Ss td htd ht

/-- **Every metadata record of the WAL's segments carries the metadata.** -/
theorem recsOfSegs_md {C : WalCodec} {M : WalMarshal} (md : List w8) (Ss : List WalHist) :
    ∀ r ∈ recsOfSegs C M md Ss, RecMd md r := by
  intro r hr ht
  exact dsMd_segsDs (M := M) md true [] Ss _ (mem_chainRecs hr) ht

/-- **At a tail that is not torn, no record the reader reads from the pinned segments has `Type` 0**
(`walReadFiles_running_nt`). -/
theorem readFiles_typ {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal}
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length) (hnt : ¬ TailTorn C Mr d lay) :
    ∀ r ∈ (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs, r.typ ≠ 0#64 := by
  obtain ⟨es, -, hrun⟩ := walReadFiles_running_nt hC hab hex hwr kk hkk hnt
  rw [hrun]
  intro r hr h0
  rcases List.mem_append.1 hr with hr | hr
  · exact histRec_typ_ne_zero C Mr _ _ r (List.mem_of_mem_drop hr) h0
  · have ht := typOk_chainRecs C _ (pendDs Mr es) (dsTyp_pendDs Mr es) r hr
    simp only [TypOk, h0] at ht
    simp at ht

/-- What `takeWhile` keeps of `A ++ Y`, where `Y` starts with a record of type 0, is in `A`. -/
theorem mem_takeWhile_append_head0 {A Y : List WalRec} {r : WalRec} (hY : ∀ y ∈ Y.head?, y.typ = 0#64)
    (hr : r ∈ (A ++ Y).takeWhile (fun r => r.typ ≠ 0#64)) : r ∈ A := by
  induction A with
  | nil =>
    cases Y with
    | nil => simp at hr
    | cons y Y' => simp [List.takeWhile_cons, hY y rfl] at hr
  | cons a A ih =>
    rw [List.cons_append, List.takeWhile_cons] at hr
    split at hr
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
    · simp at hr

/-- **What the reader reads from the pinned segments, before a record of type 0, carries the metadata** (over
`walReadFiles_running`). -/
theorem readFiles_md {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal}
    {d : WalDur} {lay : WalLay} {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length) :
    ∀ r ∈ (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs.takeWhile (fun r => r.typ ≠ 0#64),
      RecMd d.metadata r := by
  obtain ⟨es, -, Y, hYh, -, -, hrun⟩ := walReadFiles_running hC hab hex hwr kk hkk
  rw [hrun]
  intro r hr
  replace hr := mem_takeWhile_append_head0 hYh hr
  rcases List.mem_append.1 hr with hr | hr
  · exact recsOfSegs_md _ _ r (List.mem_of_mem_drop hr)
  · intro ht
    have h := mem_chainRecs hr
    simp only [pendDs, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨e, -, h1, -⟩ := h
    rw [ht] at h1; simp [entryType, metadataType] at h1

/-! ## The indices the loop writes -/

/-- **`w.enti`/`w.snapi` after the record `r`** (S/wal.go:543, :569-571, :583-585): an entry sets
`enti` to its index; a snapshot raises `snapi` to its index, and, of the start's index (`s.1`),
raises `enti` to it. (On a record whose data does not decode, unchanged: no such record is read.) -/
def raIdx (U : WalUnmarshal) (s : w64 × w64) (ix : w64 × w64) (r : WalRec) : w64 × w64 :=
  if r.typ = entryType then
    match U.decEntry r.data with
    | some e => (e.Index', ix.2)
    | none => ix
  else if r.typ = snapshotType then
    match U.decSnap r.data with
    | some p =>
      let sn := if uint.nat ix.2 < uint.nat p.1 then p.1 else ix.2
      let en := if p.1 = s.1 ∧ uint.nat ix.1 < uint.nat p.1 then p.1 else ix.1
      (en, sn)
    | none => ix
  else ix

/-! ## The loop's invariant -/

/-- **The decode loop's pure invariant** (see the file header): from the reader's start `R0`, the
records `acc` handled, the decoder at `(fs, off, c)`, the loop's variables `st` and indices `ix`
(`(w.enti, w.snapi)`). -/
structure RdLoop (C : WalCodec) (U : WalUnmarshal) (s : w64 × w64) (R0 : DecOut) (acc : List WalRec)
    (fs : List (List w8)) (off : Nat) (c : w32) (st : RAState) (ix : w64 × w64) : Prop where
  recs : R0.recs = acc ++ (rdRest C fs off c).recs
  stop : R0.stop = (rdRest C fs off c).stop
  fold : (acc.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st
  idx : acc.foldl (raIdx U s) (W64 0, W64 0) = ix
  endOff : R0.off = (rdRest C fs off c).off
  endCrc : R0.crc = (rdRest C fs off c).crc

/-- The loop's start: a fresh decoder (offset 0, CRC 0), nothing handled. -/
theorem rdLoop_start (C : WalCodec) (U : WalUnmarshal) (s : w64 × w64) (fs : List (List w8)) :
    RdLoop C U s (rdRest C fs 0 0#32) [] fs 0 0#32 raInit (W64 0, W64 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A record step**: the decoder returned `r` (not a CRC record the reader rejects), and the
arm's step is `st'`: `r` is one of the reader's records, and the invariant holds at the decoder's new
state, its CRC updated for a CRC record (`rdCrc`). -/
theorem rdLoop_ok {C : WalCodec} {U : WalUnmarshal} {s : w64 × w64} {R0 : DecOut}
    {acc : List WalRec} {fs fs' : List (List w8)} {off off' : Nat} {c c' : w32} {st st' : RAState}
    {ix : w64 × w64} {r : WalRec} (hL : RdLoop C U s R0 acc fs off c st ix)
    (h : goDecode C fs off c = .ok r fs' off' c') (hok : ¬ (r.typ = crcType ∧ crcRecBad c' r))
    (hst : raStep U s st (r.typ, r.data) = .ok st') :
    r ∈ R0.recs ∧ RdLoop C U s R0 (acc ++ [r]) fs' off' (rdCrc c' r) st' (raIdx U s ix r) := by
  have he := rdRest_ok h hok
  have hrecs : R0.recs = (acc ++ [r]) ++ (rdRest C fs' off' (rdCrc c' r)).recs := by
    rw [hL.recs, he]; simp
  refine ⟨?_, hrecs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrecs]; simp
  · rw [hL.stop, he]
  · rw [List.map_append, List.foldlM_append, hL.fold]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, hst]
    rfl
  · rw [List.foldl_append, hL.idx]; rfl
  · rw [hL.endOff, he]
  · rw [hL.endCrc, he]

/-- **A stop**: the decoder returned the stop `s'`: the reader read exactly the records handled, and
stopped with `s'`. -/
theorem rdLoop_stop {C : WalCodec} {U : WalUnmarshal} {s : w64 × w64} {R0 : DecOut}
    {acc : List WalRec} {fs fs' : List (List w8)} {off off' : Nat} {c c' : w32} {st : RAState}
    {ix : w64 × w64} {s' : WalStop} (hL : RdLoop C U s R0 acc fs off c st ix)
    (h : goDecode C fs off c = .stop s' fs' off' c') : R0.recs = acc ∧ R0.stop = s' := by
  obtain ⟨h1, h2, -⟩ := rdRest_stop h
  exact ⟨by rw [hL.recs, h1, List.append_nil], by rw [hL.stop, h2]⟩

/-- **A stop's position**: at a stop other than a CRC mismatch, the reader ended at the decoder's
offset and CRC (`DecOut.off`/`crc`: the end of the last record accepted, the chain's CRC after it). -/
theorem rdLoop_stop_end {C : WalCodec} {U : WalUnmarshal} {s : w64 × w64} {R0 : DecOut}
    {acc : List WalRec} {fs fs' : List (List w8)} {off off' : Nat} {c c' : w32} {st : RAState}
    {ix : w64 × w64} {s' : WalStop} (hL : RdLoop C U s R0 acc fs off c st ix)
    (h : goDecode C fs off c = .stop s' fs' off' c') (hs : ∀ t, s' ≠ .crcErr t) :
    R0.off = off' ∧ R0.crc = c' := by
  obtain ⟨-, -, h3⟩ := rdRest_stop h
  obtain ⟨h4, h5⟩ := h3 hs
  exact ⟨by rw [hL.endOff, h4], by rw [hL.endCrc, h5]⟩

/-- **The loop ended at `io.EOF`** (write mode's only accepted stop): the fold of everything the
reader read is the loop's variables, and the success arm's checks are `readAllFold`'s. -/
theorem rdLoop_fold_eof {C : WalCodec} {U : WalUnmarshal} {s : w64 × w64} {R0 : DecOut}
    {acc : List WalRec} {fs : List (List w8)} {off : Nat} {c : w32} {st : RAState}
    {ix : w64 × w64} (hL : RdLoop C U s R0 acc fs off c st ix) (hr : R0.recs = acc)
    (hm : st.matched = true) :
    readAllFold U s true R0.recs .eof = .ok (st.md.getD [], st.hs, st.ents) := by
  unfold readAllFold
  rw [hr, hL.fold]
  simp [bind, Except.bind, hm]

end pure

end WalFs
end EtcdGrove
end Perennial
