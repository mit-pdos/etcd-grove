/-
**`ReadAll`'s fold over the decoded records** (pure; W3 of `notes/wal-fsext-plan.md`, §4.2). The Go
reference is `(*WAL).ReadAll` at the pin (fork commit `0b50f04262d9`, S/ = `server/storage/wal/`,
S/wal.go:505-676): the loop over `decoder.Decode` (:523-596), the stop check (:598-611), the
`ErrSnapshotNotFound` of the fork's `1aaca041c` (:640-643, :665-669). The effects after the loop
(the zeroing F-Z, its `Fdatasync`, the directory syncs F-N4, `newFileEncoder`) only add error
returns; they are not here.

`readAllFold` is the loop as a function of the records the decoder accepted (`walDecodeFiles`,
`WalEncFiles.lean`; the CRC-record check, :556-564, is the decoder layer's `crcRec` stop) and the
decoder's stop. The theorems: over the records of a WAL's files from a cut file on
(`walDecodeFiles_suffix`'s), the fold returns exactly `walReadFrom` (`readAllFold_from`,
`readAllFold_from_complete`); over the records from the first file, it returns the fold at the fixed
base `s` (`walReadAt`), which is `walRead` when `walRead` succeeds and `walCommitLe` holds
(`readAllFold_zero_eq`), but not always: `readAllFold_zero_dev` is a history where `ReadAll`
succeeds and `walRead` fails.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncSuffix
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalEnc

open go_etcd_io.raft.v3

section fold
variable [GooseExts]

/-- **The unmarshalling of the records' payloads** (parameters, as `WalMarshal`). `decEntry`:
`MustUnmarshalEntry` (S/wal.go:525; `none` where it panics); `decState`: `MustUnmarshalState`
(:546); `decSnap`: `pbutil.MustUnmarshalMessage(&snap, rec.Data)` into a `walpb.Snapshot`, its
`(GetIndex(), GetTerm())` (:567-568); `decDrop` (R3-38): `UnmarshalSnapDrop` (wal.go:999-1009 at the
fork's `fc5c79be4`), the hard state of a `SnapDropType` record's data (`none` without the magic or on a
protobuf error). -/
structure WalUnmarshal where
  decEntry : List w8 → Option EntryM
  decState : List w8 → Option HardStateM
  decSnap : List w8 → Option (w64 × w64)
  decDrop : List w8 → Option HardStateM

/-- **The round trips** the fold needs, against the marshalling `M`. -/
structure WalUnmarshal.Ok (U : WalUnmarshal) (M : WalMarshal) : Prop where
  entry : ∀ e, U.decEntry (M.encEntry e) = some e
  state : ∀ h, U.decState (M.encState h) = some h
  snap : ∀ m al, U.decSnap (M.encSnap m al) = some (m.Index', m.Term')
  snap0 : U.decSnap M.snap0 = some (W64 0, W64 0)
  drop : ∀ h, U.decDrop (M.encDrop h) = some h

/-- **What `ReadAll` returns an error for**, by the line that returns it. -/
inductive ReadAllErr where
  /-- `MustUnmarshalEntry`/`MustUnmarshalState`/`MustUnmarshalMessage` panic (:525, :546, :568). -/
  | panic
  /-- `ErrSliceOutOfRange` (:533-539): an entry more than one past the entries read; (R3-38) also
  `dropStart`'s, a dropped start record whose log without it had an entry past its end. -/
  | sliceOutOfRange
  /-- `ErrMetadataConflict` (:549-552). -/
  | metadataConflict
  /-- `ErrSnapshotMismatch` (:573-576): a record of the start's index with another term. -/
  | snapshotMismatch
  /-- `unexpected block type` (:592-594). -/
  | unexpectedType
  /-- The decoder's error, not accepted by the mode (:598-611). -/
  | stop (s : WalStop)
  /-- `ErrSnapshotNotFound` (:640-643, :665-669): no record of the start snapshot. -/
  | snapshotNotFound
  /-- (R3-38) `UnmarshalSnapDrop`'s error on a `SnapDropType` record (wal.go:674-678 at `fc5c79be4`). -/
  | badDrop

/-- The loop's variables: `metadata` (`none` while nil), `state`, `ents`, `match`, `discarded`, and
(R3-38, wal.go at `fc5c79be4`) `undecided`, `alt`, `altDiscarded`, `altOK`, `snapSinceDrop`.
(`w.enti` and `w.snapi` are only written.) -/
structure RAState where
  md : Option (List w8)
  hs : HardStateM
  ents : List EntryM
  matched : Bool
  disc : Bool
  und : Bool
  alt : List EntryM
  altDisc : Bool
  altOk : Bool
  ssd : w64

/-- The variables before the loop. -/
def raInit : RAState := ⟨none, hsZero, [], false, false, false, [], false, false, W64 0⟩

/-- **An entry applied** (the loop over `pending`, wal.go:620-660): while `undecided` and `altOK`,
`appendEntry` on `alt` (an entry past its end clears `altOK`); then `readEnt` on `ents` (`none`:
`ErrSliceOutOfRange`). `appendEntry` is `readEnt` (wal.go:1633-1642). -/
def raAlt (b : Nat) (st : RAState) (e : EntryM) : RAState :=
  if st.und && st.altOk then
    match readEnt b (st.alt, st.altDisc) e with
    | none => { st with altOk := false }
    | some r => { st with alt := r.1, altDisc := r.2 }
  else st

def raEnt (b : Nat) (st : RAState) (e : EntryM) : Option RAState :=
  (readEnt b (st.ents, st.disc) e).map fun r => { raAlt b st e with ents := r.1, disc := r.2 }

/-- **A state record** (wal.go:663-667): the state taken; an undecided start decided by a commit at or
above its index. -/
def raSt (s : w64 × w64) (st : RAState) (h : HardStateM) : RAState :=
  if st.und && decide (uint.nat s.1 ≤ uint.nat h.Commit') then { st with hs := h, und := false, alt := [] }
  else { st with hs := h }

/-- **A `SnapDropType` record** of the hard state `h` (wal.go:669-684): `snapSinceDrop` reset; an
undecided start above `h`'s commit is dropped: the log without it (`alt`, `dropStart`'s error without
`altOK`), the match undone. -/
def raDrop (s : w64 × w64) (st : RAState) (h : HardStateM) : Except ReadAllErr RAState :=
  if st.und && decide (uint.nat h.Commit' < uint.nat s.1) then
    if st.altOk then
      .ok { st with ssd := W64 0, ents := st.alt, disc := st.altDisc, und := false, alt := [],
                    matched := false }
    else .error .sliceOutOfRange
  else .ok { st with ssd := W64 0 }

/-- **A snapshot record** `p = (index, term)` (wal.go:716-747): `snapSinceDrop` raised; one of the
start's index must have its term, sets `match`, and, above the commit, empties `ents` (`discarded`),
the start becoming undecided with the log before it kept in `alt`. -/
def raSnap (s : w64 × w64) (st0 : RAState) (p : w64 × w64) : Except ReadAllErr RAState :=
  let st := { st0 with ssd := if uint.nat st0.ssd < uint.nat p.1 then p.1 else st0.ssd }
  if p.1 = s.1 then
    if p.2 = s.2 then
      if uint.nat st.hs.Commit' < uint.nat p.1 then
        if st.und then .ok { st with matched := true, ents := [], disc := true }
        else .ok { st with matched := true, ents := [], disc := true, und := true, alt := st.ents,
                           altDisc := st.disc, altOk := true }
      else .ok { st with matched := true }
    else .error .snapshotMismatch
  else .ok st

/-- **One iteration of the loop** on a record `(type, data)` with the start snapshot `s = (index,
term)` (`w.start`): an entry (`raEnt`), a state (`raSt`), metadata (must equal the earlier one), a CRC
record (checked by the decoder layer, `decStep`'s `crcRec`), a snapshot (`raSnap`), a drop record
(`raDrop`). -/
def raStep (U : WalUnmarshal) (s : w64 × w64) (st : RAState) (r : w64 × List w8) :
    Except ReadAllErr RAState :=
  if r.1 = entryType then
    match U.decEntry r.2 with
    | none => .error .panic
    | some e =>
      match raEnt (uint.nat s.1) st e with
      | none => .error .sliceOutOfRange
      | some st' => .ok st'
  else if r.1 = stateType then
    match U.decState r.2 with
    | none => .error .panic
    | some h => .ok (raSt s st h)
  else if r.1 = metadataType then
    match st.md with
    | some d => if d = r.2 then .ok st else .error .metadataConflict
    | none => .ok { st with md := some r.2 }
  else if r.1 = crcType then .ok st
  else if r.1 = snapshotType then
    match U.decSnap r.2 with
    | none => .error .panic
    | some p => raSnap s st p
  else if r.1 = snapDropType then
    match U.decDrop r.2 with
    | none => .error .badDrop
    | some h => raDrop s st h
  else .error .unexpectedType

/-- **`ReadAll`'s result as a function of the decoded records `recs` and the decoder's stop**, in
write mode (`write`, `w.tail() != nil`) or read mode: the loop, the stop check (write mode: only
`io.EOF`, :606-611; read mode: `io.EOF` or `io.ErrUnexpectedEOF`, :600-605), then
`ErrSnapshotNotFound` without a match. Success returns `(metadata, state, ents)`. -/
def readAllFold (U : WalUnmarshal) (s : w64 × w64) (write : Bool) (recs : List WalRec)
    (stop : WalStop) : Except ReadAllErr (List w8 × HardStateM × List EntryM) :=
  (recs.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit >>= fun st =>
  if (if write then stop ≠ .eof else stop ≠ .eof ∧ stop.unexpectedEOF = false) then
    .error (.stop stop)
  else if st.matched = false then .error .snapshotNotFound
  else .ok (st.md.getD [], st.hs, st.ents)

/-- **The read at the fixed base `s` from position `k`** (what `ReadAll` computes, with the files
from position `k` and the start `s`): the fold of `walReadFrom`, from `s` rather than from the
newest record. At `k ≥ 1` with `s` the newest valid pair it is `walReadFrom` (`walReadAt_from`). -/
def walReadAt (I : WalHist) (k : Nat) (s : w64 × w64) : Option StorContents :=
  walFoldChkFrom ⟨walLastHS (I.take k), none, entryID.mk s.2 s.1, []⟩
    ((walLive (I.drop k)).filter (walKeep (uint.nat (walLastHS I).Commit')))

/-! ## The loop over an operation's records -/

/-- Whether an operation is a snapshot record of index `i`. -/
def snapAt (i : w64) : WalOp → Bool
  | .snap m _ => decide (m.Index' = i)
  | .save _ _ => false
  | .drop _ => false

/-- **The loop over one operation's records** (`opDs`), as one step (`raStep_opDs`). -/
def goOp (s : w64 × w64) (st : RAState) : WalOp → Except ReadAllErr RAState
  | .save h es =>
    match es.foldlM (raEnt (uint.nat s.1)) st with
    | none => .error .sliceOutOfRange
    | some st1 => .ok (if es = [] ∧ hsEmptyP h then st1 else raSt s st1 (phsNext st1.hs h))
  | .snap m _ => raSnap s st (m.Index', m.Term')
  | .drop h => raDrop s st h

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem hsEmptyP_eq {h : HardStateM} (he : hsEmptyP h) : h = hsZero := by
  obtain ⟨t, v, c⟩ := h
  obtain ⟨h1, h2, h3⟩ := he
  simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- What an entry leaves unchanged. -/
theorem raEnt_keep {b : Nat} {st st' : RAState} {e : EntryM} (h : raEnt b st e = some st') :
    st'.md = st.md ∧ st'.hs = st.hs ∧ st'.matched = st.matched ∧ st'.und = st.und ∧ st'.ssd = st.ssd := by
  unfold raEnt at h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold raAlt
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem raEnts_keep {b : Nat} : ∀ {es : List EntryM} {st st' : RAState},
    es.foldlM (raEnt b) st = some st' →
    st'.md = st.md ∧ st'.hs = st.hs ∧ st'.matched = st.matched ∧ st'.und = st.und ∧ st'.ssd = st.ssd
  | [], st, st', h => by simp only [List.foldlM_nil] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | e :: es, st, st', h => by
    simp only [List.foldlM_cons] at h
    cases h1 : raEnt b st e with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      obtain ⟨a1, a2, a3, a4, a5⟩ := raEnt_keep h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := raEnts_keep h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem raStep_entries (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64) :
    ∀ (es : List EntryM) (st : RAState),
    (es.map (fun e => (entryType, M.encEntry e))).foldlM (raStep U s) st =
      match es.foldlM (raEnt (uint.nat s.1)) st with
      | none => .error .sliceOutOfRange
      | some st' => .ok st' := by
  intro es
  induction es with
  | nil => intro st; rfl
  | cons e es ih =>
    intro st
    simp only [List.map_cons, List.foldlM_cons]
    have : raStep U s st (entryType, M.encEntry e) =
        match raEnt (uint.nat s.1) st e with
        | none => .error .sliceOutOfRange
        | some st' => .ok st' := by
      simp [raStep, hU.entry]
    rw [this]
    cases raEnt (uint.nat s.1) st e with
    | none => rfl
    | some st1 =>
      show (es.map _).foldlM (raStep U s) st1 = _
      rw [ih]
      simp only [Option.bind_eq_bind, Option.bind_some]

theorem raStep_opDs (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (st : RAState) (o : WalOp)
    (hn : ∀ h es, o = .save h es → es ≠ [] → hsEmptyP h → st.hs = h) :
    (opDs M o).foldlM (raStep U s) st = goOp s st o := by
  cases o with
  | save h es =>
    simp only [opDs, List.foldlM_append, raStep_entries U M hU, goOp]
    cases hf : es.foldlM (raEnt (uint.nat s.1)) st with
    | none => rfl
    | some st1 =>
      have hk := raEnts_keep hf
      show (if es = [] ∧ hsEmptyP h then [] else [(stateType, M.encState h)]).foldlM (raStep U s) _ = _
      by_cases he : es = [] ∧ hsEmptyP h
      · simp [he]; rfl
      · simp only [if_neg he]
        have hp : phsNext st1.hs h = h := by
          by_cases hE : hsEmptyP h
          · have hne : es ≠ [] := fun h0 => he ⟨h0, hE⟩
            rw [phsNext_empty _ _ hE, hk.2.1]; exact hn h es rfl hne hE
          · unfold phsNext; exact ite_eq_right_iff.mpr (fun h1 => absurd h1 hE)
        simp [hp, raStep, hU.state, stateType, entryType]
  | snap m al =>
    simp [opDs, goOp, raStep, hU.snap, snapshotType, entryType, stateType, metadataType, crcType]
  | drop h =>
    simp [opDs, goOp, raStep, hU.drop, snapDropType, snapshotType, entryType, stateType, metadataType,
      crcType]

/-- An operation's step moves the loop's hard state as the running state, and keeps the metadata. -/
theorem goOp_hs {s : w64 × w64} {st st' : RAState} {o : WalOp} (h : goOp s st o = .ok st') :
    st'.hs = opHS st.hs o ∧ st'.md = st.md := by
  cases o with
  | save hh es =>
    simp only [goOp] at h
    split at h
    · cases h
    · next st1 hf =>
      have hk := raEnts_keep hf
      cases h
      split
      · next he => exact ⟨by rw [hk.2.1]; exact (phsNext_empty _ _ he.2).symm, hk.1⟩
      · unfold raSt; split <;> exact ⟨by simp only [opHS, hk.2.1], hk.1⟩
  | snap m al =>
    simp only [goOp, raSnap] at h
    repeat' split at h
    all_goals cases h
    all_goals exact ⟨rfl, rfl⟩
  | drop hd =>
    simp only [goOp, raDrop] at h
    repeat' split at h
    all_goals cases h
    all_goals exact ⟨rfl, rfl⟩

theorem raSnap_keep {s : w64 × w64} {st st' : RAState} {p : w64 × w64} (h : raSnap s st p = .ok st') :
    st'.md = st.md ∧ st'.hs = st.hs := by
  simp only [raSnap] at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨rfl, rfl⟩

theorem raDrop_keep {s : w64 × w64} {st st' : RAState} {hd : HardStateM} (h : raDrop s st hd = .ok st') :
    st'.md = st.md ∧ st'.hs = st.hs := by
  simp only [raDrop] at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨rfl, rfl⟩

/-- **A record other than metadata keeps the metadata.** -/
theorem raStep_md_keep {U : WalUnmarshal} {s : w64 × w64} {st st' : RAState} {td : w64 × List w8}
    (h : raStep U s st td = .ok st') (hne : td.1 ≠ metadataType) : st'.md = st.md := by
  unfold raStep at h
  by_cases h1 : td.1 = entryType
  · rw [if_pos h1] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next st1 h2 => cases h; exact (raEnt_keep h2).1
  rw [if_neg h1] at h
  by_cases h2 : td.1 = stateType
  · rw [if_pos h2] at h
    split at h
    · cases h
    · cases h; unfold raSt; split <;> rfl
  rw [if_neg h2, if_neg hne] at h
  by_cases h4 : td.1 = crcType
  · rw [if_pos h4] at h; cases h; rfl
  rw [if_neg h4] at h
  by_cases h5 : td.1 = snapshotType
  · rw [if_pos h5] at h
    split at h
    · cases h
    · exact (raSnap_keep h).1
  rw [if_neg h5] at h
  by_cases h6 : td.1 = snapDropType
  · rw [if_pos h6] at h
    split at h
    · cases h
    · exact (raDrop_keep h).1
  rw [if_neg h6] at h; cases h

/-- **A metadata record sets the metadata.** -/
theorem raStep_md_meta {U : WalUnmarshal} {s : w64 × w64} {st st' : RAState} {td : w64 × List w8}
    (h : raStep U s st td = .ok st') (h3 : td.1 = metadataType) : st'.md.isSome = true := by
  have h1 : td.1 ≠ entryType := by rw [h3]; unfold metadataType entryType; decide
  have h2 : td.1 ≠ stateType := by rw [h3]; unfold metadataType stateType; decide
  unfold raStep at h
  rw [if_neg h1, if_neg h2, if_pos h3] at h
  cases hm : st.md with
  | some d =>
    rw [hm] at h
    by_cases hd : d = td.2
    · simp [hd] at h; subst h; rw [hm]; rfl
    · simp [hd] at h
  | none => rw [hm] at h; simp at h; subst h; rfl

/-- A normalized operation (`normOp p o = o`) writes the state it carries. -/
theorem normOp_fix {p : HardStateM} {o : WalOp} (h : normOp p o = o) :
    ∀ hh es, o = .save hh es → es ≠ [] → hsEmptyP hh → p = hh := by
  intro hh es ho hne hE
  subst ho
  simp only [normOp, if_pos (⟨hne, hE⟩ : es ≠ [] ∧ hsEmptyP hh)] at h
  injection h

/-- **The loop over a normalized history's records is the loop over its operations** (`normFrom st.hs L
= L`: every `Save` of entries with an empty state is after an empty running state). -/
theorem raStep_flatMap (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64) :
    ∀ (L : WalHist) (st : RAState), normFrom st.hs L = L →
    (L.flatMap (opDs M)).foldlM (raStep U s) st = L.foldlM (goOp s) st := by
  intro L
  induction L with
  | nil => intro st _; rfl
  | cons o L ih =>
    intro st hL
    simp only [normFrom, List.cons.injEq] at hL
    obtain ⟨h1, h2⟩ := hL
    simp only [List.flatMap_cons, List.foldlM_append, List.foldlM_cons,
      raStep_opDs U M hU s st o (fun hh es ho hne hE => normOp_fix h1 hh es ho hne hE)]
    cases hg : goOp s st o with
    | error e => rfl
    | ok st' =>
      show (L.flatMap (opDs M)).foldlM (raStep U s) st' = L.foldlM (goOp s) st'
      apply ih
      rw [(goOp_hs hg).1]; exact h2

/-- The loop over operations moves the hard state as the running state, and keeps the metadata. -/
theorem goOps_hs {s : w64 × w64} : ∀ {L : WalHist} {st st' : RAState},
    L.foldlM (goOp s) st = .ok st' → st'.hs = L.foldl opHS st.hs ∧ st'.md = st.md
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | o :: L, st, st', h => by
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨st1, h1, h⟩ := h
    obtain ⟨a1, a2⟩ := goOp_hs h1
    obtain ⟨b1, b2⟩ := goOps_hs h
    exact ⟨by rw [b1, a1]; rfl, b2.trans a2⟩

/-- `undecided` only below the start's index (an undecided start is above the commit). -/
def RAJ (s : w64 × w64) (st : RAState) : Prop :=
  st.und = true → uint.nat st.hs.Commit' < uint.nat s.1

theorem goOp_J {s : w64 × w64} {st st' : RAState} {o : WalOp} (hJ : RAJ s st)
    (h : goOp s st o = .ok st') : RAJ s st' := by
  cases o with
  | save hh es =>
    simp only [goOp] at h
    split at h
    · cases h
    · next st1 hf =>
      have hk := raEnts_keep hf
      cases h
      intro hu
      by_cases he : es = [] ∧ hsEmptyP hh
      · rw [if_pos he] at hu ⊢; rw [hk.2.1]; exact hJ (hk.2.2.2.1 ▸ hu)
      · rw [if_neg he] at hu ⊢
        unfold raSt at hu ⊢
        by_cases hd : (st1.und && decide (uint.nat s.1 ≤ uint.nat (phsNext st1.hs hh).Commit')) = true
        · rw [if_pos hd] at hu; cases hu
        · rw [if_neg hd] at hu ⊢
          simp only at hu ⊢
          simp only [hu, Bool.true_and, decide_eq_true_eq] at hd
          omega
  | snap m al =>
    simp only [goOp, raSnap] at h
    repeat' split at h
    all_goals cases h
    all_goals (intro hu; simp_all [RAJ])
  | drop hd =>
    simp only [goOp, raDrop] at h
    repeat' split at h
    all_goals cases h
    all_goals (intro hu; simp_all [RAJ])

theorem goOps_J {s : w64 × w64} : ∀ {L : WalHist} {st st' : RAState}, RAJ s st →
    L.foldlM (goOp s) st = .ok st' → RAJ s st'
  | [], st, st', hJ, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hJ
  | o :: L, st, st', hJ, h => by
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨st1, h1, h⟩ := h
    exact goOps_J (goOp_J hJ h1) h

/-! ## The loop against the fold of the live history at a fixed base (R3-38)

The fold the reader computes is over the live history (`walLive`: a snapshot record a later drop
record drops is not there). Go's loop meets such a record before the drop record that drops it: at
the start's index and above the commit it clears the entries and keeps the log without it in `alt`
(`undecided`), which the drop record restores. Under `walCommitMono` (`cmonoFrom`) the records Go
treats so are exactly those the reader drops: a record of the start's index is dropped iff a later
drop record's commit is below the index, and a commit at or above it (deciding the start) is never
followed by a lower drop commit. The simulation's relation `RAInv` is between Go's variables and the
reader's fold of the records handled so far, live as the future `R` decides (`liveHd`). -/

/-- **The commits are monotone from the running state `p`** (`walCommitMono` of a suffix). -/
def cmonoFrom : HardStateM → WalHist → Prop
  | _, [] => True
  | p, .save h _ :: L => (hsEmptyP h ∨ uint.nat p.Commit' ≤ uint.nat h.Commit') ∧ cmonoFrom (phsNext p h) L
  | p, .drop h :: L => h.Commit' = p.Commit' ∧ cmonoFrom p L
  | p, .snap _ _ :: L => cmonoFrom p L

theorem cmonoFrom_of : ∀ (A L : WalHist),
    (∀ j (hj : j < L.length), match L[j] with
      | .save h _ => hsEmptyP h ∨ uint.nat (walLastHS (A ++ L.take j)).Commit' ≤ uint.nat h.Commit'
      | .drop h => h.Commit' = (walLastHS (A ++ L.take j)).Commit'
      | .snap _ _ => True) → cmonoFrom (walLastHS A) L
  | _, [], _ => trivial
  | A, o :: L, h => by
    have h0 := h 0 (by simp)
    have ih := cmonoFrom_of (A ++ [o]) L (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this)
    have hA : walLastHS (A ++ [o]) = opHS (walLastHS A) o := by
      rw [walLastHS_eq_foldl, walLastHS_eq_foldl, List.foldl_append]; rfl
    rw [hA] at ih
    cases o with
    | save hh es => exact ⟨by simpa using h0, ih⟩
    | drop hd => exact ⟨by simpa using h0, ih⟩
    | snap m al => exact ih

theorem walCommitMono_cmono {I : WalHist} (h : walCommitMono I) : cmonoFrom hsZero I := by
  have := cmonoFrom_of [] I (fun j hj => by
    have h1 := h j hj
    simp only [List.nil_append]
    generalize I[j] = o at h1 ⊢
    cases o <;> exact h1)
  exact this

theorem cmonoFrom_append : ∀ {p : HardStateM} {A B : WalHist},
    cmonoFrom p (A ++ B) → cmonoFrom (A.foldl opHS p) B
  | _, [], _, h => h
  | p, o :: A, B, h => by
    cases o with
    | save hh es => exact cmonoFrom_append (p := phsNext p hh) (A := A) (B := B) h.2
    | drop hd => exact cmonoFrom_append (p := p) (A := A) (B := B) h.2
    | snap m al => exact cmonoFrom_append (A := A) h

theorem cmonoFrom_suffix {I : WalHist} (h : cmonoFrom hsZero I) (k : Nat) :
    cmonoFrom (walLastHS (I.take k)) (I.drop k) := by
  have := cmonoFrom_append (p := hsZero) (A := I.take k) (B := I.drop k)
    (by rw [List.take_append_drop]; exact h)
  rwa [← walLastHS_eq_foldl] at this

/-- The history as written (`normFrom`) keeps the commits monotone: a `Save` of entries with an empty
state writes the running one. -/
theorem cmonoFrom_normFrom : ∀ {p : HardStateM} {H : WalHist}, cmonoFrom p H → cmonoFrom p (normFrom p H)
  | _, [], _ => trivial
  | p, o :: H, h => by
    cases o with
    | save hh es =>
      simp only [normFrom, normOp, opHS]
      split
      · next he =>
        refine ⟨Or.inr (Nat.le_refl _), ?_⟩
        have e2 : phsNext p hh = p := phsNext_empty p hh he.2
        have h3 := cmonoFrom_normFrom h.2
        rw [e2] at h3
        rw [phsNext_self', e2]; exact h3
      · exact ⟨h.1, cmonoFrom_normFrom h.2⟩
    | drop hd => exact ⟨h.1, cmonoFrom_normFrom h.2⟩
    | snap m al => exact cmonoFrom_normFrom (p := p) (H := H) h

/-- **The future `R` drops a record of index `i`** (`walDropsAfter` of such a record). -/
def dropsIdx (i : w64) (R : WalHist) : Bool :=
  R.any fun o => match o with
    | .drop h => decide (uint.nat h.Commit' < uint.nat i)
    | _ => false

theorem walDropsAfter_idx (m : SnapshotMetadataM) (R : WalHist) :
    walDropsAfter m R = dropsIdx m.Index' R := rfl

theorem cmonoFrom_noDrops {i : w64} : ∀ {p : HardStateM} {R : WalHist},
    uint.nat i ≤ uint.nat p.Commit' → cmonoFrom p R → dropsIdx i R = false
  | _, [], _, _ => rfl
  | p, o :: R, hi, h => by
    cases o with
    | save hh es =>
      have hi' : uint.nat i ≤ uint.nat (phsNext p hh).Commit' := by
        by_cases hE : hsEmptyP hh
        · rw [phsNext_empty _ _ hE]; exact hi
        · rw [phsNext_ne _ _ hE]; rcases h.1 with h1 | h1
          · exact absurd h1 hE
          · omega
      have := cmonoFrom_noDrops hi' h.2
      simpa [dropsIdx] using this
    | drop hd =>
      have := cmonoFrom_noDrops hi h.2
      simp only [dropsIdx, List.any_cons] at this ⊢
      rw [this, h.1]; simp; omega
    | snap m al =>
      have := cmonoFrom_noDrops (R := R) hi h
      simpa [dropsIdx] using this

/-- **The operation as the live history keeps it**, before the future `R`. -/
def liveHd (o : WalOp) (R : WalHist) : WalHist :=
  match o with
  | .drop _ => []
  | .snap m al => if walDropsAfter m R then [] else [.snap m al]
  | .save h es => [.save h es]

theorem walLive_cons (o : WalOp) (R : WalHist) : walLive (o :: R) = liveHd o R ++ walLive R := by
  cases o with
  | save h es => rfl
  | drop h => rfl
  | snap m al => simp only [walLive, liveHd]; split <;> rfl

/-- **The reader's fold, one operation on**, the future `R`. -/
def mStep (c : Nat) (R : WalHist) (x : Option (StorContents × Bool)) (o : WalOp) :
    Option (StorContents × Bool) :=
  x.bind fun p => walFoldChkD p.1 ((liveHd o R).filter (walKeep c)) p.2

theorem mFold_cons (c : Nat) (o : WalOp) (R : WalHist) (x : Option (StorContents × Bool)) :
    (x.bind fun p => walFoldChkD p.1 ((walLive (o :: R)).filter (walKeep c)) p.2) =
      (mStep c R x o).bind fun p => walFoldChkD p.1 ((walLive R).filter (walKeep c)) p.2 := by
  unfold mStep
  rw [Option.bind_assoc]
  congr 1
  funext p
  rw [walLive_cons, List.filter_append, walFoldChkD_append]

/-- **The relation of the loop's variables to the reader's fold `x`** (and its match `mm`) of the
records handled so far, the future `R`: `undecided` below the start; a match only undecided or at or
above the commit; unless the future drops the undecided start, the fold is `ents`; if it does, the fold
is `alt` (`none` without `altOK`), and `ents` is `alt` or `discarded`. -/
structure RAInv (s : w64 × w64) (R : WalHist) (st : RAState) (x : Option (StorContents × Bool))
    (mm : Bool) : Prop where
  j : RAJ s st
  mtc : st.matched = true → st.und = true ∨ uint.nat s.1 ≤ uint.nat st.hs.Commit'
  xb : ∀ σ d, x = some (σ, d) → σ.b = uint.nat s.1 ∧ σ.hs = st.hs
  live : (st.und && dropsIdx s.1 R) = false →
    ∃ σ, x = some (σ, st.disc) ∧ σ.ents = st.ents ∧ st.matched = mm
  dead : (st.und && dropsIdx s.1 R) = true → st.matched = true ∧ mm = false ∧
    (st.altOk = true → (∃ σ, x = some (σ, st.altDisc) ∧ σ.ents = st.alt) ∧
      (st.disc = true ∨ (st.ents = st.alt ∧ st.disc = st.altDisc))) ∧
    (st.altOk = false → x = none)

/-! ### The entries -/

/-- The entries' relation: `y` is the reader's `(ents, discarded)` (`D`: the start undecided and dropped). -/
def EInv (D : Bool) (st : RAState) (y : Option (List EntryM × Bool)) : Prop :=
  (D = false → y = some (st.ents, st.disc)) ∧
  (D = true → (st.altOk = true → y = some (st.alt, st.altDisc) ∧
      (st.disc = true ∨ (st.ents = st.alt ∧ st.disc = st.altDisc))) ∧ (st.altOk = false → y = none))

theorem readEnt_disc {b : Nat} {l : List EntryM} {e : EntryM} :
    ∃ r, readEnt b (l, true) e = some r ∧ (r = ([], false) ∨ r.2 = true) := by
  unfold readEnt
  split
  · exact ⟨_, rfl, Or.inl rfl⟩
  · split
    · exact ⟨_, rfl, Or.inr rfl⟩
    · exact ⟨_, rfl, Or.inr rfl⟩

theorem readEnt_low {b : Nat} {st : List EntryM × Bool} {e : EntryM} {r : List EntryM × Bool}
    (h : readEnt b st e = some r) (hr : r.2 = false) (hd : st.2 = true) : r = ([], false) := by
  unfold readEnt at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; simp_all
    · simp_all

theorem readEnt_low' {b : Nat} {l : List EntryM} {e : EntryM} {r : List EntryM × Bool}
    (h : readEnt b (l, true) e = some r) (hr : r.2 = false) : uint.nat e.Index' ≤ b ∧ r = ([], false) := by
  unfold readEnt at h
  split at h
  · next hle => cases h; exact ⟨hle, rfl⟩
  · split at h
    · cases h; simp at hr
    · simp only [ite_true, Option.some.injEq] at h; subst h; simp at hr

theorem raEnt_einv {b : Nat} {D : Bool} {st st' : RAState} {y : Option (List EntryM × Bool)}
    {e : EntryM} (hD : D = true → st.und = true) (hI : EInv D st y) (h : raEnt b st e = some st') :
    EInv D st' (y.bind fun p => readEnt b p e) := by
  unfold EInv at hI ⊢
  unfold raEnt at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  cases D with
  | false =>
    refine ⟨fun _ => ?_, fun h0 => by cases h0⟩
    rw [hI.1 rfl, Option.bind_some, hr]
  | true =>
    have hu := hD rfl
    obtain ⟨hI1, hI2⟩ := hI.2 rfl
    refine ⟨fun h0 => (by cases h0), fun _ => ?_⟩
    cases hok : st.altOk with
    | false =>
      have hy := hI2 hok
      subst hy
      unfold raAlt
      simp only [hu, hok, Bool.and_false, Bool.false_eq_true, ite_false]
      exact ⟨fun h0 => (by cases h0), fun _ => rfl⟩
    | true =>
      obtain ⟨hy, hdisc⟩ := hI1 hok
      subst hy
      rw [Option.bind_some]
      unfold raAlt
      simp only [hu, hok, Bool.and_self, ite_true]
      cases ha : readEnt b (st.alt, st.altDisc) e with
      | none => exact ⟨fun h0 => (by cases h0), fun _ => rfl⟩
      | some r' =>
        refine ⟨fun _ => ⟨rfl, ?_⟩, fun h0 => by cases h0⟩
        simp only
        rcases hdisc with hd | ⟨he, hd⟩
        · by_cases hr2 : r.2 = true
          · exact Or.inl hr2
          · right
            rw [hd] at hr
            obtain ⟨hle, hr0⟩ := readEnt_low' hr (by simpa using hr2)
            have h5 : readEnt b (st.alt, st.altDisc) e = some ([], false) := by simp [readEnt, hle]
            rw [h5] at ha; cases ha; subst hr0; exact ⟨rfl, rfl⟩
        · rw [he, hd, ha] at hr
          cases hr
          exact Or.inr ⟨rfl, rfl⟩

theorem raEnt_some {b : Nat} {D : Bool} {st : RAState} {y : Option (List EntryM × Bool)}
    {e : EntryM} (hI : EInv D st y) (hy : (y.bind fun p => readEnt b p e).isSome) :
    ∃ st', raEnt b st e = some st' := by
  unfold EInv at hI
  unfold raEnt
  cases D with
  | false =>
    rw [hI.1 rfl, Option.bind_some] at hy
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hy
    exact ⟨_, by rw [hr]; rfl⟩
  | true =>
    obtain ⟨hI1, hI2⟩ := hI.2 rfl
    cases hok : st.altOk with
    | false => rw [hI2 hok] at hy; cases hy
    | true =>
      obtain ⟨hy0, hdisc⟩ := hI1 hok
      rw [hy0, Option.bind_some] at hy
      rcases hdisc with hd | ⟨he, hd⟩
      · obtain ⟨r, hr, -⟩ := readEnt_disc (b := b) (l := st.ents) (e := e)
        exact ⟨_, by rw [hd, hr]; rfl⟩
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hy
        exact ⟨_, by rw [he, hd, hr]; rfl⟩

theorem raEnts_einv {b : Nat} {D : Bool} : ∀ {es : List EntryM} {st st' : RAState}
    {y : Option (List EntryM × Bool)}, (D = true → st.und = true) → EInv D st y →
    es.foldlM (raEnt b) st = some st' → EInv D st' (y.bind fun p => es.foldlM (readEnt b) p)
  | [], st, st', y, _, hI, h => by
    simp only [List.foldlM_nil] at h; cases h
    cases y <;> simpa using hI
  | e :: es, st, st', y, hD, hI, h => by
    simp only [List.foldlM_cons] at h
    cases h1 : raEnt b st e with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      have hI1 := raEnt_einv hD hI h1
      have hu : st1.und = st.und := (raEnt_keep h1).2.2.2.1
      have := raEnts_einv (es := es) (fun h0 => hu ▸ hD h0) hI1 h
      cases y with
      | none => simpa using this
      | some p => simpa [List.foldlM_cons] using this

theorem raEnts_some {b : Nat} {D : Bool} : ∀ {es : List EntryM} {st : RAState}
    {y : Option (List EntryM × Bool)}, (D = true → st.und = true) → EInv D st y →
    (y.bind fun p => es.foldlM (readEnt b) p).isSome → ∃ st', es.foldlM (raEnt b) st = some st'
  | [], st, _, _, _, _ => ⟨st, rfl⟩
  | e :: es, st, y, hD, hI, hy => by
    have hy1 : (y.bind fun p => readEnt b p e).isSome := by
      cases y with
      | none => cases hy
      | some p =>
        simp only [Option.bind_some, List.foldlM_cons] at hy ⊢
        cases hr : readEnt b p e with
        | none => rw [hr] at hy; cases hy
        | some _ => rfl
    obtain ⟨st1, h1⟩ := raEnt_some hI hy1
    have hI1 := raEnt_einv hD hI h1
    have hu : st1.und = st.und := (raEnt_keep h1).2.2.2.1
    obtain ⟨st', h'⟩ := raEnts_some (es := es) (y := y.bind fun p => readEnt b p e)
      (fun h0 => hu ▸ hD h0) hI1 (by
        cases y with
        | none => cases hy
        | some p => simpa [List.foldlM_cons] using hy)
    exact ⟨st', by simp only [List.foldlM_cons, h1]; exact h'⟩

/-! ### One operation -/

theorem dropsIdx_cons_ndrop {i : w64} {o : WalOp} {R : WalHist} (h : ∀ hd, o ≠ .drop hd) :
    dropsIdx i (o :: R) = dropsIdx i R := by
  cases o with
  | drop hd => exact absurd rfl (h hd)
  | _ => simp [dropsIdx]

theorem w64_nat_ne {a b : w64} (h : a ≠ b) : uint.nat a ≠ uint.nat b := by
  intro h'; exact h (by word)

theorem walSaveSnap_atS {σ : StorContents} {m : SnapshotMetadataM} (hb : σ.b = uint.nat m.Index') :
    (walSaveSnap σ m).b = σ.b ∧ (walSaveSnap σ m).hs = σ.hs ∧
      (walSaveSnap σ m).ents = if uint.nat m.Index' ≤ σ.commit then σ.ents else [] := by
  unfold walSaveSnap
  rw [if_neg (by omega)]
  refine ⟨?_, rfl, ?_⟩
  · simp only [StorContents.b] at hb ⊢; exact hb.symm
  · simp only; rw [hb, Nat.sub_self, List.drop_zero]

theorem walSnapDisc_atS {σ : StorContents} {m : SnapshotMetadataM} (hb : σ.b = uint.nat m.Index')
    (d : Bool) : walSnapDisc σ d m = if σ.commit < uint.nat m.Index' then true else d := by
  unfold walSnapDisc
  rw [if_neg (by omega)]
  by_cases hc : σ.commit < uint.nat m.Index' <;> simp [hc, hb]

theorem walFoldChkD_snapBelow {σ : StorContents} {m : SnapshotMetadataM} {al : Bool} {d : Bool}
    (hm : uint.nat m.Index' < σ.b) : walFoldChkD σ [.snap m al] d = some (σ, d) := by
  simp only [walFoldChkD]
  unfold walSaveSnap walSnapDisc
  rw [if_pos hm, if_pos hm]

/-- The relation does not see `snapSinceDrop`. -/
theorem RAInv_ssd {s : w64 × w64} {R : WalHist} {st : RAState} {x : Option (StorContents × Bool)}
    {mm : Bool} (v : w64) (h : RAInv s R st x mm) : RAInv s R { st with ssd := v } x mm :=
  ⟨h.j, h.mtc, h.xb, h.live, h.dead⟩

/-- … nor a future that drops the start the same way. -/
theorem RAInv_fut {s : w64 × w64} {R R' : WalHist} {st : RAState} {x : Option (StorContents × Bool)}
    {mm : Bool} (hR : (st.und && dropsIdx s.1 R) = (st.und && dropsIdx s.1 R')) (h : RAInv s R st x mm) :
    RAInv s R' st x mm :=
  ⟨h.j, h.mtc, h.xb, fun h0 => h.live (hR.trans h0), fun h0 => h.dead (hR.trans h0)⟩

/-- **The model's step on a `Save`**: its entries from the fold's, its hard state the running one. -/
theorem mStep_save {s : w64 × w64} {c : Nat} {R : WalHist} {x : Option (StorContents × Bool)}
    {hh : HardStateM} {es : List EntryM}
    (hxb : ∀ σ d, x = some (σ, d) → σ.b = uint.nat s.1) :
    mStep c R x (.save hh es) = x.bind fun p =>
      (es.foldlM (readEnt (uint.nat s.1)) (p.1.ents, p.2)).map fun r =>
        ({ p.1 with hs := phsNext p.1.hs hh, ents := r.1 }, r.2) := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨σ, d⟩ := p
    simp only [mStep, liveHd, List.filter_cons, walKeep, ite_true, List.filter_nil, Option.bind_some,
      walFoldChkD, hxb σ d rfl]
    cases es.foldlM (readEnt (uint.nat s.1)) (σ.ents, d) <;> rfl

/-- **One operation keeps the relation** (the loop succeeded on it). -/
theorem goOp_inv {s : w64 × w64} {c : Nat} (hc : uint.nat s.1 ≤ c) {o : WalOp} {R : WalHist}
    {st st' : RAState} {x : Option (StorContents × Bool)} {mm : Bool}
    (hI : RAInv s (o :: R) st x mm) (hm : cmonoFrom st.hs (o :: R))
    (hle : ∀ m al, WalOpG.snap m al ∈ liveHd o R → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1)
    (h : goOp s st o = .ok st') :
    RAInv s R st' (mStep c R x o) (mm || ((liveHd o R).filter (walKeep c)).any (snapAt s.1)) := by
  have hJ' := goOp_J hI.j h
  cases o with
  | save hh es =>
    have hD : dropsIdx s.1 (WalOpG.save hh es :: R) = dropsIdx s.1 R :=
      dropsIdx_cons_ndrop (fun _ h0 => by cases h0)
    have hmm : (mm || ((liveHd (WalOpG.save hh es) R).filter (walKeep c)).any (snapAt s.1)) = mm := by
      simp [liveHd, walKeep, snapAt]
    rw [hmm, mStep_save (fun σ d h0 => (hI.xb σ d h0).1)]
    simp only [goOp] at h
    split at h
    · cases h
    · next st1 hf =>
      cases h
      have hk := raEnts_keep hf
      -- the commit moves up
      have hm1 : uint.nat st.hs.Commit' ≤ uint.nat (phsNext st.hs hh).Commit' := by
        by_cases hE : hsEmptyP hh
        · rw [phsNext_empty _ _ hE]; exact Nat.le_refl _
        · rw [phsNext_ne _ _ hE]; rcases hm.1 with h1 | h1
          · exact absurd h1 hE
          · exact h1
      -- the step after the entries
      have hF1 : (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).ents = st1.ents ∧
          (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).disc = st1.disc ∧
          (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).matched = st1.matched ∧
          (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).altOk = st1.altOk ∧
          (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).altDisc = st1.altDisc ∧
          (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).hs = phsNext st.hs hh := by
        by_cases he : es = [] ∧ hsEmptyP hh
        · rw [if_pos he, hk.2.1, phsNext_empty _ _ he.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [if_neg he, hk.2.1]; unfold raSt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hF2 : ((if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).und = st.und ∧
            (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).alt = st1.alt) ∨
          ((if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)).und = false ∧
            uint.nat s.1 ≤ uint.nat (phsNext st.hs hh).Commit') := by
        by_cases he : es = [] ∧ hsEmptyP hh
        · rw [if_pos he]; exact Or.inl ⟨hk.2.2.2.1, rfl⟩
        · rw [if_neg he, hk.2.1]; unfold raSt; split
          · next hd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            exact Or.inr ⟨rfl, hd.2⟩
          · exact Or.inl ⟨hk.2.2.2.1, rfl⟩
      generalize (if es = [] ∧ hsEmptyP hh then st1 else raSt s st1 (phsNext st1.hs hh)) = st' at hJ' hF1 hF2
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hF1
      have hR0 : uint.nat s.1 ≤ uint.nat (phsNext st.hs hh).Commit' → dropsIdx s.1 R = false :=
        fun h0 => cmonoFrom_noDrops h0 hm.2
      -- the same `D` after the step
      have hDD : (st'.und && dropsIdx s.1 R) = (st.und && dropsIdx s.1 (WalOpG.save hh es :: R)) := by
        rw [hD]
        rcases hF2 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · rw [h1]
        · rw [h1, hR0 h2]; simp
      obtain ⟨D, hDdef⟩ : ∃ D, (st.und && dropsIdx s.1 (WalOpG.save hh es :: R)) = D := ⟨_, rfl⟩
      have hEI : EInv D st (x.map fun p => (p.1.ents, p.2)) := by
        refine ⟨fun h0 => ?_, fun h0 => ?_⟩
        · obtain ⟨σ, hx, he, -⟩ := hI.live (hDdef.trans h0)
          rw [hx, Option.map_some, he]
        · obtain ⟨-, -, h1, h2⟩ := hI.dead (hDdef.trans h0)
          refine ⟨fun h3 => ?_, fun h3 => by rw [h2 h3]; rfl⟩
          obtain ⟨⟨σ, hx, he⟩, hd⟩ := h1 h3
          exact ⟨by rw [hx, Option.map_some, he], hd⟩
      have hDu : D = true → st.und = true := fun h0 => by
        have h1 := hDdef.trans h0; simp only [Bool.and_eq_true] at h1; exact h1.1
      have hE1 := raEnts_einv (b := uint.nat s.1) hDu hEI hf
      have hE1' : EInv D st1 (x.bind fun p => es.foldlM (readEnt (uint.nat s.1)) (p.1.ents, p.2)) := by
        cases x <;> exact hE1
      clear hE1 hEI
      refine ⟨hJ', ?_, ?_, ?_, ?_⟩
      · intro hmt
        rw [f3, hk.2.2.1] at hmt
        rcases hF2 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · rw [h1, f6]
          rcases hI.mtc hmt with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (by omega)
        · rw [f6]; exact Or.inr h2
      · intro σ' d' h0
        rcases x with _ | ⟨σ, d⟩
        · cases h0
        · simp only [Option.bind_some, Option.map_eq_some_iff] at h0
          obtain ⟨r, -, h0⟩ := h0
          cases h0
          obtain ⟨hb, hhs⟩ := hI.xb σ d rfl
          exact ⟨by simp only [StorContents.b] at hb ⊢; exact hb, by simp only; rw [hhs, f6]⟩
      · intro h0
        have h0E := hDD.symm.trans h0
        obtain ⟨σ, hx, he, hmt⟩ := hI.live h0E
        have hy := hE1'.1 (hDdef.symm.trans h0E)
        subst hx
        simp only [Option.bind_some] at hy ⊢
        rw [hy, Option.map_some, f2]
        exact ⟨_, rfl, f1.symm, by rw [f3, hk.2.2.1, hmt]⟩
      · intro h0
        have h0E := hDD.symm.trans h0
        obtain ⟨hmt, hmm0, -, -⟩ := hI.dead h0E
        have hF2' : st'.alt = st1.alt := by
          rcases hF2 with ⟨-, h1⟩ | ⟨h1, -⟩
          · exact h1
          · rw [h1] at h0; cases h0
        obtain ⟨hA1, hA2⟩ := hE1'.2 (hDdef.symm.trans h0E)
        refine ⟨by rw [f3, hk.2.2.1, hmt], hmm0, fun h3 => ?_, fun h3 => ?_⟩
        · rw [f4] at h3
          obtain ⟨hy, hd⟩ := hA1 h3
          rcases x with _ | ⟨σ, d⟩
          · cases hy
          · simp only [Option.bind_some] at hy ⊢
            rw [hy, Option.map_some, f5, f1, f2, hF2']
            exact ⟨⟨_, rfl, rfl⟩, hd⟩
        · rw [f4] at h3
          have hy := hA2 h3
          rcases x with _ | ⟨σ, d⟩
          · rfl
          · simp only [Option.bind_some] at hy ⊢
            rw [hy]; rfl
  | snap m al =>
    have hD : dropsIdx s.1 (WalOpG.snap m al :: R) = dropsIdx s.1 R :=
      dropsIdx_cons_ndrop (fun _ h0 => by cases h0)
    have hm' : cmonoFrom st.hs R := hm
    simp only [goOp, raSnap] at h
    by_cases hi : m.Index' = s.1
    · have hkc : walKeep c (WalOpG.snap m al) = true := by
        simp only [walKeep, decide_eq_true_eq]; rw [hi]; exact hc
      rw [if_pos hi] at h
      by_cases ht : m.Term' = s.2
      · rw [if_pos ht] at h
        by_cases hcm : uint.nat st.hs.Commit' < uint.nat m.Index'
        · rw [if_pos hcm] at h
          cases hR : dropsIdx s.1 R with
          | false =>
            -- kept: the reader clears its entries too
            have hlh : liveHd (WalOpG.snap m al) R = [WalOpG.snap m al] := by
              simp only [liveHd, walDropsAfter_idx, hi, hR, Bool.false_eq_true, ite_false]
            rw [hlh]
            have hD0 : (st.und && dropsIdx s.1 (WalOpG.snap m al :: R)) = false := by rw [hD, hR]; simp
            obtain ⟨σ, hx, he, hmt⟩ := hI.live hD0
            obtain ⟨hb, hhs⟩ := hI.xb σ st.disc hx
            have hb' : σ.b = uint.nat m.Index' := by rw [hb, hi]
            obtain ⟨g1, g2, g3⟩ := walSaveSnap_atS (m := m) hb'
            have hcm' : ¬ uint.nat m.Index' ≤ σ.commit := by
              simp only [StorContents.commit]; rw [hhs]; omega
            have hmx : mStep c R x (WalOpG.snap m al) =
                some (walSaveSnap σ m, true) := by
              simp only [mStep, hlh, List.filter_cons, hkc, ite_true, List.filter_nil, hx, Option.bind_some,
                walFoldChkD, walSnapDisc_atS hb']
              rw [if_pos (by simp only [StorContents.commit]; rw [hhs]; exact hcm)]
            rw [hmx]
            have hany : (mm || ([WalOpG.snap m al].filter (walKeep c)).any (snapAt s.1)) = true := by
              simp [hkc, snapAt, hi]
            rw [hany]
            split at h <;> cases h
            all_goals refine ⟨hJ', fun _ => Or.inl (by simp_all), fun σ' d' h0 => ?_, fun _ => ⟨_, rfl, ?_, rfl⟩,
              fun h0 => by simp [hR] at h0⟩
            all_goals first
              | (simp only [Option.some.injEq, Prod.mk.injEq] at h0; obtain ⟨rfl, -⟩ := h0
                 exact ⟨g1.trans hb, g2.trans hhs⟩)
              | (rw [g3, if_neg hcm'])
          | true =>
            -- dropped: the reader skips it; `alt` is the log without it
            have hlh : liveHd (WalOpG.snap m al) R = [] := by
              simp only [liveHd, walDropsAfter_idx, hi, hR, ite_true]
            rw [hlh]
            have hmx : mStep c R x (WalOpG.snap m al) = x := by
              simp only [mStep, hlh, List.filter_nil]; cases x <;> rfl
            rw [hmx]
            simp only [List.filter_nil, List.any_nil, Bool.or_false]
            split at h
            · next hu =>
              cases h
              have hD1 : (st.und && dropsIdx s.1 (WalOpG.snap m al :: R)) = true := by rw [hD, hR, hu]
              obtain ⟨hmt, hmm0, hA1, hA2⟩ := hI.dead hD1
              refine ⟨hJ', fun _ => Or.inl hu, fun σ d h0 => hI.xb σ d h0,
                fun h0 => (by simp [hu, hR] at h0), fun _ => ⟨rfl, hmm0, fun h3 => ?_, hA2⟩⟩
              exact ⟨(hA1 h3).1, Or.inl rfl⟩
            · next hu =>
              cases h
              have hu' : st.und = false := by simpa using hu
              have hD0 : (st.und && dropsIdx s.1 (WalOpG.snap m al :: R)) = false := by rw [hu']
              obtain ⟨σ, hx, he, hmt⟩ := hI.live hD0
              have hmf : st.matched = false := by
                cases hmq : st.matched with
                | false => rfl
                | true =>
                  rcases hI.mtc hmq with h3 | h3
                  · rw [hu'] at h3; cases h3
                  · rw [hi] at hcm; omega
              refine ⟨hJ', fun _ => Or.inl rfl, fun σ d h0 => hI.xb σ d h0,
                fun h0 => (by simp [hR] at h0), fun _ => ⟨rfl, by rw [← hmt, hmf], fun _ => ?_,
                  fun h3 => by cases h3⟩⟩
              exact ⟨⟨σ, hx, he⟩, Or.inl rfl⟩
        · rw [if_neg hcm] at h
          cases h
          have hR : dropsIdx s.1 R = false := cmonoFrom_noDrops (by rw [← hi]; omega) hm'
          have hu : st.und = false := by
            cases hq : st.und with
            | false => rfl
            | true => have := hI.j hq; rw [hi] at hcm; omega
          have hlh : liveHd (WalOpG.snap m al) R = [WalOpG.snap m al] := by
            simp only [liveHd, walDropsAfter_idx, hi, hR, Bool.false_eq_true, ite_false]
          rw [hlh]
          have hD0 : (st.und && dropsIdx s.1 (WalOpG.snap m al :: R)) = false := by rw [hu]
          obtain ⟨σ, hx, he, hmt⟩ := hI.live hD0
          obtain ⟨hb, hhs⟩ := hI.xb σ st.disc hx
          have hb' : σ.b = uint.nat m.Index' := by rw [hb, hi]
          obtain ⟨g1, g2, g3⟩ := walSaveSnap_atS (m := m) hb'
          have hcm' : uint.nat m.Index' ≤ σ.commit := by
            simp only [StorContents.commit]; rw [hhs]; omega
          have hmx : mStep c R x (WalOpG.snap m al) = some (walSaveSnap σ m, st.disc) := by
            simp only [mStep, hlh, List.filter_cons, hkc, ite_true, List.filter_nil, hx, Option.bind_some,
              walFoldChkD, walSnapDisc_atS hb']
            rw [if_neg (by omega)]
          rw [hmx]
          have hany : (mm || ([WalOpG.snap m al].filter (walKeep c)).any (snapAt s.1)) = true := by
            simp [hkc, snapAt, hi]
          rw [hany]
          refine ⟨hJ', fun _ => Or.inr (by simp only; rw [← hi]; omega), fun σ' d' h0 => ?_,
            fun _ => ⟨_, rfl, by rw [g3, if_pos hcm', he], rfl⟩, fun h0 => by simp [hu] at h0⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, -⟩ := h0
          exact ⟨g1.trans hb, g2.trans hhs⟩
      · rw [if_neg ht] at h; cases h
    · rw [if_neg hi] at h
      cases h
      have hmx : mStep c R x (WalOpG.snap m al) = x := by
        rcases x with _ | ⟨σ, d⟩
        · rfl
        · simp only [mStep, Option.bind_some, liveHd]
          split
          · rfl
          · next hnd =>
            by_cases hk : walKeep c (WalOpG.snap m al) = true
            · have hkc : uint.nat m.Index' ≤ c := by simpa [walKeep] using hk
              have hlt : uint.nat m.Index' < σ.b := by
                have := hle m al (by simp [liveHd, hnd]) hkc
                rw [(hI.xb σ d rfl).1]
                have := w64_nat_ne hi
                omega
              simp only [List.filter_cons, hk, ite_true, List.filter_nil]
              exact walFoldChkD_snapBelow hlt
            · simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false, List.filter_nil]; rfl
      rw [hmx]
      have hany : ((liveHd (WalOpG.snap m al) R).filter (walKeep c)).any (snapAt s.1) = false := by
        simp only [liveHd]; split <;> simp [snapAt, hi]
      rw [hany, Bool.or_false]
      exact RAInv_ssd _ (RAInv_fut (by rw [hD]) hI)
  | drop hd =>
    have hD : dropsIdx s.1 (WalOpG.drop hd :: R) =
        (decide (uint.nat hd.Commit' < uint.nat s.1) || dropsIdx s.1 R) := by
      simp [dropsIdx]
    have hmx : mStep c R x (WalOpG.drop hd) = x := by
      simp only [mStep, liveHd, List.filter_nil]; cases x <;> rfl
    rw [hmx]
    simp only [liveHd, List.filter_nil, List.any_nil, Bool.or_false]
    simp only [goOp, raDrop] at h
    split at h
    · next hu =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      have hD1 : (st.und && dropsIdx s.1 (WalOpG.drop hd :: R)) = true := by
        rw [hD, hu.1]; simp [hu.2]
      obtain ⟨hmt, hmm0, hA1, hA2⟩ := hI.dead hD1
      split at h
      · next hok =>
        cases h
        obtain ⟨⟨σ, hx, he⟩, -⟩ := hA1 hok
        refine ⟨hJ', fun h0 => (by cases h0), fun σ d h0 => hI.xb σ d h0, fun _ => ⟨σ, hx, he, hmm0.symm⟩,
          fun h0 => by cases h0⟩
      · cases h
    · next hu =>
      cases h
      have hu' : st.und = false := by
        cases hq : st.und with
        | false => rfl
        | true =>
          have h1 := hI.j hq
          have h2 : hd.Commit' = st.hs.Commit' := hm.1
          rw [hq] at hu
          simp only [Bool.true_and, decide_eq_true_eq] at hu
          rw [h2] at hu; exact absurd h1 hu
      exact RAInv_ssd _ (RAInv_fut (by rw [hu']; rfl) hI)

/-- **The loop over operations keeps the relation**, ending with the reader's fold of the live
history. -/
theorem goOps_inv {s : w64 × w64} {c : Nat} (hc : uint.nat s.1 ≤ c) : ∀ (L : WalHist) (st st' : RAState)
    (x : Option (StorContents × Bool)) (mm : Bool),
    RAInv s L st x mm → cmonoFrom st.hs L →
    (∀ m al, WalOpG.snap m al ∈ walLive L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1) →
    L.foldlM (goOp s) st = .ok st' →
    RAInv s [] st' (x.bind fun p => walFoldChkD p.1 ((walLive L).filter (walKeep c)) p.2)
      (mm || ((walLive L).filter (walKeep c)).any (snapAt s.1))
  | [], st, st', x, mm, hI, _, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have : (x.bind fun p => walFoldChkD p.1 ((walLive []).filter (walKeep c)) p.2) = x := by
      cases x <;> rfl
    have h2 : (mm || ((walLive []).filter (walKeep c)).any (snapAt s.1)) = mm := by simp [walLive]
    rw [this, h2]; exact hI
  | o :: L, st, st', x, mm, hI, hm, hle, h => by
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨st1, h1, h⟩ := h
    have hle' : ∀ m al, WalOpG.snap m al ∈ walLive L → uint.nat m.Index' ≤ c →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm0 => hle m al (by rw [walLive_cons]; exact List.mem_append_right _ hm0)
    have hle1 : ∀ m al, WalOpG.snap m al ∈ liveHd o L → uint.nat m.Index' ≤ c →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm0 => hle m al (by rw [walLive_cons]; exact List.mem_append_left _ hm0)
    have hI1 := goOp_inv hc hI hm hle1 h1
    have hm1 : cmonoFrom st1.hs L := by
      rw [(goOp_hs h1).1]
      cases o with
      | save hh es => exact hm.2
      | drop hd => rw [show opHS st.hs (WalOpG.drop hd) = st.hs from rfl]; exact hm.2
      | snap m al => exact hm
    have := goOps_inv hc L st1 st' _ _ hI1 hm1 hle' h
    rw [mFold_cons, walLive_cons, List.filter_append, List.any_append, ← Bool.or_assoc]
    exact this

/-- **… and the loop succeeds whenever the reader's fold does**, no record of the start's index with
another term. -/
theorem goOps_some {s : w64 × w64} {c : Nat} (hc : uint.nat s.1 ≤ c) : ∀ (L : WalHist) (st : RAState)
    (x : Option (StorContents × Bool)) (mm : Bool),
    RAInv s L st x mm → cmonoFrom st.hs L →
    (∀ m al, WalOpG.snap m al ∈ walLive L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1) →
    (∀ m al, WalOpG.snap m al ∈ L → m.Index' = s.1 → m.Term' = s.2) →
    (x.bind fun p => walFoldChkD p.1 ((walLive L).filter (walKeep c)) p.2).isSome →
    ∃ st', L.foldlM (goOp s) st = .ok st'
  | [], st, _, _, _, _, _, _, _ => ⟨st, rfl⟩
  | o :: L, st, x, mm, hI, hm, hle, hterm, hx => by
    have hle' : ∀ m al, WalOpG.snap m al ∈ walLive L → uint.nat m.Index' ≤ c →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm0 => hle m al (by rw [walLive_cons]; exact List.mem_append_right _ hm0)
    have hle1 : ∀ m al, WalOpG.snap m al ∈ liveHd o L → uint.nat m.Index' ≤ c →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm0 => hle m al (by rw [walLive_cons]; exact List.mem_append_left _ hm0)
    rw [mFold_cons] at hx
    have hx1 : (mStep c L x o).isSome := by
      cases h0 : mStep c L x o with
      | none => rw [h0] at hx; cases hx
      | some _ => rfl
    -- the step succeeds
    have hstep : ∃ st1, goOp s st o = .ok st1 := by
      cases o with
      | save hh es =>
        rw [mStep_save (fun σ d h0 => (hI.xb σ d h0).1)] at hx1
        have hD : dropsIdx s.1 (WalOpG.save hh es :: L) = dropsIdx s.1 L :=
          dropsIdx_cons_ndrop (fun _ h0 => by cases h0)
        obtain ⟨D, hDdef⟩ : ∃ D, (st.und && dropsIdx s.1 (WalOpG.save hh es :: L)) = D := ⟨_, rfl⟩
        have hEI : EInv D st (x.map fun p => (p.1.ents, p.2)) := by
          refine ⟨fun h0 => ?_, fun h0 => ?_⟩
          · obtain ⟨σ, hx0, he, -⟩ := hI.live (hDdef.trans h0)
            rw [hx0, Option.map_some, he]
          · obtain ⟨-, -, h1, h2⟩ := hI.dead (hDdef.trans h0)
            refine ⟨fun h3 => ?_, fun h3 => by rw [h2 h3]; rfl⟩
            obtain ⟨⟨σ, hx0, he⟩, hd⟩ := h1 h3
            exact ⟨by rw [hx0, Option.map_some, he], hd⟩
        have hDu : D = true → st.und = true := fun h0 => by
          have h1 := hDdef.trans h0; simp only [Bool.and_eq_true] at h1; exact h1.1
        obtain ⟨st1, hf⟩ := raEnts_some (b := uint.nat s.1) (es := es) hDu hEI (by
          rcases x with _ | ⟨σ, d⟩
          · cases hx1
          · simp only [Option.bind_some, Option.isSome_map] at hx1
            simpa using hx1)
        exact ⟨_, by simp only [goOp, hf]; rfl⟩
      | snap m al =>
        simp only [goOp, raSnap]
        by_cases hi : m.Index' = s.1
        · rw [if_pos hi, if_pos (hterm m al List.mem_cons_self hi)]
          split <;> (try split) <;> exact ⟨_, rfl⟩
        · rw [if_neg hi]; exact ⟨_, rfl⟩
      | drop hd =>
        simp only [goOp, raDrop]
        split
        · next hu =>
          split
          · exact ⟨_, rfl⟩
          · next hok =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
            have hD1 : (st.und && dropsIdx s.1 (WalOpG.drop hd :: L)) = true := by
              simp [dropsIdx, hu.1, hu.2]
            have := (hI.dead hD1).2.2.2 (by simpa using hok)
            have hmx : mStep c L x (WalOpG.drop hd) = x := by
              simp only [mStep, liveHd, List.filter_nil]; cases x <;> rfl
            rw [hmx, this] at hx1; cases hx1
        · exact ⟨_, rfl⟩
    obtain ⟨st1, h1⟩ := hstep
    have hI1 := goOp_inv hc hI hm hle1 h1
    have hm1 : cmonoFrom st1.hs L := by
      rw [(goOp_hs h1).1]
      cases o with
      | save hh es => exact hm.2
      | drop hd => rw [show opHS st.hs (WalOpG.drop hd) = st.hs from rfl]; exact hm.2
      | snap m al => exact hm
    obtain ⟨st', h'⟩ := goOps_some hc L st1 _ _ hI1 hm1 hle'
      (fun m al hm0 => hterm m al (List.mem_cons_of_mem _ hm0)) hx
    exact ⟨st', by rw [List.foldlM_cons, h1]; exact h'⟩

/-- **The relation at the end** (no future): the fold is the loop's entries. -/
theorem RAInv_end {s : w64 × w64} {st : RAState} {x : Option (StorContents × Bool)} {mm : Bool}
    (h : RAInv s [] st x mm) :
    ∃ σ, x = some (σ, st.disc) ∧ σ.ents = st.ents ∧ σ.hs = st.hs ∧ σ.b = uint.nat s.1 ∧
      st.matched = mm := by
  obtain ⟨σ, hx, he, hm⟩ := h.live (by simp [dropsIdx])
  obtain ⟨hb, hh⟩ := h.xb σ _ hx
  exact ⟨σ, hx, he, hh, hb, hm⟩

/-- **The relation at the start**: not undecided, the fold `σ` (base `s`) with the loop's entries, its
match the loop's (a match only at or above the commit). -/
theorem RAInv_start {s : w64 × w64} {R : WalHist} {st : RAState} {σ : StorContents}
    (hu : st.und = false) (he : σ.ents = st.ents) (hh : σ.hs = st.hs) (hb : σ.b = uint.nat s.1)
    (hmt : st.matched = true → uint.nat s.1 ≤ uint.nat st.hs.Commit') :
    RAInv s R st (some (σ, st.disc)) st.matched :=
  ⟨fun h0 => (by rw [hu] at h0; cases h0), fun h0 => Or.inr (hmt h0),
    fun σ' d h0 => (by cases h0; exact ⟨hb, hh⟩), fun _ => ⟨σ, rfl, he, rfl⟩,
    fun h0 => by rw [hu] at h0; cases h0⟩

/-! ## The headers and the segments -/

theorem chainRecs_map (C : WalCodec) (c : w32) (D : List (w64 × List w8)) :
    (chainRecs C c D).map (fun r => (r.typ, r.data)) = D := by
  induction D generalizing c with
  | nil => rfl
  | cons p D ih => obtain ⟨t, d⟩ := p; simp [chainRecs, ih]

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem raStep_crc (U : WalUnmarshal) (s : w64 × w64) (st : RAState) (d : List w8) :
    raStep U s st (crcType, d) = .ok st := by
  simp [raStep, crcType, entryType, stateType, metadataType]

theorem raStep_meta (U : WalUnmarshal) (s : w64 × w64) (st : RAState) (d : List w8)
    (hmd : st.md = none ∨ st.md = some d) :
    raStep U s st (metadataType, d) = .ok { st with md := some d } := by
  rcases hmd with h | h
  · simp [raStep, h, metadataType, entryType, stateType]
  · simp [raStep, h, metadataType, entryType, stateType]
    cases st; simp only at h; subst h; rfl

theorem raStep_state (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (st : RAState) (h : HardStateM) :
    raStep U s st (stateType, M.encState h) = .ok (raSt s st h) := by
  simp [raStep, hU.state, stateType, entryType]

theorem raStep_snap0 (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (st : RAState) :
    raStep U s st (snapshotType, M.snap0) = raSnap s st (W64 0, W64 0) := by
  simp only [raStep, hU.snap0]
  simp [snapshotType, entryType, stateType, metadataType, crcType]

/-- **A cut's header** (wal.go:914-924): the metadata set (or found equal), the state taken unless
it is empty (the running state repeated: no start decided). -/
theorem raStep_cutHdr (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) (hs : HardStateM) (st : RAState) (hmd : st.md = none ∨ st.md = some md)
    (hJ : RAJ s st) (hhs : st.hs = hs ∨ st.und = false) :
    (cutHdrDs M md hs).foldlM (raStep U s) st =
      .ok { st with md := some md, hs := if hsEmptyP hs then st.hs else hs } := by
  unfold cutHdrDs
  by_cases he : hsEmptyP hs
  · simp only [he, ite_true, List.append_nil, List.foldlM_cons, List.foldlM_nil, raStep_crc,
      except_ok_bind, raStep_meta U s st md hmd]
    rfl
  · simp only [he, ite_false, List.cons_append, List.nil_append, List.foldlM_cons,
      List.foldlM_nil, raStep_crc, except_ok_bind, raStep_meta U s st md hmd, raStep_state U M hU]
    have hnd : (st.und && decide (uint.nat s.1 ≤ uint.nat hs.Commit')) = false := by
      cases hu : st.und with
      | false => rfl
      | true =>
        rcases hhs with h0 | h0
        · have := hJ hu; rw [h0] at this; simp; omega
        · rw [hu] at h0; cases h0
    unfold raSt
    simp only [hnd, Bool.false_eq_true, ite_false]
    rfl

/-- **`Create`'s header** (wal.go:174-183): the metadata, and the snapshot record `(0, 0)`. -/
theorem raStep_hdr (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) :
    (hdrDs M md).foldlM (raStep U s) raInit =
      if s.1 = W64 0 then
        (if s.2 = W64 0 then .ok { raInit with md := some md, matched := true }
         else .error .snapshotMismatch)
      else .ok { raInit with md := some md } := by
  simp only [hdrDs, List.foldlM_cons, List.foldlM_nil, raStep_crc, except_ok_bind,
    raStep_meta U s raInit md (Or.inl rfl), raStep_snap0 U M hU]
  obtain ⟨s1, s2⟩ := s
  by_cases h1 : s1 = W64 0
  · subst h1
    by_cases h2 : s2 = W64 0
    · subst h2; simp [raSnap, raInit]
    · have h2' : ¬ (W64 0 = s2) := fun h0 => h2 h0.symm
      simp only [raSnap, raInit, if_pos rfl, if_neg h2, if_neg h2']
      simp
  · have h1' : ¬ (W64 0 = s1) := fun h0 => h1 h0.symm
    simp only [raSnap, raInit, if_neg h1, if_neg h1']
    simp

/-- The hard state of the fold after `S`, from `walLastHS P`. -/
theorem walFoldChkFrom_lastHS {c : Nat} {σ σ' : StorContents} {P S : WalHist} {d : Bool}
    (hσ : σ.hs = walLastHS P) (h : walFoldChkFrom σ (S.filter (walKeep c)) d = some σ') :
    σ'.hs = walLastHS (P ++ S) := by
  rw [walFoldChkFrom_hs h, walHsStep_filter, hσ, walLastHS_eq, walLastHS_eq, List.foldl_append]

/-- **The loop over the files after the operations `P`** (cut files: header, then the segment's
operations) is the loop over their operations, after the first header's metadata and state. -/
theorem raStep_segs (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) : ∀ (Ss : List WalHist) (P : WalHist) (st : RAState),
    RAJ s st → (st.hs = walLastHS P ∨ (st.hs = hsZero ∧ st.und = false)) →
    (st.md = none ∨ st.md = some md) → normFrom (walLastHS P) Ss.flatten = Ss.flatten →
    (segsDs M md false P Ss).flatten.foldlM (raStep U s) st =
      if Ss = [] then .ok st else Ss.flatten.foldlM (goOp s) { st with md := some md, hs := walLastHS P }
  | [], _, _, _, _, _, _ => rfl
  | S :: Ss, P, st, hJ, hhs, hmd, hN => by
    rw [if_neg (List.cons_ne_nil _ _)]
    have hst1 : (if hsEmptyP (walLastHS P) then st.hs else walLastHS P) = walLastHS P := by
      by_cases hE : hsEmptyP (walLastHS P)
      · rw [if_pos hE]
        rcases hhs with h0 | ⟨h0, -⟩
        · exact h0
        · rw [h0, hsEmptyP_eq hE]
      · rw [if_neg hE]
    have hhdr := raStep_cutHdr U M hU s md (walLastHS P) st hmd hJ
      (hhs.elim Or.inl (fun h0 => Or.inr h0.2))
    have hhdr' : (cutHdrDs M md (walLastHS P)).foldlM (raStep U s) st =
        .ok { st with md := some md, hs := walLastHS P } := by rw [hhdr, hst1]
    rw [List.flatten_cons] at hN
    obtain ⟨hNS, hNSs⟩ := normFrom_append_fix hN
    show ((segHdrDs M md false P ++ S.flatMap (opDs M)) :: segsDs M md false (P ++ S) Ss).flatten.foldlM
      (raStep U s) st = _
    rw [List.flatten_cons, List.flatten_cons, List.foldlM_append, List.foldlM_append, List.foldlM_append]
    simp only [segHdrDs, Bool.false_eq_true, ite_false]
    rw [hhdr', except_ok_bind, raStep_flatMap U M hU s S _ hNS]
    have hJ1 : RAJ s { st with md := some md, hs := walLastHS P } := by
      intro hu
      rcases hhs with h0 | ⟨-, h0⟩
      · rw [← h0]; exact hJ hu
      · simp only at hu; rw [h0] at hu; cases hu
    cases hS : S.foldlM (goOp s) { st with md := some md, hs := walLastHS P } with
    | error e => rfl
    | ok st2 =>
      show (segsDs M md false (P ++ S) Ss).flatten.foldlM (raStep U s) st2 = Ss.flatten.foldlM (goOp s) st2
      obtain ⟨h1, h2⟩ := goOps_hs hS
      have hP : st2.hs = walLastHS (P ++ S) := by
        rw [h1, walLastHS_eq_foldl, walLastHS_eq_foldl, List.foldl_append]
      rw [raStep_segs U M hU s md Ss (P ++ S) st2 (goOps_J hJ1 hS) (Or.inl hP) (Or.inr h2)
        (by rw [walLastHS_eq_foldl, List.foldl_append, ← walLastHS_eq_foldl]; exact hNSs)]
      by_cases hSs : Ss = []
      · subst hSs; rfl
      · rw [if_neg hSs]
        have h2' : st2.md = some md := h2
        have : { st2 with md := some md, hs := walLastHS (P ++ S) } = st2 := by
          rw [← hP, ← h2']
        rw [this]

/-- **The start `Open` chose bounds the snapshot records the read keeps**: the newest valid pair is
within the commit, and every kept record from the read's position is at most its index. -/
theorem validSnaps_bounds {I : WalHist} {k : Nat} {s : w64 × w64}
    (hs : some s = walNewestPair (walValidSnaps I k)) :
    uint.nat s.1 ≤ uint.nat (walLastHS I).Commit' ∧
    ∀ m al, WalOpG.snap m al ∈ walLive (I.drop k) → uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit' →
      uint.nat m.Index' ≤ uint.nat s.1 := by
  refine ⟨?_, fun m al hm hmc => walNewestPair_max hs.symm (m.Index', m.Term') ?_⟩
  · have hmem := walNewestPair_mem hs.symm
    unfold walValidSnaps at hmem
    rcases List.mem_append.1 hmem with h0 | h0
    · split at h0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
        subst h0; simp
      · cases h0
    · obtain ⟨o, -, ho⟩ := List.mem_filterMap.1 h0
      cases o with
      | save _ _ => cases ho
      | drop _ => cases ho
      | snap m' al =>
        simp only at ho
        split at ho
        · next hle => simp only [Option.some.injEq] at ho; subst ho; exact hle
        · cases ho
  · unfold walValidSnaps
    apply List.mem_append_right
    exact List.mem_filterMap.2 ⟨WalOpG.snap m al, hm, by simp [hmc]⟩

/-- A record live from a later position is live from an earlier one (liveness looks only forward). -/
theorem walLive_drop_mono {I : WalHist} {cut k : Nat} (hck : cut ≤ k) {o : WalOp}
    (h : o ∈ walLive (I.drop k)) : o ∈ walLive (I.drop cut) := by
  have e : I.drop cut = (I.drop cut).take (k - cut) ++ I.drop k := by
    conv => lhs; rw [← List.take_append_drop (k - cut) (I.drop cut)]
    rw [List.drop_drop]; congr 2; omega
  rw [e, walLive_append]
  exact List.mem_append_right _ h

/-! ## `snapSinceDrop`: the pending drop (R3-38) -/

/-- **`snapSinceDrop` after an operation**: a snapshot record raises it to its index, a drop record
resets it (wal.go:669-672, :719-721). -/
def ssdStep (x : w64) : WalOp → w64
  | .save _ _ => x
  | .snap m _ => if uint.nat x < uint.nat m.Index' then m.Index' else x
  | .drop _ => W64 0

theorem goOp_ssd {s : w64 × w64} {st st' : RAState} {o : WalOp} (h : goOp s st o = .ok st') :
    st'.ssd = ssdStep st.ssd o := by
  cases o with
  | save hh es =>
    simp only [goOp] at h
    split at h
    · cases h
    · next st1 hf =>
      have hk := raEnts_keep hf
      cases h
      split
      · exact hk.2.2.2.2
      · unfold raSt; split <;> exact hk.2.2.2.2
  | snap m al =>
    simp only [goOp, raSnap] at h
    show st'.ssd = (if uint.nat st.ssd < uint.nat m.Index' then m.Index' else st.ssd)
    generalize (if uint.nat st.ssd < uint.nat m.Index' then m.Index' else st.ssd) = v at h ⊢
    repeat' split at h
    all_goals cases h
    all_goals rfl
  | drop hd =>
    simp only [goOp, raDrop] at h
    repeat' split at h
    all_goals cases h
    all_goals rfl

theorem goOps_ssd {s : w64 × w64} : ∀ {L : WalHist} {st st' : RAState},
    L.foldlM (goOp s) st = .ok st' → st'.ssd = L.foldl ssdStep st.ssd
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | o :: L, st, st', h => by
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨st1, h1, h⟩ := h
    rw [goOps_ssd h, goOp_ssd h1]; rfl

/-- Not a drop record. -/
def notDropB : WalOp → Bool
  | .drop _ => false
  | _ => true

/-- A snapshot record above `c`. -/
def snapAboveB (c : Nat) : WalOp → Bool
  | .snap m _ => decide (c < uint.nat m.Index')
  | _ => false

theorem ssdStep_snap_gt (c : Nat) (v : w64) (m : SnapshotMetadataM) (al : Bool) :
    decide (c < uint.nat (ssdStep v (.snap m al))) =
      (decide (c < uint.nat m.Index') || decide (c < uint.nat v)) := by
  by_cases hv : uint.nat v < uint.nat m.Index'
  · have e : ssdStep v (.snap m al) = m.Index' := by simp [ssdStep, hv]
    rw [e]
    by_cases h1 : c < uint.nat m.Index' <;> by_cases h2 : c < uint.nat v <;> simp [h1, h2] <;> omega
  · have e : ssdStep v (.snap m al) = v := by simp [ssdStep, hv]
    rw [e]
    by_cases h1 : c < uint.nat m.Index' <;> by_cases h2 : c < uint.nat v <;> simp [h1, h2] <;> omega

theorem ssd_foldr (c : Nat) : ∀ (M : WalHist) (x : w64),
    decide (c < uint.nat (M.foldr (fun o v => ssdStep v o) x)) =
      ((M.takeWhile notDropB).any (snapAboveB c) || (M.all notDropB && decide (c < uint.nat x)))
  | [], x => by
    simp only [List.foldr_nil, List.takeWhile_nil, List.any_nil, List.all_nil, Bool.true_and,
      Bool.false_or]
    try exact rfl
  | o :: M, x => by
    have ih := ssd_foldr c M x
    simp only [List.foldr_cons, List.takeWhile_cons, List.all_cons]
    cases o with
    | drop hd =>
      simp [ssdStep, notDropB]
      try word
    | save hh es => simp only [ssdStep, notDropB, ite_true, List.any_cons, snapAboveB, Bool.false_or,
        Bool.true_and]; exact ih
    | snap m al =>
      simp only [notDropB, ite_true, List.any_cons, snapAboveB, Bool.true_and]
      rw [Bool.or_assoc, ← ih]
      exact ssdStep_snap_gt c _ m al

/-- **`snapSinceDrop` above `c`**: a snapshot record above `c` after the last drop record (or the start
value above `c`, no drop record). -/
theorem ssd_fold (c : Nat) (L : WalHist) (x : w64) :
    decide (c < uint.nat (L.foldl ssdStep x)) =
      ((L.reverse.takeWhile notDropB).any (snapAboveB c) || (L.all notDropB && decide (c < uint.nat x))) := by
  rw [List.foldl_eq_foldr_reverse, ssd_foldr, List.all_reverse]

theorem walNeedsDropFrom_eq (I : WalHist) (k : Nat) :
    walNeedsDropFrom I k =
      ((I.drop k).reverse.takeWhile notDropB).any (snapAboveB (uint.nat (walLastHS I).Commit')) := by
  unfold walNeedsDropFrom
  congr 1

theorem ssd_needs (I : WalHist) (k : Nat) :
    decide (uint.nat (walLastHS I).Commit' < uint.nat ((I.drop k).foldl ssdStep (W64 0))) =
      walNeedsDropFrom I k := by
  rw [ssd_fold, walNeedsDropFrom_eq]
  have h0 : uint.nat (W64 0) = 0 := by word
  simp [h0]

/-! ## The tail of `ReadAll` -/

/-- What a successful `ReadAll` returns: a match, and the loop's variables. -/
theorem readAllFold_ok {U : WalUnmarshal} {s : w64 × w64} {write : Bool} {recs : List WalRec}
    {stop : WalStop} {r : List w8 × HardStateM × List EntryM}
    (h : readAllFold U s write recs stop = .ok r) :
    ∃ st, (recs.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st ∧
      st.matched = true ∧ r = (st.md.getD [], st.hs, st.ents) := by
  unfold readAllFold at h
  rw [except_bind_ok] at h
  obtain ⟨st, h1, h⟩ := h
  refine ⟨st, h1, ?_⟩
  by_cases hc : (if write then stop ≠ .eof else stop ≠ .eof ∧ stop.unexpectedEOF = false)
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    by_cases hm : st.matched = false
    · rw [if_pos hm] at h; cases h
    · rw [if_neg hm] at h
      simp only [Except.ok.injEq] at h
      exact ⟨by simpa using hm, h.symm⟩

/-- `ReadAll` succeeds when the loop does with a match, the stop accepted. -/
theorem readAllFold_of {U : WalUnmarshal} {s : w64 × w64} {write : Bool} {recs : List WalRec}
    {stop : WalStop} {st : RAState}
    (h : (recs.map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st)
    (hm : st.matched = true) (hstop : stop = .eof ∨ (write = false ∧ stop.unexpectedEOF = true)) :
    readAllFold U s write recs stop = .ok (st.md.getD [], st.hs, st.ents) := by
  unfold readAllFold
  rw [h, except_ok_bind]
  have hc : ¬ (if write then stop ≠ .eof else stop ≠ .eof ∧ stop.unexpectedEOF = false) := by
    rcases hstop with h0 | ⟨h1, h2⟩
    · subst h0; cases write <;> simp
    · subst h1; simp [h2]
  rw [if_neg hc, if_neg (by simp [hm])]

/-! ## The main theorems -/

theorem recsOfSegs_drop_map (C : WalCodec) (M : WalMarshal) (md : List w8) {Spre : List WalHist}
    (hpre : Spre ≠ []) (Ss : List WalHist) :
    ((recsOfSegs C M md (Spre ++ Ss)).drop (recsOfSegs C M md Spre).length).map
      (fun r => (r.typ, r.data)) = (segsDs M md false Spre.flatten Ss).flatten := by
  rw [recsOfSegs_append C M md hpre, List.drop_left, chainRecs_map]

theorem recsOfSegs_map (C : WalCodec) (M : WalMarshal) (md : List w8) (Ss : List WalHist) :
    (recsOfSegs C M md Ss).map (fun r => (r.typ, r.data)) = (segsDs M md true [] Ss).flatten := by
  rw [recsOfSegs, chainRecs_map]

theorem flatten_append_drop {Spre Ss : List WalHist} :
    (Spre ++ Ss).flatten.drop Spre.flatten.length = Ss.flatten := by
  rw [List.flatten_append, List.drop_left]

theorem flatten_append_take {Spre Ss : List WalHist} :
    (Spre ++ Ss).flatten.take Spre.flatten.length = Spre.flatten := by
  rw [List.flatten_append, List.take_left]

/-- **The loop over the operations `L`, from the read's start `σ0`**: its result is the reader's
fold of the live operations from `σ0`. -/
theorem goOps_read {s : w64 × w64} {c : Nat} (hc : uint.nat s.1 ≤ c) {L : WalHist} {st0 st : RAState}
    {σ0 : StorContents} (hu : st0.und = false) (he : σ0.ents = st0.ents) (hh : σ0.hs = st0.hs)
    (hb : σ0.b = uint.nat s.1) (hmt : st0.matched = true → uint.nat s.1 ≤ uint.nat st0.hs.Commit')
    (hm : cmonoFrom st0.hs L)
    (hle : ∀ m al, WalOpG.snap m al ∈ walLive L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1)
    (h : L.foldlM (goOp s) st0 = .ok st) :
    ∃ σ, walFoldChkD σ0 ((walLive L).filter (walKeep c)) st0.disc = some (σ, st.disc) ∧
      σ.ents = st.ents ∧ σ.hs = st.hs ∧
      st.matched = (st0.matched || ((walLive L).filter (walKeep c)).any (snapAt s.1)) := by
  have := goOps_inv hc L st0 st _ _ (RAInv_start hu he hh hb hmt) hm hle h
  obtain ⟨σ, hx, he', hh', -, hm'⟩ := RAInv_end this
  exact ⟨σ, by simpa using hx, he', hh', hm'⟩

/-- **From a cut file: `ReadAll` succeeds only with `walReadFrom`'s read**, and the metadata `md`.
The WAL's segments are `Spre ++ Ss` (`Spre`'s operations not none), the records read those after
`Spre`'s (`walDecodeFiles_suffix`, with `Ss = Smid ++ [histCut M S n]`), the start the newest valid
pair of the history from the read's position (`Open`'s, `walValidSnaps`); the commits monotone
(`walCommitMono`, R3-38). -/
theorem readAllFold_from {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Spre Ss : List WalHist) (hk : Spre.flatten ≠ []) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (r : List w8 × HardStateM × List EntryM)
    (hs : some s = walNewestPair (walValidSnaps (Spre ++ Ss).flatten Spre.flatten.length))
    (hNo : normFrom hsZero (Spre ++ Ss).flatten = (Spre ++ Ss).flatten)
    (hmono : cmonoFrom hsZero (Spre ++ Ss).flatten)
    (hok : readAllFold U s write
      ((recsOfSegs C M md (Spre ++ Ss)).drop (recsOfSegs C M md Spre).length) stop = .ok r) :
    ∃ σ, walReadFrom (Spre ++ Ss).flatten Spre.flatten.length = some σ ∧ r = (md, σ.hs, σ.ents) := by
  have hpre : Spre ≠ [] := by rintro rfl; exact hk rfl
  have hk0 : Spre.flatten.length ≠ 0 := fun h0 => hk (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  rw [flatten_append_drop] at hle
  obtain ⟨st, hfold, hm, rfl⟩ := readAllFold_ok hok
  rw [recsOfSegs_drop_map C M md hpre, raStep_segs U M hU s md Ss Spre.flatten raInit
    (fun h0 => by cases h0) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
    (normFrom_suffix_fix (by rw [List.flatten_append] at hNo; exact hNo))] at hfold
  by_cases hSs : Ss = []
  · rw [if_pos hSs] at hfold; cases hfold; cases hm
  rw [if_neg hSs] at hfold
  have hnew := walNewest_eq_newestPair (Spre ++ Ss).flatten hk0
  rw [← hs, flatten_append_drop] at hnew
  have hcm := cmonoFrom_suffix hmono Spre.flatten.length
  rw [flatten_append_take, flatten_append_drop] at hcm
  unfold walReadFrom
  simp only [flatten_append_drop, flatten_append_take]
  cases hN : walNewest ((walLive Ss.flatten).filter
      (walKeep (uint.nat (walLastHS (Spre ++ Ss).flatten).Commit'))) with
  | none => rw [hN] at hnew; cases hnew
  | some m =>
    rw [hN, Option.map_some, Option.some.injEq] at hnew
    subst hnew
    obtain ⟨σ', hf, he, hh, -⟩ := goOps_read (σ0 := ⟨walLastHS Spre.flatten, some (SnapshotM.mk [] m),
      entryID.mk m.Term' m.Index', []⟩) hc rfl rfl rfl rfl (fun h0 => by cases h0) hcm hle hfold
    refine ⟨σ', walFoldChkD_from hf, ?_⟩
    rw [← he, ← hh, (goOps_hs hfold).2]; rfl

/-- **… and it succeeds whenever `walReadFrom` does**, the stop accepted, unless a record of the
start's index has another term (`ErrSnapshotMismatch`, which `walReadFrom` does not check). -/
theorem readAllFold_from_complete {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Spre Ss : List WalHist) (hk : Spre.flatten ≠ []) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (σ : StorContents)
    (hs : some s = walNewestPair (walValidSnaps (Spre ++ Ss).flatten Spre.flatten.length))
    (hterm : ∀ m al, WalOpG.snap m al ∈ Ss.flatten → m.Index' = s.1 → m.Term' = s.2)
    (hstop : stop = .eof ∨ (write = false ∧ stop.unexpectedEOF = true))
    (hNo : normFrom hsZero (Spre ++ Ss).flatten = (Spre ++ Ss).flatten)
    (hmono : cmonoFrom hsZero (Spre ++ Ss).flatten)
    (h : walReadFrom (Spre ++ Ss).flatten Spre.flatten.length = some σ) :
    readAllFold U s write
      ((recsOfSegs C M md (Spre ++ Ss)).drop (recsOfSegs C M md Spre).length) stop =
      .ok (md, σ.hs, σ.ents) := by
  have hpre : Spre ≠ [] := by rintro rfl; exact hk rfl
  have hk0 : Spre.flatten.length ≠ 0 := fun h0 => hk (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  rw [flatten_append_drop] at hle
  have hnew := walNewest_eq_newestPair (Spre ++ Ss).flatten hk0
  rw [← hs, flatten_append_drop] at hnew
  have hcm := cmonoFrom_suffix hmono Spre.flatten.length
  rw [flatten_append_take, flatten_append_drop] at hcm
  unfold walReadFrom at h
  simp only [flatten_append_drop, flatten_append_take] at h
  cases hN : walNewest ((walLive Ss.flatten).filter
      (walKeep (uint.nat (walLastHS (Spre ++ Ss).flatten).Commit'))) with
  | none => rw [hN] at h; cases h
  | some m =>
    rw [hN] at h
    rw [hN, Option.map_some, Option.some.injEq] at hnew
    subst hnew
    obtain ⟨dF, hD⟩ := walFoldChkD_of_from h
    obtain ⟨m', al, hm'mem, hidx⟩ := walNewest_mem hN
    have hSs : Ss ≠ [] := by rintro rfl; simp [walLive] at hm'mem
    let σ0 : StorContents := ⟨walLastHS Spre.flatten, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩
    let st0 : RAState := { raInit with md := some md, hs := walLastHS Spre.flatten }
    obtain ⟨st, hfold⟩ := goOps_some hc Ss.flatten st0 (some (σ0, false)) false
      (RAInv_start (st := st0) (σ := σ0) rfl rfl rfl rfl (fun h0 => by cases h0)) hcm hle hterm
      (by rw [Option.bind_some, hD]; rfl)
    obtain ⟨σ', hf, he, hh, hmt⟩ := goOps_read (σ0 := σ0) hc rfl rfl rfl rfl (fun h0 => by cases h0) hcm hle hfold
    have hf2 : walFoldChkD ⟨walLastHS Spre.flatten, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩
        ((walLive Ss.flatten).filter (walKeep (uint.nat (walLastHS (Spre ++ Ss).flatten).Commit'))) false =
        some (σ', st.disc) := hf
    rw [hD, Option.some.injEq, Prod.mk.injEq] at hf2
    obtain ⟨rfl, -⟩ := hf2
    have hmatch : st.matched = true := by
      rw [hmt]
      simp only [st0, raInit, Bool.false_or, List.any_eq_true]
      exact ⟨WalOpG.snap m' al, hm'mem, by simp [snapAt, hidx]⟩
    have hfold' : ((recsOfSegs C M md (Spre ++ Ss)).drop (recsOfSegs C M md Spre).length |>.map
        (fun r => (r.typ, r.data))).foldlM (raStep U (m.Index', m.Term')) raInit = .ok st := by
      rw [recsOfSegs_drop_map C M md hpre, raStep_segs U M hU _ md Ss Spre.flatten raInit
        (fun h0 => by cases h0) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
        (normFrom_suffix_fix (by rw [List.flatten_append] at hNo; exact hNo)), if_neg hSs]
      exact hfold
    rw [readAllFold_of hfold' hmatch hstop, (goOps_hs hfold).2, ← he, ← hh]
    rfl

/-- **The loop over the records of the files from the first**: `Create`'s header, then the
operations. -/
theorem raStep_zero (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (md : List w8) (s : w64 × w64)
    (Ss : List WalHist) (hNo : normFrom hsZero Ss.flatten = Ss.flatten) (hne : Ss ≠ [])
    {st : RAState} (hfold : (segsDs M md true [] Ss).flatten.foldlM (raStep U s) raInit = .ok st) :
    ∃ st0, st0.und = false ∧ st0.md = some md ∧ st0.hs = hsZero ∧ st0.ents = [] ∧ st0.disc = false ∧
      (st0.matched = true → s.1 = W64 0) ∧ (s.1 = W64 0 → s.2 = W64 0 → st0.matched = true) ∧
      st0.ssd = W64 0 ∧ Ss.flatten.foldlM (goOp s) st0 = .ok st := by
  obtain ⟨S, Ss', rfl⟩ : ∃ S Ss', Ss = S :: Ss' := by
    cases Ss with
    | nil => exact absurd rfl hne
    | cons S Ss' => exact ⟨S, Ss', rfl⟩
  simp only [segsDs, segHdrDs, ite_true, List.flatten_cons, List.nil_append] at hfold
  rw [List.foldlM_append, except_bind_ok] at hfold
  obtain ⟨st2, h2, hfold⟩ := hfold
  rw [List.foldlM_append, except_bind_ok] at h2
  obtain ⟨st1, h1, h2⟩ := h2
  rw [raStep_hdr U M hU] at h1
  have hst1 : st1.und = false ∧ st1.md = some md ∧ st1.hs = hsZero ∧ st1.ents = [] ∧
      st1.disc = false ∧ (st1.matched = true → s.1 = W64 0) ∧
      (s.1 = W64 0 → s.2 = W64 0 → st1.matched = true) ∧ st1.ssd = W64 0 := by
    split at h1
    · next hs1 =>
      split at h1
      · simp only [Except.ok.injEq] at h1; subst h1
        exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => hs1, fun _ _ => rfl, rfl⟩
      · next hs2 => exact absurd h1 (by simp)
    · next hs1 =>
      simp only [Except.ok.injEq] at h1; subst h1
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun h0 => (by cases h0), fun h0 => absurd h0 hs1, rfl⟩
  rw [List.flatten_cons] at hNo
  obtain ⟨hNS, hNSs⟩ := normFrom_append_fix hNo
  rw [raStep_flatMap U M hU s S st1 (by rw [hst1.2.2.1]; exact hNS)] at h2
  refine ⟨st1, hst1.1, hst1.2.1, hst1.2.2.1, hst1.2.2.2.1, hst1.2.2.2.2.1, hst1.2.2.2.2.2.1,
    hst1.2.2.2.2.2.2.1, hst1.2.2.2.2.2.2.2, ?_⟩
  rw [List.flatten_cons, List.foldlM_append, h2, except_ok_bind]
  have hJ1 : RAJ s st1 := fun h0 => by rw [hst1.1] at h0; cases h0
  obtain ⟨g1, g2⟩ := goOps_hs h2
  have hP : st2.hs = walLastHS S := by rw [g1, hst1.2.2.1, walLastHS_eq_foldl]
  rw [raStep_segs U M hU s md Ss' S st2 (goOps_J hJ1 h2) (Or.inl hP) (Or.inr (g2.trans hst1.2.1))
    (by rw [walLastHS_eq_foldl]; exact hNSs)] at hfold
  by_cases hSs : Ss' = []
  · subst hSs; rw [if_pos rfl] at hfold; exact hfold
  · rw [if_neg hSs] at hfold
    have g2' : st2.md = some md := g2.trans hst1.2.1
    have : { st2 with md := some md, hs := walLastHS S } = st2 := by
      rw [← hP, ← g2']
    rw [this] at hfold; exact hfold

/-- **From the first file: `ReadAll` succeeds only with the read at the fixed base `s`**, and the
metadata `md`. -/
theorem readAllFold_zero {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Ss : List WalHist) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (r : List w8 × HardStateM × List EntryM)
    (hs : some s = walNewestPair (walValidSnaps Ss.flatten 0))
    (hNo : normFrom hsZero Ss.flatten = Ss.flatten) (hmono : cmonoFrom hsZero Ss.flatten)
    (hok : readAllFold U s write (recsOfSegs C M md Ss) stop = .ok r) :
    ∃ σ, walReadAt Ss.flatten 0 s = some σ ∧ r = (md, σ.hs, σ.ents) := by
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  simp only [List.drop_zero] at hle
  obtain ⟨st, hfold, hm, rfl⟩ := readAllFold_ok hok
  rw [recsOfSegs_map] at hfold
  by_cases hne : Ss = []
  · subst hne
    simp only [segsDs, List.flatten_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hfold
    subst hfold; simp [raInit] at hm
  obtain ⟨st0, hu, hmd, hh0, he0, hd0, hm0, -, -, hf⟩ := raStep_zero U M hU md s Ss hNo hne hfold
  obtain ⟨σ', hf', he, hh, -⟩ := goOps_read (σ0 := ⟨hsZero, none, entryID.mk s.2 s.1, []⟩) hc hu he0.symm
    hh0.symm rfl (fun h0 => by rw [hm0 h0]; simp) (by rw [hh0]; exact hmono) hle hf
  refine ⟨σ', ?_, ?_⟩
  · unfold walReadAt
    rw [List.take_zero, List.drop_zero, show walLastHS [] = hsZero from rfl]
    rw [hd0] at hf'
    exact walFoldChkD_from hf'
  · rw [← he, ← hh, (goOps_hs hf).2, hmd]; rfl

/-- Two folds over operations without a snapshot record, from states of the same hard state,
entries and base index, end in the same hard state and entries. -/
theorem walFoldChkFrom_nosnap : ∀ (L : WalHist) (τ τ' σ σ' : StorContents) (d : Bool),
    (∀ m al, WalOpG.snap m al ∉ L) → τ.hs = τ'.hs → τ.ents = τ'.ents → τ.b = τ'.b →
    walFoldChkFrom τ L d = some σ → walFoldChkFrom τ' L d = some σ' → σ.hs = σ'.hs ∧ σ.ents = σ'.ents := by
  intro L
  induction L with
  | nil =>
    intro τ τ' σ σ' d _ h1 h2 _ h h'
    simp only [walFoldChkFrom, Option.some.injEq] at h h'
    subst h h'; exact ⟨h1, h2⟩
  | cons o L ih =>
    intro τ τ' σ σ' d hns h1 h2 h3 h h'
    cases o with
    | snap m al => exact absurd List.mem_cons_self (hns m al)
    | drop hd =>
      have hns' : ∀ m al, WalOpG.snap m al ∉ L := fun m al hm => hns m al (List.mem_cons_of_mem _ hm)
      simp only [walFoldChkFrom] at h h'
      exact ih τ τ' σ σ' d hns' h1 h2 h3 h h'
    | save hs es =>
      have hns' : ∀ m al, WalOpG.snap m al ∉ L := fun m al hm => hns m al (List.mem_cons_of_mem _ hm)
      simp only [walFoldChkFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h h'
      obtain ⟨ents, hf, h⟩ := h
      obtain ⟨ents', hf', h'⟩ := h'
      rw [h2, h3, hf'] at hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact ih { τ with hs := phsNext τ.hs hs, ents := ents'.1 } { τ' with hs := phsNext τ'.hs hs, ents := ents'.1 }
        σ σ' ents'.2 hns' (by simp only; rw [h1]) rfl h3 h h'

/-- **The fixed-base read from the first file is `walRead`'s when that succeeds** (`walCommitLe`:
W4b's C2 premise): the same hard state and entries. -/
theorem walReadAt_zero_eq {I : WalHist} {s : w64 × w64} {σ σ' : StorContents}
    (hs : some s = walNewestPair (walValidSnaps I 0))
    (hcl : walCommitLe I) (h : walRead I = some σ) (h' : walReadAt I 0 s = some σ') :
    σ'.hs = σ.hs ∧ σ'.ents = σ.ents := by
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  simp only [List.drop_zero] at hle
  unfold walReadAt at h'
  rw [List.take_zero, List.drop_zero, show walLastHS [] = hsZero from rfl] at h'
  unfold walRead at h
  unfold walCommitLe at hcl
  generalize hL : (walLive I).filter (walKeep (uint.nat (walLastHS I).Commit')) = L at h h' hcl
  have hleL : ∀ m al, WalOpG.snap m al ∈ L → uint.nat m.Index' ≤ uint.nat s.1 := by
    intro m al hm
    rw [← hL] at hm
    obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hm
    exact hle m al hm1 (by simpa [walKeep] using hm2)
  by_cases hex : ∃ m al, WalOpG.snap m al ∈ L ∧ uint.nat m.Index' = uint.nat s.1
  · have := walFoldChk_sim (uint.nat s.1) L walFresh ⟨hsZero, none, entryID.mk s.2 s.1, []⟩ σ σ' false false
      hleL hex rfl rfl (by simp [walFresh, StorContents.b])
      ⟨Or.inl (by simp [walFresh]), rfl, fun _ => rfl⟩ hcl h h'
    subst this; exact ⟨rfl, rfl⟩
  · -- the start is `Create`'s `(0, 0)`, and no record is kept
    have hs0 : uint.nat s.1 = 0 := by
      have hmem := walNewestPair_mem hs.symm
      unfold walValidSnaps at hmem
      rcases List.mem_append.1 hmem with h0 | h0
      · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at h0
        subst h0; simp
      · obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 h0
        rw [List.drop_zero] at ho
        cases o with
        | save _ _ => cases hoe
        | drop _ => cases hoe
        | snap m al =>
          simp only at hoe
          split at hoe
          · next hmc =>
            simp only [Option.some.injEq] at hoe
            subst hoe
            exact absurd ⟨m, al, by rw [← hL]; exact List.mem_filter.2 ⟨ho, by simpa [walKeep] using hmc⟩,
              rfl⟩ hex
          · cases hoe
    have hns : ∀ m al, WalOpG.snap m al ∉ L := by
      intro m al hm
      have := hleL m al hm
      exact hex ⟨m, al, hm, by omega⟩
    obtain ⟨e1, e2⟩ := walFoldChkFrom_nosnap L walFresh ⟨hsZero, none, entryID.mk s.2 s.1, []⟩ σ σ' false
      hns rfl rfl
      (by simp [walFresh, StorContents.b, hs0]) h h'
    exact ⟨e1.symm, e2.symm⟩


/-- **… which is `walRead`'s when that succeeds** (`walCommitLe`: W4b's C2 premise), and the
metadata `md`. -/
theorem readAllFold_zero_eq {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Ss : List WalHist) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (r : List w8 × HardStateM × List EntryM) (σ : StorContents)
    (hs : some s = walNewestPair (walValidSnaps Ss.flatten 0))
    (hcl : walCommitLe Ss.flatten) (h : walRead Ss.flatten = some σ)
    (hNo : normFrom hsZero Ss.flatten = Ss.flatten) (hmono : cmonoFrom hsZero Ss.flatten)
    (hok : readAllFold U s write (recsOfSegs C M md Ss) stop = .ok r) :
    r = (md, σ.hs, σ.ents) := by
  obtain ⟨σ', h', rfl⟩ := readAllFold_zero hU md Ss s write stop r hs hNo hmono hok
  obtain ⟨e1, e2⟩ := walReadAt_zero_eq hs hcl h h'
  rw [e1, e2]

/-- **The deviation: `ReadAll` from the first file succeeds where `walRead` fails.** `Save` of the
hard state `{Term 1, Commit 5}` with the entry 6, then `SaveSnapshot({Index 5, Term 1})`: the start
is `(5, 1)` (`walValidSnaps`'s newest: `5 ≤` the commit), and `ReadAll` keeps the entry 6 (offset 0
from the start), where `walRead`'s fold, at base 0 when it meets the entry, fails
(`ErrSliceOutOfRange`'s case). `walCommitLe` holds (vacuously: the fold fails). -/
theorem readAllFold_zero_dev {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (cs : ConfStateM) (ty : raftpb.EntryType) :
    let h : HardStateM := ⟨W64 1, W64 0, W64 5⟩
    let e : EntryM := ⟨W64 1, W64 6, ty, []⟩
    let I : WalHist := [.save h [e], .snap ⟨cs, W64 5, W64 1⟩ true]
    some (W64 5, W64 1) = walNewestPair (walValidSnaps I 0) ∧ walCommitLe I ∧
    walRead I = none ∧
    readAllFold U (W64 5, W64 1) true (recsOfSegs C M md [I]) .eof = .ok (md, h, [e]) := by
  intro h e I
  have hc : walLastHS I = h := by simp [I, walLastHS, phsNext, h]
  have hhs : phsNext hsZero h = h := by simp [phsNext, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [walValidSnaps, hc]; simp [I, h, walNewestPair, walLive, walDropsAfter]
  · intro n τ' hf
    have hkeep : (walLive I).filter (walKeep (uint.nat (walLastHS I).Commit')) = I := by
      rw [hc]; simp [I, h, walKeep, walLive, walDropsAfter]
    rw [hkeep] at hf
    cases n with
    | zero =>
      simp only [List.take_zero, walFoldChkFrom, Option.some.injEq] at hf
      subst hf; simp [walFresh, StorContents.commit, StorContents.last, StorContents.b]
    | succ n =>
      simp [I, walFoldChkFrom, readEnt, walFresh, e, StorContents.b] at hf
  · unfold walRead
    have hkeep : (walLive I).filter (walKeep (uint.nat (walLastHS I).Commit')) = I := by
      rw [hc]; simp [I, h, walKeep, walLive, walDropsAfter]
    rw [hkeep]
    simp [I, walFoldChkFrom, readEnt, walFresh, e, StorContents.b]
  · have hfold : ((recsOfSegs C M md [I]).map (fun r => (r.typ, r.data))).foldlM
        (raStep U (W64 5, W64 1)) raInit =
          .ok ⟨some md, h, [e], true, false, false, [], false, false, W64 5⟩ := by
      rw [recsOfSegs_map]
      simp only [segsDs, segHdrDs, ite_true, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.foldlM_append, raStep_hdr U M hU]
      rw [if_neg (by decide), except_ok_bind]
      rw [raStep_flatMap U M hU _ I _ (by simp [I, normFrom, normOp, hsEmptyP, h, opHS])]
      simp [I, goOp, raEnt, raAlt, raSt, raSnap, raInit, readEnt, e, hhs]
      rfl
    exact readAllFold_of hfold rfl (Or.inl rfl)

end fold

end WalEnc
end EtcdGrove
end Perennial
