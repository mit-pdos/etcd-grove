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
  /-- `ErrSliceOutOfRange` (:533-539): an entry more than one past the entries read. -/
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

/-- The loop's variables: `metadata` (`none` while nil), `state`, `ents`, `match`, `discarded`.
(`w.enti` and `w.snapi` are only written.) -/
structure RAState where
  md : Option (List w8)
  hs : HardStateM
  ents : List EntryM
  matched : Bool
  disc : Bool

/-- The variables before the loop (:506, :517). -/
def raInit : RAState := ⟨none, hsZero, [], false, false⟩

/-- **One iteration of the loop** on a record `(type, data)` with the start snapshot `s = (index,
term)` (`w.start`). An entry (:524-542): `readEnt` is exactly the code (an index at or below the
start's empties `ents`, :527-529; above it, the offset `index - start - 1` must be at most
`len(ents)`, :533, and `ents[:offset]` gets it appended, :541). A state (:545-546) replaces `state`.
Metadata (:548-553) must equal the earlier one. A CRC record (:555-564): checked by the decoder layer
(`decStep`'s `crcRec`). A snapshot (:566-587): one of the start's index must have its term, sets
`match`, and empties `ents` if its index is above `state.Commit`. -/
def raStep (U : WalUnmarshal) (s : w64 × w64) (st : RAState) (r : w64 × List w8) :
    Except ReadAllErr RAState :=
  if r.1 = entryType then
    match U.decEntry r.2 with
    | none => .error .panic
    | some e =>
      match readEnt (uint.nat s.1) (st.ents, st.disc) e with
      | none => .error .sliceOutOfRange
      | some r => .ok { st with ents := r.1, disc := r.2 }
  else if r.1 = stateType then
    match U.decState r.2 with
    | none => .error .panic
    | some h => .ok { st with hs := h }
  else if r.1 = metadataType then
    match st.md with
    | some d => if d = r.2 then .ok st else .error .metadataConflict
    | none => .ok { st with md := some r.2 }
  else if r.1 = crcType then .ok st
  else if r.1 = snapshotType then
    match U.decSnap r.2 with
    | none => .error .panic
    | some p =>
      if p.1 = s.1 then
        if p.2 = s.2 then
          .ok { st with matched := true,
                        ents := if uint.nat st.hs.Commit' < uint.nat p.1 then [] else st.ents,
                        disc := if uint.nat st.hs.Commit' < uint.nat p.1 then true else st.disc }
        else .error .snapshotMismatch
      else .ok st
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
    match es.foldlM (readEnt (uint.nat s.1)) (st.ents, st.disc) with
    | none => .error .sliceOutOfRange
    | some r => .ok { st with ents := r.1, disc := r.2, hs := phsNext st.hs h }
  | .snap m _ =>
    if m.Index' = s.1 then
      if m.Term' = s.2 then
        .ok { st with matched := true,
                      ents := if uint.nat st.hs.Commit' < uint.nat m.Index' then [] else st.ents,
                      disc := if uint.nat st.hs.Commit' < uint.nat m.Index' then true else st.disc }
      else .error .snapshotMismatch
    else .ok st
  -- (R3-38, not modeled yet) `raStep` has no `snapDropType` branch: a drop record is its
  -- `unexpectedType`; the theorems below take histories without drop records (`walNoDrop`)
  | .drop _ => .error .unexpectedType

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem hsEmptyP_eq {h : HardStateM} (he : hsEmptyP h) : h = hsZero := by
  obtain ⟨t, v, c⟩ := h
  obtain ⟨h1, h2, h3⟩ := he
  simp only at h1 h2 h3; subst h1 h2 h3; rfl

theorem raStep_entries (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64) :
    ∀ (es : List EntryM) (st : RAState),
    (es.map (fun e => (entryType, M.encEntry e))).foldlM (raStep U s) st =
      match es.foldlM (readEnt (uint.nat s.1)) (st.ents, st.disc) with
      | none => .error .sliceOutOfRange
      | some r => .ok { st with ents := r.1, disc := r.2 } := by
  intro es
  induction es with
  | nil => intro st; rfl
  | cons e es ih =>
    intro st
    simp only [List.map_cons, List.foldlM_cons]
    have : raStep U s st (entryType, M.encEntry e) =
        match readEnt (uint.nat s.1) (st.ents, st.disc) e with
        | none => .error .sliceOutOfRange
        | some r => .ok { st with ents := r.1, disc := r.2 } := by
      simp [raStep, hU.entry]
    rw [this]
    cases readEnt (uint.nat s.1) (st.ents, st.disc) e with
    | none => rfl
    | some r =>
      obtain ⟨ents, d⟩ := r
      show (es.map _).foldlM (raStep U s) { st with ents := ents, disc := d } = _
      rw [ih]
      simp only [Option.bind_eq_bind, Option.bind_some]

theorem raStep_opDs (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (st : RAState) (o : WalOp)
    (hn : ∀ h es, o = .save h es → es ≠ [] → hsEmptyP h → st.hs = h) :
    (opDs M o).foldlM (raStep U s) st = goOp s st o := by
  cases o with
  | save h es =>
    simp only [opDs, List.foldlM_append, raStep_entries U M hU, goOp]
    cases es.foldlM (readEnt (uint.nat s.1)) (st.ents, st.disc) with
    | none => rfl
    | some r =>
      show (if es = [] ∧ hsEmptyP h then [] else [(stateType, M.encState h)]).foldlM (raStep U s) _ = _
      by_cases he : es = [] ∧ hsEmptyP h
      · have hp : phsNext st.hs h = st.hs := phsNext_empty _ _ he.2
        simp [he, hp]; rfl
      · rw [if_neg he]
        have hp : phsNext st.hs h = h := by
          by_cases hE : hsEmptyP h
          · have hne : es ≠ [] := fun h0 => he ⟨h0, hE⟩
            rw [phsNext_empty _ _ hE]; exact hn h es rfl hne hE
          · unfold phsNext; exact ite_eq_right_iff.mpr (fun h1 => absurd h1 hE)
        simp [hp, raStep, hU.state, stateType, entryType]
  | snap m al =>
    simp [opDs, goOp, raStep, hU.snap, snapshotType, entryType, stateType, metadataType, crcType]
  | drop h =>
    simp [opDs, goOp, raStep, snapDropType, snapshotType, entryType, stateType, metadataType, crcType]

/-- An operation's step moves the loop's hard state as the running state. -/
theorem goOp_hs {s : w64 × w64} {st st' : RAState} {o : WalOp} (h : goOp s st o = .ok st') :
    st'.hs = opHS st.hs o := by
  cases o with
  | save hh es =>
    simp only [goOp] at h
    split at h
    · cases h
    · cases h; rfl
  | snap m al =>
    simp only [goOp] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | drop h => simp only [goOp] at h; cases h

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
      rw [goOp_hs hg]; exact h2

/-! ## The loop against the fold at a fixed base -/

/-- **The loop's variables follow the fold at the base `s`**: the same hard state and entries, the
fold's base index `s`'s. -/
def RARel (s : w64 × w64) (st : RAState) (σ : StorContents) : Prop :=
  st.hs = σ.hs ∧ st.ents = σ.ents ∧ σ.b = uint.nat s.1

theorem w64_nat_ne {a b : w64} (h : a ≠ b) : uint.nat a ≠ uint.nat b := by
  intro h'; exact h (by word)

/-- A snapshot record of the start's index: `walSaveSnap` keeps the base index and empties the
entries exactly where the loop does. -/
theorem walSaveSnap_at {s : w64 × w64} {st : RAState} {σ : StorContents} {m : SnapshotMetadataM}
    (hr : RARel s st σ) (hm : m.Index' = s.1) :
    RARel s { st with matched := true,
                         ents := if uint.nat st.hs.Commit' < uint.nat m.Index' then [] else st.ents,
                         disc := if uint.nat st.hs.Commit' < uint.nat m.Index' then true else st.disc }
      (walSaveSnap σ m) := by
  obtain ⟨h1, h2, h3⟩ := hr
  have hb : ¬ uint.nat m.Index' < σ.b := by rw [h3, hm]; omega
  unfold walSaveSnap
  rw [if_neg hb]
  refine ⟨h1, ?_, by simp only [StorContents.b]; rw [hm]⟩
  have hcm : σ.commit = uint.nat st.hs.Commit' := by rw [h1]; rfl
  have hbs : σ.b = uint.nat m.Index' := by rw [h3, hm]
  show _ = if uint.nat m.Index' ≤ σ.commit then σ.ents.drop (uint.nat m.Index' - σ.b) else []
  rw [hcm, hbs, Nat.sub_self, List.drop_zero, ← h2]
  by_cases hc : uint.nat st.hs.Commit' < uint.nat m.Index'
  · simp only [if_pos hc, if_neg (show ¬ uint.nat m.Index' ≤ uint.nat st.hs.Commit' by omega)]
  · simp only [if_neg hc, if_pos (show uint.nat m.Index' ≤ uint.nat st.hs.Commit' by omega)]

/-- A snapshot record below the start's index changes nothing. -/
theorem walSaveSnap_below {s : w64 × w64} {st : RAState} {σ : StorContents} {m : SnapshotMetadataM}
    (hr : RARel s st σ) (hm : uint.nat m.Index' < uint.nat s.1) : walSaveSnap σ m = σ := by
  unfold walSaveSnap
  rw [if_pos (by rw [hr.2.2]; exact hm)]

/-- `discarded` at a record of the start's index: `ReadAll`'s. -/
theorem walSnapDisc_at {s : w64 × w64} {st : RAState} {σ : StorContents} {m : SnapshotMetadataM}
    (hr : RARel s st σ) (hm : m.Index' = s.1) (d : Bool) :
    walSnapDisc σ d m = if uint.nat st.hs.Commit' < uint.nat m.Index' then true else d := by
  obtain ⟨h1, -, h3⟩ := hr
  have hb : ¬ uint.nat m.Index' < σ.b := by rw [h3, hm]; omega
  have he : uint.nat m.Index' = σ.b := by rw [h3, hm]
  unfold walSnapDisc
  rw [if_neg hb, h1]
  by_cases hc : uint.nat σ.hs.Commit' < uint.nat m.Index' <;>
    simp [hc, he, StorContents.commit]

/-- … and below it, unchanged. -/
theorem walSnapDisc_below {s : w64 × w64} {st : RAState} {σ : StorContents} {m : SnapshotMetadataM}
    (hr : RARel s st σ) (hm : uint.nat m.Index' < uint.nat s.1) (d : Bool) : walSnapDisc σ d m = d := by
  unfold walSnapDisc
  rw [if_pos (by rw [hr.2.2]; exact hm)]

/-- **The loop succeeds only with the fold's result** at the base `s`, over the operations `L` whose
kept snapshot records are at most `s`'s index. -/
theorem goOp_sim_ok (s : w64 × w64) (c : Nat) (hc : uint.nat s.1 ≤ c) :
    ∀ (L : WalHist) (st st' : RAState) (σ : StorContents),
    RARel s st σ →
    (∀ m al, WalOpG.snap m al ∈ L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1) →
    L.foldlM (goOp s) st = .ok st' →
    ∃ σ', walFoldChkD σ (L.filter (walKeep c)) st.disc = some (σ', st'.disc) ∧ RARel s st' σ' ∧ st'.md = st.md ∧
      st'.matched = (st.matched || L.any (snapAt s.1)) := by
  intro L
  induction L with
  | nil =>
    intro st st' σ hr _ h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨σ, rfl, hr, rfl, by simp⟩
  | cons o L ih =>
    intro st st' σ hr hle h
    have hle' : ∀ m al, WalOpG.snap m al ∈ L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_cons_of_mem _ hm)
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨st1, h1, h⟩ := h
    cases o with
    | save hs es =>
      simp only [goOp] at h1
      have hrd : es.foldlM (readEnt (uint.nat s.1)) (st.ents, st.disc) =
          es.foldlM (readEnt σ.b) (σ.ents, st.disc) := by rw [hr.2.1, hr.2.2]
      rw [hrd] at h1
      cases hf : es.foldlM (readEnt σ.b) (σ.ents, st.disc) with
      | none => rw [hf] at h1; cases h1
      | some r =>
        rw [hf] at h1
        simp only [Except.ok.injEq] at h1
        subst h1
        obtain ⟨σ', h2, h3, h4, h5⟩ := ih _ st' { σ with hs := phsNext σ.hs hs, ents := r.1 }
          ⟨by rw [hr.1], rfl, hr.2.2⟩ hle' h
        refine ⟨σ', ?_, h3, h4, ?_⟩
        · simp only [List.filter_cons, walKeep, ite_true, walFoldChkD, hf, Option.bind_eq_bind,
            Option.bind_some]
          exact h2
        · rw [h5]; simp [snapAt]
    | drop hd => simp only [goOp] at h1; cases h1
    | snap m al =>
      simp only [goOp] at h1
      by_cases hmi : m.Index' = s.1
      · rw [if_pos hmi] at h1
        by_cases hmt : m.Term' = s.2
        · rw [if_pos hmt] at h1
          simp only [Except.ok.injEq] at h1
          subst h1
          obtain ⟨σ', h2, h3, h4, h5⟩ := ih _ st' _ (walSaveSnap_at hr hmi) hle' h
          refine ⟨σ', ?_, h3, h4, ?_⟩
          · have hk : walKeep c (WalOpG.snap m al) = true := by
              simp only [walKeep, decide_eq_true_eq]; rw [hmi]; exact hc
            simp only [List.filter_cons, hk, ite_true, walFoldChkD]
            rw [walSnapDisc_at hr hmi]
            exact h2
          · rw [h5]; simp [snapAt, hmi]
        · rw [if_neg hmt] at h1; cases h1
      · rw [if_neg hmi] at h1
        simp only [Except.ok.injEq] at h1
        subst h1
        obtain ⟨σ', h2, h3, h4, h5⟩ := ih _ st' σ hr hle' h
        refine ⟨σ', ?_, h3, h4, ?_⟩
        · by_cases hk : walKeep c (WalOpG.snap m al) = true
          · have hkc : uint.nat m.Index' ≤ c := by simpa [walKeep] using hk
            have hlt : uint.nat m.Index' < uint.nat s.1 := by
              have := hle m al List.mem_cons_self hkc
              have := w64_nat_ne hmi
              omega
            simp only [List.filter_cons, hk, ite_true, walFoldChkD, walSaveSnap_below hr hlt,
              walSnapDisc_below hr hlt]
            exact h2
          · simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false]
            exact h2
        · rw [h5]; simp [snapAt, hmi]

/-- **… and the loop succeeds whenever the fold does**, no record of the start's index with another
term. -/
theorem goOp_sim_complete (s : w64 × w64) (c : Nat) (hc : uint.nat s.1 ≤ c) :
    ∀ (L : WalHist) (st : RAState) (σ σ' : StorContents) (d' : Bool),
    walNoDrop L → RARel s st σ →
    (∀ m al, WalOpG.snap m al ∈ L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1) →
    (∀ m al, WalOpG.snap m al ∈ L → m.Index' = s.1 → m.Term' = s.2) →
    walFoldChkD σ (L.filter (walKeep c)) st.disc = some (σ', d') →
    L.foldlM (goOp s) st = .ok ⟨st.md, σ'.hs, σ'.ents, st.matched || L.any (snapAt s.1), d'⟩ := by
  intro L
  induction L with
  | nil =>
    intro st σ σ' d' _ hr _ _ h
    simp only [List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.foldlM_nil, List.any_nil, Bool.or_false, ← hr.1, ← hr.2.1]
    rfl
  | cons o L ih =>
    intro st σ σ' d' hnd hr hle hterm h
    have hnd' := walNoDrop_cons hnd
    have hle' : ∀ m al, WalOpG.snap m al ∈ L → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_cons_of_mem _ hm)
    have hterm' : ∀ m al, WalOpG.snap m al ∈ L → m.Index' = s.1 → m.Term' = s.2 :=
      fun m al hm => hterm m al (List.mem_cons_of_mem _ hm)
    rw [List.foldlM_cons]
    cases o with
    | save hs es =>
      simp only [List.filter_cons, walKeep, ite_true, walFoldChkD, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h
      obtain ⟨r, hf, h⟩ := h
      have hrd : es.foldlM (readEnt (uint.nat s.1)) (st.ents, st.disc) = some r := by
        rw [hr.2.1, ← hr.2.2]; exact hf
      have hd' := ih { st with ents := r.1, disc := r.2, hs := phsNext st.hs hs }
        { σ with hs := phsNext σ.hs hs, ents := r.1 } σ' d' hnd' ⟨by simp only [hr.1], rfl, hr.2.2⟩ hle' hterm' h
      simp only [goOp, hrd]
      show List.foldlM (goOp s) _ L = _
      rw [hd']
      simp [snapAt]
    | snap m al =>
      by_cases hmi : m.Index' = s.1
      · have hk : walKeep c (WalOpG.snap m al) = true := by
          simp only [walKeep, decide_eq_true_eq]; rw [hmi]; exact hc
        simp only [List.filter_cons, hk, ite_true, walFoldChkD] at h
        rw [walSnapDisc_at hr hmi] at h
        have hd' := ih _ _ σ' d' hnd' (walSaveSnap_at hr hmi) hle' hterm' h
        simp only [goOp, if_pos hmi, if_pos (hterm m al List.mem_cons_self hmi)]
        show List.foldlM (goOp s) _ L = _
        rw [hd']
        simp [snapAt, hmi]
      · have h' : walFoldChkD σ (L.filter (walKeep c)) st.disc = some (σ', d') := by
          by_cases hk : walKeep c (WalOpG.snap m al) = true
          · have hkc : uint.nat m.Index' ≤ c := by simpa [walKeep] using hk
            have hlt : uint.nat m.Index' < uint.nat s.1 := by
              have := hle m al List.mem_cons_self hkc
              have := w64_nat_ne hmi
              omega
            simpa only [List.filter_cons, hk, ite_true, walFoldChkD, walSaveSnap_below hr hlt,
              walSnapDisc_below hr hlt] using h
          · simpa only [List.filter_cons, hk, Bool.false_eq_true, ite_false] using h
        have hd' := ih _ _ σ' d' hnd' hr hle' hterm' h'
        simp only [goOp, if_neg hmi]
        show List.foldlM (goOp s) _ L = _
        rw [hd']
        simp [snapAt, hmi]
    | drop hd => exact absurd List.mem_cons_self (hnd hd)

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
    raStep U s st (stateType, M.encState h) = .ok { st with hs := h } := by
  simp [raStep, hU.state, stateType, entryType]

theorem raStep_snap0 (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (st : RAState) :
    raStep U s st (snapshotType, M.snap0) =
      if W64 0 = s.1 then
        (if W64 0 = s.2 then
          .ok { st with matched := true,
                        ents := if uint.nat st.hs.Commit' < uint.nat (W64 0) then [] else st.ents }
        else .error .snapshotMismatch)
      else .ok st := by
  simp only [raStep, hU.snap0]
  simp [snapshotType, entryType, stateType, metadataType, crcType]

/-- **A cut's header** (wal.go:914-924): the metadata set (or found equal), the state taken unless
it is empty. -/
theorem raStep_cutHdr (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) (hs : HardStateM) (st : RAState) (hmd : st.md = none ∨ st.md = some md) :
    (cutHdrDs M md hs).foldlM (raStep U s) st =
      .ok { st with md := some md, hs := if hsEmptyP hs then st.hs else hs } := by
  unfold cutHdrDs
  by_cases he : hsEmptyP hs
  · simp only [he, ite_true, List.append_nil, List.foldlM_cons, List.foldlM_nil, raStep_crc,
      except_ok_bind, raStep_meta U s st md hmd]
    rfl
  · simp only [he, ite_false, List.cons_append, List.nil_append, List.foldlM_cons,
      List.foldlM_nil, raStep_crc, except_ok_bind, raStep_meta U s st md hmd, raStep_state U M hU]
    rfl

/-- **`Create`'s header** (wal.go:174-183): the metadata, and the snapshot record `(0, 0)`. -/
theorem raStep_hdr (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) :
    (hdrDs M md).foldlM (raStep U s) raInit =
      if s.1 = W64 0 then
        (if s.2 = W64 0 then .ok ⟨some md, hsZero, [], true, false⟩ else .error .snapshotMismatch)
      else .ok ⟨some md, hsZero, [], false, false⟩ := by
  simp only [hdrDs, List.foldlM_cons, List.foldlM_nil, raStep_crc, except_ok_bind,
    raStep_meta U s raInit md (Or.inl rfl), raStep_snap0 U M hU]
  by_cases h1 : s.1 = W64 0
  · rw [if_pos h1.symm, if_pos h1]
    by_cases h2 : s.2 = W64 0
    · rw [if_pos h2.symm, if_pos h2]
      simp only [except_ok_bind]
      rfl
    · rw [if_neg (Ne.symm h2), if_neg h2]
      rfl
  · rw [if_neg (Ne.symm h1), if_neg h1]
    rfl


/-- The hard state of the fold after `S`, from `walLastHS P`. -/
theorem walFoldChkFrom_lastHS {c : Nat} {σ σ' : StorContents} {P S : WalHist} {d : Bool}
    (hσ : σ.hs = walLastHS P) (h : walFoldChkFrom σ (S.filter (walKeep c)) d = some σ') :
    σ'.hs = walLastHS (P ++ S) := by
  rw [walFoldChkFrom_hs h, walHsStep_filter, hσ, walLastHS_eq, walLastHS_eq, List.foldl_append]

/-- **The loop over the files after the operations `P`** (cut files: header, then the segment's
operations), against the fold at the base `s`. -/
theorem raStep_segs_ok (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) (c : Nat) (hc : uint.nat s.1 ≤ c) :
    ∀ (Ss : List WalHist) (P : WalHist) (st st' : RAState) (σ : StorContents),
    st.ents = σ.ents → σ.b = uint.nat s.1 → σ.hs = walLastHS P →
    (st.hs = walLastHS P ∨ st.hs = hsZero) → (st.md = none ∨ st.md = some md) →
    (∀ m al, WalOpG.snap m al ∈ Ss.flatten → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1) →
    normFrom (walLastHS P) Ss.flatten = Ss.flatten →
    (segsDs M md false P Ss).flatten.foldlM (raStep U s) st = .ok st' →
    ∃ σ', walFoldChkD σ (Ss.flatten.filter (walKeep c)) st.disc = some (σ', st'.disc) ∧ st'.ents = σ'.ents ∧
      ((Ss = [] ∧ st' = st ∧ σ' = σ) ∨ (st'.hs = σ'.hs ∧ st'.md = some md)) ∧
      st'.matched = (st.matched || Ss.flatten.any (snapAt s.1)) := by
  intro Ss
  induction Ss with
  | nil =>
    intro P st st' σ he _ _ _ _ _ _ h
    simp only [segsDs, List.flatten_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨σ, rfl, he, Or.inl ⟨rfl, rfl, rfl⟩, by simp⟩
  | cons S Ss ih =>
    intro P st st' σ he hb hσ hst hmd hle hN h
    simp only [segsDs, List.flatten_cons, List.foldlM_append] at h
    rw [except_bind_ok] at h
    obtain ⟨st2, h2, h⟩ := h
    rw [except_bind_ok] at h2
    obtain ⟨st1, h1, h2⟩ := h2
    simp only [segHdrDs, Bool.false_eq_true, ite_false] at h1
    rw [raStep_cutHdr U M hU s md _ st hmd, Except.ok.injEq] at h1
    subst h1
    have hst1 : (if hsEmptyP (walLastHS P) then st.hs else walLastHS P) = walLastHS P := by
      by_cases hE : hsEmptyP (walLastHS P)
      · rw [if_pos hE]
        rcases hst with h0 | h0
        · exact h0
        · rw [h0, hsEmptyP_eq hE]
      · rw [if_neg hE]
    rw [List.flatten_cons] at hN
    obtain ⟨hNS, hNSs⟩ := normFrom_append_fix hN
    rw [raStep_flatMap U M hU s S _ (by simp only; rw [hst1]; exact hNS)] at h2
    have hle1 : ∀ m al, WalOpG.snap m al ∈ S → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_append_left _ hm)
    have hle2 : ∀ m al, WalOpG.snap m al ∈ Ss.flatten → uint.nat m.Index' ≤ c →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_append_right _ hm)
    have hr1 : RARel s { st with md := some md,
                                     hs := if hsEmptyP (walLastHS P) then st.hs else walLastHS P } σ := by
      refine ⟨?_, he, hb⟩
      show (if hsEmptyP (walLastHS P) then st.hs else walLastHS P) = σ.hs
      rw [hσ]
      by_cases hE : hsEmptyP (walLastHS P)
      · rw [if_pos hE]
        rcases hst with h0 | h0
        · exact h0
        · rw [h0, hsEmptyP_eq hE]
      · rw [if_neg hE]
    obtain ⟨σ1, hf1, hr2, hmd2, hm2⟩ := goOp_sim_ok s c hc S _ st2 σ hr1 hle1 h2
    simp only at hmd2 hm2
    have hσ1 : σ1.hs = walLastHS (P ++ S) := walFoldChkFrom_lastHS hσ (walFoldChkD_from hf1)
    obtain ⟨σ', hf, he', hcase, hm'⟩ := ih (P ++ S) st2 st' σ1 hr2.2.1 hr2.2.2 hσ1
      (Or.inl (hr2.1.trans hσ1)) (Or.inr hmd2) hle2
      (by rw [walLastHS_eq_foldl, List.foldl_append, ← walLastHS_eq_foldl]; exact hNSs) h
    refine ⟨σ', ?_, he', ?_, ?_⟩
    · rw [List.flatten_cons, List.filter_append, walFoldChkD_append, hf1, Option.bind_some]
      exact hf
    · right
      rcases hcase with ⟨-, rfl, rfl⟩ | hcase
      · exact ⟨hr2.1, hmd2⟩
      · exact hcase
    · rw [hm', hm2, List.flatten_cons, List.any_append, Bool.or_assoc]

/-- **… and it succeeds whenever the fold does**, no record of the start's index with another term. -/
theorem raStep_segs_complete (U : WalUnmarshal) (M : WalMarshal) (hU : U.Ok M) (s : w64 × w64)
    (md : List w8) (c : Nat) (hc : uint.nat s.1 ≤ c) :
    ∀ (Ss : List WalHist) (P : WalHist) (st : RAState) (σ σ' : StorContents) (d' : Bool),
    st.ents = σ.ents → σ.b = uint.nat s.1 → σ.hs = walLastHS P →
    (st.hs = walLastHS P ∨ st.hs = hsZero) → (st.md = none ∨ st.md = some md) →
    (∀ m al, WalOpG.snap m al ∈ Ss.flatten → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1) →
    (∀ m al, WalOpG.snap m al ∈ Ss.flatten → m.Index' = s.1 → m.Term' = s.2) →
    walNoDrop Ss.flatten → normFrom (walLastHS P) Ss.flatten = Ss.flatten →
    walFoldChkD σ (Ss.flatten.filter (walKeep c)) st.disc = some (σ', d') →
    ∃ st', (segsDs M md false P Ss).flatten.foldlM (raStep U s) st = .ok st' ∧ st'.ents = σ'.ents ∧
      ((Ss = [] ∧ st' = st ∧ σ' = σ) ∨ (st'.hs = σ'.hs ∧ st'.md = some md)) ∧
      st'.matched = (st.matched || Ss.flatten.any (snapAt s.1)) := by
  intro Ss
  induction Ss with
  | nil =>
    intro P st σ σ' d' he _ _ _ _ _ _ _ _ h
    simp only [List.flatten_nil, List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨st, rfl, he, Or.inl ⟨rfl, rfl, rfl⟩, by simp⟩
  | cons S Ss ih =>
    intro P st σ σ' d' he hb hσ hst hmd hle hterm hnd hN h
    have hnd1 : walNoDrop S := fun h hm => hnd h (by rw [List.flatten_cons]; exact List.mem_append_left _ hm)
    have hnd2 : walNoDrop Ss.flatten := fun h hm => hnd h (by rw [List.flatten_cons]; exact List.mem_append_right _ hm)
    have hN' := hN
    rw [List.flatten_cons] at hN'
    obtain ⟨hNS, hNSs⟩ := normFrom_append_fix hN'
    rw [List.flatten_cons, List.filter_append, walFoldChkD_append, Option.bind_eq_some_iff] at h
    obtain ⟨⟨σ1, d1⟩, hf1, h⟩ := h
    have hle1 : ∀ m al, WalOpG.snap m al ∈ S → uint.nat m.Index' ≤ c → uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_append_left _ hm)
    have hle2 : ∀ m al, WalOpG.snap m al ∈ Ss.flatten → uint.nat m.Index' ≤ c →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_append_right _ hm)
    have ht1 : ∀ m al, WalOpG.snap m al ∈ S → m.Index' = s.1 → m.Term' = s.2 :=
      fun m al hm => hterm m al (List.mem_append_left _ hm)
    have ht2 : ∀ m al, WalOpG.snap m al ∈ Ss.flatten → m.Index' = s.1 → m.Term' = s.2 :=
      fun m al hm => hterm m al (List.mem_append_right _ hm)
    have hr1 : RARel s { st with md := some md,
                                     hs := if hsEmptyP (walLastHS P) then st.hs else walLastHS P } σ := by
      refine ⟨?_, he, hb⟩
      show (if hsEmptyP (walLastHS P) then st.hs else walLastHS P) = σ.hs
      rw [hσ]
      by_cases hE : hsEmptyP (walLastHS P)
      · rw [if_pos hE]
        rcases hst with h0 | h0
        · exact h0
        · rw [h0, hsEmptyP_eq hE]
      · rw [if_neg hE]
    have h2 := goOp_sim_complete s c hc S _ σ σ1 d1 hnd1 hr1 hle1 ht1 hf1
    have hσ1 : σ1.hs = walLastHS (P ++ S) := walFoldChkFrom_lastHS hσ (walFoldChkD_from hf1)
    have hb1 : σ1.b = uint.nat s.1 := by
      obtain ⟨σ'', hf'', hr'', -⟩ := goOp_sim_ok s c hc S _ _ σ hr1 hle1 h2
      rw [hf1, Option.some.injEq, Prod.mk.injEq] at hf''
      rw [hf''.1]; exact hr''.2.2
    obtain ⟨st', hfold, he', hcase, hm'⟩ := ih (P ++ S)
      ⟨some md, σ1.hs, σ1.ents, _, d1⟩ σ1 σ' d' rfl hb1 hσ1
      (Or.inl hσ1) (Or.inr rfl) hle2 ht2 hnd2
      (by rw [walLastHS_eq_foldl, List.foldl_append, ← walLastHS_eq_foldl]; exact hNSs) h
    refine ⟨st', ?_, he', ?_, ?_⟩
    · simp only [segsDs, segHdrDs, Bool.false_eq_true, ite_false, List.flatten_cons,
        List.foldlM_append, raStep_cutHdr U M hU s md _ st hmd, except_ok_bind]
      have hst1 : (if hsEmptyP (walLastHS P) then st.hs else walLastHS P) = walLastHS P := by
        by_cases hE : hsEmptyP (walLastHS P)
        · rw [if_pos hE]
          rcases hst with h0 | h0
          · exact h0
          · rw [h0, hsEmptyP_eq hE]
        · rw [if_neg hE]
      have hNS' : normFrom ({ st with md := some md, hs := if hsEmptyP (walLastHS P) then st.hs else walLastHS P } : RAState).hs S = S := by
        simp only; rw [hst1]; exact hNS
      rw [raStep_flatMap U M hU s S _ hNS', h2]
      exact hfold
    · right
      rcases hcase with ⟨-, rfl, rfl⟩ | hcase
      · exact ⟨rfl, rfl⟩
      · exact hcase
    · rw [hm', List.flatten_cons, List.any_append, ← Bool.or_assoc]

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

/-- **From a cut file: `ReadAll` succeeds only with `walReadFrom`'s read.** The WAL's segments are
`Spre ++ Ss`, the records read those after `Spre`'s (`walDecodeFiles_suffix`, with
`Ss = Smid ++ [histCut M S n]`), the start the newest valid pair of the history from the read's
position (`Open`'s, `walValidSnaps`). -/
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

/-- **From a cut file: `ReadAll` succeeds only with `walReadFrom`'s read**, and the metadata `md`.
The WAL's segments are `Spre ++ Ss` (`Spre`'s operations not none), the records read those after
`Spre`'s (`walDecodeFiles_suffix`, with `Ss = Smid ++ [histCut M S n]`), the start the newest valid
pair of the history from the read's position (`Open`'s, `walValidSnaps`). -/
theorem readAllFold_from {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Spre Ss : List WalHist) (hk : Spre.flatten ≠ []) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (r : List w8 × HardStateM × List EntryM)
    (hs : some s = walNewestPair (walValidSnaps (Spre ++ Ss).flatten Spre.flatten.length))
    (hNo : normFrom hsZero (Spre ++ Ss).flatten = (Spre ++ Ss).flatten)
    (hND : walNoDrop (Spre ++ Ss).flatten)
    (hok : readAllFold U s write
      ((recsOfSegs C M md (Spre ++ Ss)).drop (recsOfSegs C M md Spre).length) stop = .ok r) :
    ∃ σ, walReadFrom (Spre ++ Ss).flatten Spre.flatten.length = some σ ∧ r = (md, σ.hs, σ.ents) := by
  have hpre : Spre ≠ [] := by rintro rfl; exact hk rfl
  have hk0 : Spre.flatten.length ≠ 0 := fun h0 => hk (List.eq_nil_of_length_eq_zero h0)
  have hLs : walLive Ss.flatten = Ss.flatten := walLive_noDrop fun h hm =>
    hND h (by rw [List.flatten_append]; exact List.mem_append_right _ hm)
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  rw [flatten_append_drop, hLs] at hle
  obtain ⟨st, hfold, hm, rfl⟩ := readAllFold_ok hok
  rw [recsOfSegs_drop_map C M md hpre] at hfold
  have hnew := walNewest_eq_newestPair (Spre ++ Ss).flatten hk0
  rw [← hs, flatten_append_drop, hLs] at hnew
  unfold walReadFrom
  simp only [flatten_append_drop, flatten_append_take, hLs]
  cases hN : walNewest (Ss.flatten.filter (walKeep (uint.nat (walLastHS (Spre ++ Ss).flatten).Commit'))) with
  | none => rw [hN] at hnew; cases hnew
  | some m =>
    rw [hN, Option.map_some, Option.some.injEq] at hnew
    subst hnew
    obtain ⟨σ', hf, he, hcase, -⟩ := raStep_segs_ok U M hU _ md _ hc Ss Spre.flatten raInit st
      ⟨walLastHS Spre.flatten, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩
      rfl rfl rfl (Or.inr rfl) (Or.inl rfl) hle (normFrom_suffix_fix (by rw [List.flatten_append] at hNo; exact hNo)) hfold
    refine ⟨σ', walFoldChkD_from hf, ?_⟩
    rcases hcase with ⟨-, rfl, -⟩ | ⟨hh, hmd⟩
    · simp [raInit] at hm
    · rw [hmd, hh, he]; rfl

/-- **… and it succeeds whenever `walReadFrom` does**, the stop accepted, unless a record of the
start's index has another term (`ErrSnapshotMismatch`, which `walReadFrom` does not check). -/
theorem readAllFold_from_complete {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Spre Ss : List WalHist) (hk : Spre.flatten ≠ []) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (σ : StorContents)
    (hs : some s = walNewestPair (walValidSnaps (Spre ++ Ss).flatten Spre.flatten.length))
    (hterm : ∀ m al, WalOpG.snap m al ∈ Ss.flatten → m.Index' = s.1 → m.Term' = s.2)
    (hstop : stop = .eof ∨ (write = false ∧ stop.unexpectedEOF = true))
    (hNo : normFrom hsZero (Spre ++ Ss).flatten = (Spre ++ Ss).flatten)
    (hND : walNoDrop (Spre ++ Ss).flatten)
    (h : walReadFrom (Spre ++ Ss).flatten Spre.flatten.length = some σ) :
    readAllFold U s write
      ((recsOfSegs C M md (Spre ++ Ss)).drop (recsOfSegs C M md Spre).length) stop =
      .ok (md, σ.hs, σ.ents) := by
  have hpre : Spre ≠ [] := by rintro rfl; exact hk rfl
  have hk0 : Spre.flatten.length ≠ 0 := fun h0 => hk (List.eq_nil_of_length_eq_zero h0)
  have hNDs : walNoDrop Ss.flatten := fun h hm =>
    hND h (by rw [List.flatten_append]; exact List.mem_append_right _ hm)
  have hLs : walLive Ss.flatten = Ss.flatten := walLive_noDrop hNDs
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  rw [flatten_append_drop, hLs] at hle
  have hnew := walNewest_eq_newestPair (Spre ++ Ss).flatten hk0
  rw [← hs, flatten_append_drop, hLs] at hnew
  unfold walReadFrom at h
  simp only [flatten_append_drop, flatten_append_take, hLs] at h
  cases hN : walNewest (Ss.flatten.filter (walKeep (uint.nat (walLastHS (Spre ++ Ss).flatten).Commit'))) with
  | none => rw [hN] at h; cases h
  | some m =>
    rw [hN] at h
    rw [hN, Option.map_some, Option.some.injEq] at hnew
    subst hnew
    obtain ⟨dF, hD⟩ := walFoldChkD_of_from h
    obtain ⟨st, hfold, he, hcase, hm'⟩ := raStep_segs_complete U M hU _ md _ hc Ss Spre.flatten
      raInit _ σ dF rfl rfl rfl (Or.inr rfl) (Or.inl rfl) hle hterm hNDs (normFrom_suffix_fix (by rw [List.flatten_append] at hNo; exact hNo)) hD
    obtain ⟨m', al, hm'mem, hidx⟩ := walNewest_mem hN
    have hmatch : st.matched = true := by
      rw [hm']
      simp only [raInit, Bool.false_or, List.any_eq_true]
      exact ⟨WalOpG.snap m' al, (List.mem_filter.1 hm'mem).1, by simp [snapAt, hidx]⟩
    rcases hcase with ⟨rfl, -, -⟩ | ⟨hh, hmd⟩
    · simp at hm'mem
    · rw [readAllFold_of (by rw [recsOfSegs_drop_map C M md hpre]; exact hfold) hmatch hstop,
        hmd, hh, he]
      rfl

/-- **From the first file: `ReadAll` succeeds only with the read at the fixed base `s`**, and the
metadata `md`. -/
theorem readAllFold_zero {C : WalCodec} {M : WalMarshal} {U : WalUnmarshal} (hU : U.Ok M)
    (md : List w8) (Ss : List WalHist) (s : w64 × w64) (write : Bool)
    (stop : WalStop) (r : List w8 × HardStateM × List EntryM)
    (hs : some s = walNewestPair (walValidSnaps Ss.flatten 0))
    (hNo : normFrom hsZero Ss.flatten = Ss.flatten) (hND : walNoDrop Ss.flatten)
    (hok : readAllFold U s write (recsOfSegs C M md Ss) stop = .ok r) :
    ∃ σ, walReadAt Ss.flatten 0 s = some σ ∧ r = (md, σ.hs, σ.ents) := by
  obtain ⟨hc, hle⟩ := validSnaps_bounds hs
  simp only [List.drop_zero, walLive_noDrop hND] at hle
  obtain ⟨st, hfold, hm, rfl⟩ := readAllFold_ok hok
  rw [recsOfSegs_map] at hfold
  cases Ss with
  | nil =>
    simp only [segsDs, List.flatten_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hfold
    subst hfold; simp [raInit] at hm
  | cons S Ss =>
    simp only [segsDs, segHdrDs, ite_true, List.flatten_cons, List.nil_append] at hfold
    rw [List.foldlM_append, except_bind_ok] at hfold
    obtain ⟨st2, h2, hfold⟩ := hfold
    rw [List.foldlM_append, except_bind_ok] at h2
    obtain ⟨st1, h1, h2⟩ := h2
    rw [raStep_hdr U M hU] at h1
    have hst1 : st1.md = some md ∧ st1.hs = hsZero ∧ st1.ents = [] ∧ st1.disc = false := by
      split at h1
      · split at h1
        · simp only [Except.ok.injEq] at h1; subst h1; exact ⟨rfl, rfl, rfl, rfl⟩
        · cases h1
      · simp only [Except.ok.injEq] at h1; subst h1; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [List.flatten_cons] at hNo
    obtain ⟨hNS, hNSs⟩ := normFrom_append_fix hNo
    rw [raStep_flatMap U M hU s S st1 (by rw [hst1.2.1]; exact hNS)] at h2
    have hle1 : ∀ m al, WalOpG.snap m al ∈ S → uint.nat m.Index' ≤ uint.nat (walLastHS (S :: Ss).flatten).Commit' →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_append_left _ hm)
    have hle2 : ∀ m al, WalOpG.snap m al ∈ Ss.flatten →
        uint.nat m.Index' ≤ uint.nat (walLastHS (S :: Ss).flatten).Commit' →
        uint.nat m.Index' ≤ uint.nat s.1 :=
      fun m al hm => hle m al (List.mem_append_right _ hm)
    obtain ⟨σ1, hf1, hr2, hmd2, -⟩ := goOp_sim_ok s _ hc S st1 st2
      ⟨hsZero, none, entryID.mk s.2 s.1, []⟩ ⟨hst1.2.1, hst1.2.2.1, rfl⟩ hle1 h2
    have hσ1 : σ1.hs = walLastHS S := by
      have := walFoldChkFrom_lastHS (P := []) rfl (walFoldChkD_from hf1)
      simpa using this
    obtain ⟨σ', hf, he, hcase, -⟩ := raStep_segs_ok U M hU s md _ hc Ss S st2 st σ1 hr2.2.1 hr2.2.2 hσ1
      (Or.inl (hr2.1.trans hσ1)) (Or.inr (hmd2.trans hst1.1)) hle2
      (by rw [walLastHS_eq_foldl]; exact hNSs) hfold
    refine ⟨σ', ?_, ?_⟩
    · rw [List.flatten_cons] at hf1 hf
      unfold walReadAt
      rw [List.take_zero, List.drop_zero, walLive_noDrop hND, List.flatten_cons, List.filter_append,
        walFoldChkFrom_append]
      rw [hst1.2.2.2] at hf1
      rw [show walLastHS [] = hsZero from rfl, hf1, Option.bind_some]
      exact walFoldChkD_from hf
    · rcases hcase with ⟨-, rfl, rfl⟩ | ⟨hh, hmd⟩
      · rw [hmd2, hst1.1, hr2.1, hr2.2.1]; rfl
      · rw [hmd, hh, he]; rfl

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
    (hNo : normFrom hsZero Ss.flatten = Ss.flatten) (hND : walNoDrop Ss.flatten)
    (hok : readAllFold U s write (recsOfSegs C M md Ss) stop = .ok r) :
    r = (md, σ.hs, σ.ents) := by
  obtain ⟨σ', h', rfl⟩ := readAllFold_zero hU md Ss s write stop r hs hNo hND hok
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
        (raStep U (W64 5, W64 1)) raInit = .ok ⟨some md, h, [e], true, false⟩ := by
      rw [recsOfSegs_map]
      simp only [segsDs, segHdrDs, ite_true, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.foldlM_append, raStep_hdr U M hU]
      rw [if_neg (by decide), except_ok_bind]
      rw [raStep_flatMap U M hU _ I _ (by simp [I, normFrom, normOp, hsEmptyP, h, opHS])]
      simp [I, goOp, readEnt, e, hhs]
      rfl
    exact readAllFold_of hfold rfl (Or.inl rfl)

end fold

end WalEnc
end EtcdGrove
end Perennial
