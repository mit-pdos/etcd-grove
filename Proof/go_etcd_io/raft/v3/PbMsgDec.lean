/-
**Decoding into a `raftpb.Message`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (#37
stage S3d): the vocabulary of their specs, as `SnapshotMetadata`'s and `Snapshot`'s (`PbSnapDec.lean`).

- `MsgT`: a message's content while it is decoded, its own fields (`MsgFC`, `PbContent.lean`) and its
  responses' contents (decoded into fresh messages whose pointers the message holds; the registered
  instance's `MsgC` pins them as pointers only).
- `msgDecodeInto cd c bs`: `Wire.lean`'s decoder (`Wire.decode msgSchema`) merged into a message holding
  `c`, its sub-messages at depth `cd` (`none` at 0): each `entries` record (7) a fresh entry
  (`entDecodeC`) appended, each `snapshot` record (9) merged into the snapshot held (a fresh empty one
  if none) by `snapDecodeInto (cd - 1)`, each `responses` record (14) a fresh message
  (`msgDecodeInto (cd - 1)`, recursively) appended, a scalar's or `context`'s last record winning
  (`Type` the low 32 bits of its varint, `Reject` its `≠ 0`); the unknown fields appended as the decoder
  leaves them; `msgDecodeC bs` from the empty message (`proto.Unmarshal`: its sub-messages at 9999).
- `msgDecStep cd c num wt bs`: one record's value (`PbModelDecodeField`), after its tag;
  `msgDecodeInto_step` the decoder's loop body over it.
- `msgLen c`: the snapshot's conf state's `csLen` (0 if none), the bound `Snapshot.PbModelDecode` needs.
- `msgDecSt l c`: a `*raftpb.Message` at `l` holding `c` while it is decoded, owned whole (its cells,
  `Context`, its `Entries` and `Responses` slices with their capacities, each entry at `entDecSt`, the
  snapshot at `snapDecSt`, each response at `msgDecSt`, the unknown fields with their capacity);
  `msgDecSt_freeze` makes it the registered `pbMessageC`'s decoded object (`msgPtsCC l (own 1) (own 1)
  true`: entries frozen, the snapshot's levels' hidden fields put into `pbMsg`, the responses' pointers
  kept and their objects dropped).
-/
module

public import Proof.go_etcd_io.raft.v3.PbSnapDec
public import Proof.go_etcd_io.raft.v3.PbContentOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 PbDec

/-! ## The pure decoder -/

section pure
variable [GooseExts]

/-- **A message's content while it is decoded**: its own fields and its responses' contents. -/
inductive MsgT [GooseExts] where
  | mk (f : MsgFC) (resps : List MsgT)

/-- The message's own fields. -/
def MsgT.f : MsgT → MsgFC
  | .mk f _ => f

/-- The message's responses. -/
def MsgT.resps : MsgT → List MsgT
  | .mk _ rs => rs

@[simp] theorem MsgT.f_mk (f : MsgFC) (rs : List MsgT) : (MsgT.mk f rs).f = f := rfl
@[simp] theorem MsgT.resps_mk (f : MsgFC) (rs : List MsgT) : (MsgT.mk f rs).resps = rs := rfl

/-- The message with these unknown fields. -/
def MsgT.setUf (t : MsgT) (u : List w8) : MsgT := .mk { t.f with uf := u } t.resps

/-- The empty message's own fields. -/
def msgFEmpty : MsgFC := ⟨none, none, none, none, none, none, [], none, none, none, none, none, none, []⟩

/-- The empty `Message`. -/
def msgEmpty : MsgT := .mk msgFEmpty []

/-- A scalar or `Context` record's value written into the message's own fields (a varint numbered 1
`Type`, its low 32 bits; 2 `To`, 3 `From`, 4 `Term`, 5 `LogTerm`, 6 `Index`, 8 `Commit`, 11
`RejectHint`, 13 `Vote`; 10 `Reject`, its `≠ 0`; a length-delimited value numbered 12 `Context`). -/
def msgScal (f : MsgFC) (pr : Nat × Wire.FVal) : MsgFC :=
  { f with
    type := ((Wire.lastVarint [pr] 1).map (BitVec.ofNat 32)).or f.type
    to := ((Wire.lastVarint [pr] 2).map (BitVec.ofNat 64)).or f.to
    frm := ((Wire.lastVarint [pr] 3).map (BitVec.ofNat 64)).or f.frm
    term := ((Wire.lastVarint [pr] 4).map (BitVec.ofNat 64)).or f.term
    logTerm := ((Wire.lastVarint [pr] 5).map (BitVec.ofNat 64)).or f.logTerm
    index := ((Wire.lastVarint [pr] 6).map (BitVec.ofNat 64)).or f.index
    commit := ((Wire.lastVarint [pr] 8).map (BitVec.ofNat 64)).or f.commit
    reject := ((Wire.lastVarint [pr] 10).map (· != 0)).or f.reject
    rejectHint := ((Wire.lastVarint [pr] 11).map (BitVec.ofNat 64)).or f.rejectHint
    context := (Wire.lastLen [pr] 12).or f.context
    vote := ((Wire.lastVarint [pr] 13).map (BitVec.ofNat 64)).or f.vote }

/-- A known record's value written into the message, its sub-messages at depth `cd`, a response
decoded by `rd` (`PbModelDecodeField`'s known cases): `none` where a sub-message does not decode. -/
def msgApplyKW (rd : List w8 → Option MsgT) (cd : Nat) (c : MsgT) (pr : Nat × Wire.FVal) :
    Option MsgT :=
  if pr.1 = 7 then
    match pr.2 with
    | .len bs =>
      if cd = 0 then none
      else (entDecodeC bs).map fun e => .mk { c.f with entries := c.f.entries ++ [e] } c.resps
    | _ => some c
  else if pr.1 = 9 then
    match pr.2 with
    | .len bs =>
      if cd = 0 then none
      else (snapDecodeInto (cd - 1) (c.f.snapshot.getD snapEmpty) bs).map fun s =>
        .mk { c.f with snapshot := some s } c.resps
    | _ => some c
  else if pr.1 = 14 then
    match pr.2 with
    | .len bs => if cd = 0 then none else (rd bs).map fun r => .mk c.f (c.resps ++ [r])
    | _ => some c
  else some (.mk (msgScal c.f pr) c.resps)

/-- `bs` decoded into a message holding `c`, its responses decoded by `rd`. -/
def msgDecodeWith (rd : List w8 → Option MsgT) (cd : Nat) (c : MsgT) (bs : List w8) : Option MsgT :=
  (Wire.decode msgSchema bs).bind fun pr =>
    (pr.1.foldlM (msgApplyKW rd cd) c).map fun c' => c'.setUf (c.f.uf ++ pr.2)

/-- **`bs` decoded into a `Message` holding `c`**, its sub-messages at depth `cd` (merging; a response
a fresh message at `cd`, its own sub-messages at `cd - 1`), or `none` where it errs. -/
def msgDecodeInto : Nat → MsgT → List w8 → Option MsgT
  | 0, c, bs => msgDecodeWith (fun _ => none) 0 c bs
  | n + 1, c, bs => msgDecodeWith (msgDecodeInto n msgEmpty) (n + 1) c bs

/-- How a response is decoded when the sub-messages are at depth `cd` (none at 0). -/
def msgRec : Nat → List w8 → Option MsgT
  | 0 => fun _ => none
  | n + 1 => msgDecodeInto n msgEmpty

theorem msgDecodeInto_eq (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecodeInto cd c bs = msgDecodeWith (msgRec cd) cd c bs := by
  cases cd <;> rfl

theorem msgRec_ne {cd : Nat} (h : cd ≠ 0) : msgRec cd = msgDecodeInto (cd - 1) msgEmpty := by
  cases cd with
  | zero => exact absurd rfl h
  | succ n => rfl

/-- A known record's value written into the message, its sub-messages at depth `cd`. -/
abbrev msgApplyK (cd : Nat) : MsgT → Nat × Wire.FVal → Option MsgT := msgApplyKW (msgRec cd) cd

/-- **`proto.Unmarshal` into a `Message`** (its sub-messages at 9999): what it then holds exactly, or
`none` where it returns an error. -/
def msgDecodeC (bs : List w8) : Option MsgT := msgDecodeInto 9999 msgEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`, the
sub-messages at depth `cd`). -/
def msgDecStep (cd : Nat) (c : MsgT) (num wt : Nat) (bs : List w8) : Option (MsgT × List w8) :=
  if Wire.known msgSchema num wt then
    (Wire.readKnown wt bs).bind fun q => (msgApplyK cd c (num, q.1)).map fun c' => (c', q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      (c.setUf (c.f.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length)), r)

/-- The snapshot's conf state's lists' lengths (0 if none). -/
def msgLen (c : MsgT) : Nat := (c.f.snapshot.map snapLen).getD 0

theorem snapLen_getD (o : Option SnapC) : snapLen (o.getD snapEmpty) = (o.map snapLen).getD 0 := by
  cases o <;> rfl

theorem msgApplyKW_uf {rd : List w8 → Option MsgT} {cd : Nat} {c c' : MsgT} {pr : Nat × Wire.FVal}
    (h : msgApplyKW rd cd c pr = some c') : c'.f.uf = c.f.uf := by
  unfold msgApplyKW at h
  split at h
  · split at h
    · split at h
      · simp at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, -, rfl⟩ := h; rfl
    · simp only [Option.some.injEq] at h; subst h; rfl
  · split at h
    · split at h
      · split at h
        · simp at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨a, -, rfl⟩ := h; rfl
      · simp only [Option.some.injEq] at h; subst h; rfl
    · split at h
      · split at h
        · split at h
          · simp at h
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨a, -, rfl⟩ := h; rfl
        · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.some.injEq] at h; subst h; rfl

theorem msgApplyKW_withUf (rd : List w8 → Option MsgT) (cd : Nat) (c : MsgT) (u : List w8)
    (pr : Nat × Wire.FVal) :
    msgApplyKW rd cd (c.setUf u) pr = (msgApplyKW rd cd c pr).map fun c' => c'.setUf u := by
  unfold msgApplyKW MsgT.setUf
  split
  · split
    · split
      · rfl
      · cases entDecodeC _ <;> rfl
    · rfl
  · split
    · split
      · split
        · rfl
        · simp only [MsgT.f_mk]
          cases snapDecodeInto _ _ _ <;> rfl
      · rfl
    · split
      · split
        · split
          · rfl
          · cases rd _ <;> rfl
        · rfl
      · rfl

theorem MsgT.setUf_setUf (t : MsgT) (u v : List w8) : (t.setUf u).setUf v = t.setUf v := rfl

theorem foldlM_msgApplyKW_uf (rd : List w8 → Option MsgT) (cd : Nat) (ks : List (Nat × Wire.FVal)) :
    ∀ (c : MsgT) (u : List w8),
    ks.foldlM (msgApplyKW rd cd) (c.setUf u) =
      (ks.foldlM (msgApplyKW rd cd) c).map fun c' => c'.setUf u := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    rw [List.foldlM_cons, List.foldlM_cons, msgApplyKW_withUf]
    cases h : msgApplyKW rd cd c q with
    | none => rfl
    | some c1 => simp only [Option.map_some, optBind_some]; exact ih c1 u

theorem msgDecodeInto_nil (cd : Nat) (c : MsgT) : msgDecodeInto cd c [] = some c := by
  rw [msgDecodeInto_eq]
  simp only [msgDecodeWith, Wire.decode_nil, Option.bind_some, List.foldlM_nil, List.append_nil]
  cases c; rfl

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem msgDecodeInto_step (cd : Nat) (c : MsgT) (bs : List w8) (hne : bs ≠ []) :
    msgDecodeInto cd c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match msgDecStep cd c num wt r with
          | none => none
          | some (c', r') => msgDecodeInto cd c' r' := by
  rw [msgDecodeInto_eq]
  unfold msgDecodeWith
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold msgDecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.bind_some]
        cases ha : msgApplyK cd c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode msgSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_none,
              Option.map_none]
        | some c1 =>
          have hu := msgApplyKW_uf ha
          simp only [Option.map_some]
          rw [msgDecodeInto_eq]
          unfold msgDecodeWith
          cases hd : Wire.decode msgSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_some, hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        rw [msgDecodeInto_eq]
        unfold msgDecodeWith
        cases hd : Wire.decode msgSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [foldlM_msgApplyKW_uf (msgRec cd) cd p.1 c
              (c.f.uf ++ Wire.tag num wt ++ List.take (r.length - r'.length) r),
            Option.map_map]
          congr 1
          funext c'
          simp [MsgT.setUf, List.append_assoc]

theorem known_msg (num wt : Nat) (hk : Wire.known msgSchema num wt = true) :
    (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 0) ∨
      (num = 5 ∧ wt = 0) ∨ (num = 6 ∧ wt = 0) ∨ (num = 7 ∧ wt = 2) ∨ (num = 8 ∧ wt = 0) ∨
      (num = 9 ∧ wt = 2) ∨ (num = 10 ∧ wt = 0) ∨ (num = 11 ∧ wt = 0) ∨ (num = 12 ∧ wt = 2) ∨
      (num = 13 ∧ wt = 0) ∨ (num = 14 ∧ wt = 2) := by
  simp only [Wire.known, msgSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  all_goals decide

theorem msgDecStep_known (cd : Nat) (c : MsgT) (num wt : Nat) (bs : List w8)
    (h : Wire.known msgSchema num wt = true) :
    msgDecStep cd c num wt bs =
      (Wire.readKnown wt bs).bind fun q => (msgApplyK cd c (num, q.1)).map fun c' => (c', q.2) := by
  unfold msgDecStep; simp only [h, ite_true]

/-- A varint field (`To` … `Vote`, `Type`, `Reject`): the field's value from the varint. -/
theorem msgDecStep_scal (cd : Nat) (c : MsgT) (num : Nat) (bs : List w8)
    (h : Wire.known msgSchema num 0 = true) (h7 : num ≠ 7) (h9 : num ≠ 9) (h14 : num ≠ 14) :
    msgDecStep cd c num 0 bs =
      (Wire.readVarint bs).map fun q => (.mk (msgScal c.f (num, .varint q.1)) c.resps, q.2) := by
  rw [msgDecStep_known _ _ _ _ _ h]
  simp only [Wire.readKnown]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgApplyKW, h7, h9, h14]

theorem msgDecStep_type (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 1 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with type := some (BitVec.ofNat 32 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_to (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 2 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with to := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_frm (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 3 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with frm := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_term (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 4 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with term := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_logTerm (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 5 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with logTerm := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_index (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 6 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with index := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_commit (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 8 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with commit := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_reject (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 10 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with reject := some (q.1 != 0) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_rejectHint (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 11 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with rejectHint := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_vote (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 13 0 bs =
      (Wire.readVarint bs).map fun q => (.mk { c.f with vote := some (BitVec.ofNat 64 q.1) } c.resps, q.2) := by
  rw [msgDecStep_scal _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  cases Wire.readVarint bs with
  | none => rfl
  | some q => simp [msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_context (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 12 2 bs =
      (Wire.readLen bs).map fun q => (.mk { c.f with context := some q.1 } c.resps, q.2) := by
  rw [msgDecStep_known _ _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q => simp [msgApplyKW, msgScal, Wire.lastVarint, Wire.lastLen]

theorem msgDecStep_entries (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 7 2 bs =
      (Wire.readLen bs).bind fun q =>
        if cd = 0 then none
        else (entDecodeC q.1).map fun e => (.mk { c.f with entries := c.f.entries ++ [e] } c.resps, q.2) := by
  rw [msgDecStep_known _ _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some, msgApplyKW, ite_true]
    split
    · rfl
    · cases entDecodeC q.1 <;> rfl

theorem msgDecStep_snapshot (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 9 2 bs =
      (Wire.readLen bs).bind fun q =>
        if cd = 0 then none
        else (snapDecodeInto (cd - 1) (c.f.snapshot.getD snapEmpty) q.1).map fun s =>
          (.mk { c.f with snapshot := some s } c.resps, q.2) := by
  rw [msgDecStep_known _ _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some, msgApplyKW]
    simp only [show (9 : Nat) ≠ 7 by decide, ite_false, ite_true]
    split
    · rfl
    · cases snapDecodeInto _ _ q.1 <;> rfl

theorem msgDecStep_responses (cd : Nat) (c : MsgT) (bs : List w8) :
    msgDecStep cd c 14 2 bs =
      (Wire.readLen bs).bind fun q =>
        if cd = 0 then none
        else (msgDecodeInto (cd - 1) msgEmpty q.1).map fun r => (.mk c.f (c.resps ++ [r]), q.2) := by
  rw [msgDecStep_known _ _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some, msgApplyKW]
    simp only [show (14 : Nat) ≠ 7 by decide, show (14 : Nat) ≠ 9 by decide, ite_false, ite_true]
    split
    · rfl
    · rename_i hcd
      rw [msgRec_ne hcd]
      cases msgDecodeInto _ _ q.1 <;> rfl

theorem msgDecStep_unknown (cd : Nat) (c : MsgT) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 0) ∨
      (num = 5 ∧ wt = 0) ∨ (num = 6 ∧ wt = 0) ∨ (num = 7 ∧ wt = 2) ∨ (num = 8 ∧ wt = 0) ∨
      (num = 9 ∧ wt = 2) ∨ (num = 10 ∧ wt = 0) ∨ (num = 11 ∧ wt = 0) ∨ (num = 12 ∧ wt = 2) ∨
      (num = 13 ∧ wt = 0) ∨ (num = 14 ∧ wt = 2))) :
    msgDecStep cd c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        (c.setUf (c.f.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length)), r) := by
  unfold msgDecStep
  have : Wire.known msgSchema num wt = false := by
    cases hk : Wire.known msgSchema num wt
    · rfl
    · exact absurd (known_msg num wt hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `msgDecStep` leaves is a suffix of its input. -/
theorem msgDecStep_drop {cd : Nat} {c c' : MsgT} {num wt : Nat} {bs r : List w8}
    (h : msgDecStep cd c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold msgDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      cases ha : msgApplyK cd c (num, q.1) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨Wire.readKnown_drop (v := q.1) (by rw [hk]),
          Nat.le_of_lt (Wire.readKnown_suffix (v := q.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

/-- **A record adds at most as many conf-state values as it has bytes.** -/
theorem msgDecStep_len {cd : Nat} {c c' : MsgT} {num wt : Nat} {bs r : List w8}
    (h : msgDecStep cd c num wt bs = some (c', r)) : msgLen c' + r.length ≤ msgLen c + bs.length := by
  unfold msgDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      obtain ⟨v, r0⟩ := q
      have hs := Wire.readKnown_suffix hk
      cases ha : msgApplyK cd c (num, v) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold msgApplyK msgApplyKW at ha
        by_cases h7 : num = 7
        · subst h7
          simp only [ite_true] at ha
          cases v with
          | len body =>
            simp only at ha
            split at ha
            · simp at ha
            · simp only [Option.map_eq_some_iff] at ha
              obtain ⟨e, -, rfl⟩ := ha
              unfold msgLen; simp only [MsgT.f_mk]; omega
          | _ => simp only [Option.some.injEq] at ha; subst ha; omega
        by_cases h9 : num = 9
        · subst h9
          simp only [show (9 : Nat) ≠ 7 by decide, ite_false, ite_true] at ha
          cases v with
          | len body =>
            simp only at ha
            split at ha
            · simp at ha
            · simp only [Option.map_eq_some_iff] at ha
              obtain ⟨s, hs', rfl⟩ := ha
              have hl := snapDecodeInto_len _ _ _ _ _ (Nat.le_refl _) hs'
              have hb := readKnown_len_body hk
              rw [snapLen_getD] at hl
              unfold msgLen
              simp only [MsgT.f_mk, Option.map_some, Option.getD_some]
              omega
          | _ => simp only [Option.some.injEq] at ha; subst ha; omega
        by_cases h14 : num = 14
        · subst h14
          simp only [show (14 : Nat) ≠ 7 by decide, show (14 : Nat) ≠ 9 by decide, ite_false,
            ite_true] at ha
          cases v with
          | len body =>
            simp only at ha
            split at ha
            · simp at ha
            · simp only [Option.map_eq_some_iff] at ha
              obtain ⟨e, -, rfl⟩ := ha
              unfold msgLen; simp only [MsgT.f_mk]; omega
          | _ => simp only [Option.some.injEq] at ha; subst ha; omega
        simp only [h7, h9, h14, ite_false, Option.some.injEq] at ha
        subst ha; unfold msgLen; simp only [MsgT.f_mk, msgScal]; omega
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hk
      unfold msgLen; simp only [MsgT.setUf, MsgT.f_mk]; omega

/-! ### Unknown fields -/

/-- A snapshot's levels' unknown fields are `ufWire`. -/
def snapUfOk (s : SnapC) : Prop :=
  ufWire snapSchema s.uf ∧ ∀ m ∈ s.metadata, ufWire metaSchema m.uf ∧ smUfOk m

/-- **The decoded message's unknown fields, at every level it keeps, are `ufWire`.** -/
def msgUfOk (t : MsgT) : Prop :=
  ufWire msgSchema t.f.uf ∧ (∀ e ∈ t.f.entries, ufWire entrySchema e.uf) ∧
    ∀ s ∈ t.f.snapshot, snapUfOk s

theorem smDecodeInto_ufLvl {cd : Nat} {c c' : SnapMetaC} {bs : List w8}
    (h : smDecodeInto cd c bs = some c') (hc : ufWire metaSchema c.uf) : ufWire metaSchema c'.uf := by
  unfold smDecodeInto at h
  cases hd : Wire.decode metaSchema bs with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some q =>
    rw [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (smApplyK cd) c with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ufWire_append hc (Wire.decode_ufWire (ks := q.1) (by rw [hd]))

theorem snapApplyK_ufOk {cd : Nat} {c c' : SnapC} {pr : Nat × Wire.FVal}
    (h : snapApplyK cd c pr = some c') (hc : ∀ m ∈ c.metadata, ufWire metaSchema m.uf ∧ smUfOk m) :
    ∀ m ∈ c'.metadata, ufWire metaSchema m.uf ∧ smUfOk m := by
  unfold snapApplyK at h
  split at h
  · split at h
    · split at h
      · exact absurd h (by simp)
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨m, hm, rfl⟩ := h
        intro m' hm'
        simp only [Option.mem_def, Option.some.injEq] at hm'
        subst hm'
        have h0 : ufWire metaSchema (c.metadata.getD smEmpty).uf ∧ smUfOk (c.metadata.getD smEmpty) := by
          cases ho : c.metadata with
          | none => exact ⟨ufWire_nil _, fun cs h => by simp [smEmpty] at h⟩
          | some m0 => exact hc m0 ho
        exact ⟨smDecodeInto_ufLvl hm h0.1, smDecodeInto_ufOk hm h0.2⟩
    · simp only [Option.some.injEq] at h; subst h; exact hc
  · simp only [Option.some.injEq] at h; subst h; exact hc

theorem snapDecodeInto_ufOk {cd : Nat} {c c' : SnapC} {bs : List w8}
    (h : snapDecodeInto cd c bs = some c') (hc : snapUfOk c) : snapUfOk c' := by
  unfold snapDecodeInto at h
  cases hd : Wire.decode snapSchema bs with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some q =>
    rw [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (snapApplyK cd) c with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨ufWire_append hc.1 (Wire.decode_ufWire (ks := q.1) (by rw [hd])), ?_⟩
      have h1 := foldlM_keep (snapApplyK cd)
        (fun s : SnapC => ∀ m ∈ s.metadata, ufWire metaSchema m.uf ∧ smUfOk m)
        (fun _ _ _ e hp => snapApplyK_ufOk e hp) _ c c1 hf hc.2
      exact h1

/-- The own-level parts of `msgUfOk` (all but the message's own unknown fields). -/
def msgSubUfOk (t : MsgT) : Prop :=
  (∀ e ∈ t.f.entries, ufWire entrySchema e.uf) ∧ ∀ s ∈ t.f.snapshot, snapUfOk s

theorem msgApplyKW_ufOk {rd : List w8 → Option MsgT} {cd : Nat} {c c' : MsgT} {pr : Nat × Wire.FVal}
    (h : msgApplyKW rd cd c pr = some c') (hc : msgSubUfOk c) : msgSubUfOk c' := by
  obtain ⟨he, hs⟩ := hc
  unfold msgApplyKW at h
  split at h
  · split at h
    · split at h
      · exact absurd h (by simp)
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨e, hee, rfl⟩ := h
        refine ⟨?_, hs⟩
        intro e' he'
        simp only [MsgT.f_mk, List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact he e' he'
        · exact entDecodeC_uf hee
    · simp only [Option.some.injEq] at h; subst h; exact ⟨he, hs⟩
  · split at h
    · split at h
      · split at h
        · exact absurd h (by simp)
        · rw [Option.map_eq_some_iff] at h
          obtain ⟨s, hss, rfl⟩ := h
          refine ⟨he, ?_⟩
          intro s' hs'
          simp only [MsgT.f_mk, Option.mem_def, Option.some.injEq] at hs'
          subst hs'
          refine snapDecodeInto_ufOk hss ?_
          cases ho : c.f.snapshot with
          | none => exact ⟨ufWire_nil _, fun m h => by simp [snapEmpty] at h⟩
          | some s0 => exact hs s0 ho
      · simp only [Option.some.injEq] at h; subst h; exact ⟨he, hs⟩
    · split at h
      · split at h
        · split at h
          · exact absurd h (by simp)
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨r, -, rfl⟩ := h
            exact ⟨he, hs⟩
        · simp only [Option.some.injEq] at h; subst h; exact ⟨he, hs⟩
      · simp only [Option.some.injEq] at h; subst h; exact ⟨he, hs⟩

/-- The decoded message's unknown fields are `ufWire`, at every level it keeps. -/
theorem msgDecodeC_ufOk {bs : List w8} {c : MsgT} (h : msgDecodeC bs = some c) : msgUfOk c := by
  unfold msgDecodeC at h
  rw [msgDecodeInto_eq] at h
  unfold msgDecodeWith at h
  cases hd : Wire.decode msgSchema bs with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some q =>
    rw [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (msgApplyKW (msgRec 9999) 9999) msgEmpty with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := foldlM_keep (msgApplyKW (msgRec 9999) 9999) msgSubUfOk
        (fun _ _ _ e hp => msgApplyKW_ufOk e hp) _ msgEmpty c1 hf
        ⟨fun e h => by simp [msgEmpty, msgFEmpty] at h, fun s h => by simp [msgEmpty, msgFEmpty] at h⟩
      refine ⟨?_, h1.1, h1.2⟩
      simpa [MsgT.setUf, msgEmpty, msgFEmpty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

end pure

/-! ## The message while it is decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A snapshot pointer while it is decoded: nil, or a `*raftpb.Snapshot` at its decoding state. -/
def snapDecOpt (p : Loc) : Option SnapC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => snapDecSt p c

/-- A snapshot being decoded is not nil. -/
theorem snapDecSt_ne (l : Loc) (c : SnapC) : snapDecSt (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ snapDecSt l c := by
  unfold snapDecSt
  iintro ⟨%v, Hl, H⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  isplitr
  · ipureintro; exact Hnn
  iexists v
  iframe

mutual
/-- **A `*raftpb.Message` at `l` holding `c` while it is decoded**, owned whole: its cells and
`Context`, its `Entries` slice with its capacity and each entry at its decoding state, its snapshot (if
any) at its decoding state, its `Responses` slice with its capacity and each response at its decoding
state, the unknown fields with their capacity; also what `PbModelDecode` leaves. -/
def msgDecSt : Loc → MsgT → IProp GF
  | l, .mk f rs => iprop(∃ (v : raftpb.Message) (els ls : List Loc),
      l ↦ v ∗
      PbDec.cellOwn v.Type' f.type ∗ PbDec.cellOwn v.To' f.to ∗ PbDec.cellOwn v.From' f.frm ∗
      PbDec.cellOwn v.Term' f.term ∗ PbDec.cellOwn v.LogTerm' f.logTerm ∗
      PbDec.cellOwn v.Index' f.index ∗
      v.Entries' ↦* els ∗ ownSliceCap Loc v.Entries' (DFrac.own 1) ∗
        ([∗list] q;e ∈ els;f.entries, entDecSt q e) ∗
      PbDec.cellOwn v.Commit' f.commit ∗ snapDecOpt v.Snapshot' f.snapshot ∗
      PbDec.cellOwn v.Reject' f.reject ∗ PbDec.cellOwn v.RejectHint' f.rejectHint ∗
      PbDec.bytesOwn v.Context' f.context ∗ PbDec.cellOwn v.Vote' f.vote ∗
      v.Responses' ↦* ls ∗ ownSliceCap Loc v.Responses' (DFrac.own 1) ∗ respsDecSt ls rs ∗
      v.unknownFields' ↦* f.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))
/-- The responses, each at its decoding state. -/
def respsDecSt : List Loc → List MsgT → IProp GF
  | [], [] => iprop(emp)
  | q :: qs, r :: rs => iprop(msgDecSt q r ∗ respsDecSt qs rs)
  | _, _ => iprop(False)
end

theorem respsDecSt_snoc (ls : List Loc) (rs : List MsgT) (q : Loc) (r : MsgT) :
    respsDecSt (GF := GF) ls rs ∗ msgDecSt q r ⊢ respsDecSt (ls ++ [q]) (rs ++ [r]) := by
  induction ls generalizing rs with
  | nil =>
    cases rs with
    | nil =>
      simp only [List.nil_append, respsDecSt]
      iintro ⟨-, H⟩
      iframe H
    | cons r0 rs0 =>
      simp only [respsDecSt]
      iintro ⟨%H, -⟩
      exact H.elim
  | cons q0 ls0 ih =>
    cases rs with
    | nil =>
      simp only [respsDecSt]
      iintro ⟨%H, -⟩
      exact H.elim
    | cons r0 rs0 =>
      simp only [List.cons_append, respsDecSt]
      iintro ⟨⟨H0, Hr⟩, H⟩
      iframe H0
      iapply ih
      iframe

theorem respsDecSt_length (ls : List Loc) (rs : List MsgT) :
    respsDecSt (GF := GF) ls rs ⊢ ⌜ls.length = rs.length⌝ := by
  induction ls generalizing rs with
  | nil =>
    cases rs with
    | nil => iintro -; ipureintro; rfl
    | cons r0 rs0 => simp only [respsDecSt]; iintro %H; exact H.elim
  | cons q0 ls0 ih =>
    cases rs with
    | nil => simp only [respsDecSt]; iintro %H; exact H.elim
    | cons r0 rs0 =>
      simp only [respsDecSt]
      iintro ⟨-, Hr⟩
      ihave %H := ih rs0 $$ Hr
      ipureintro; simp [H]

/-- The empty `Message`, from a zero struct. -/
theorem msgDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.Message) : IProp GF) ⊢ msgDecSt l msgEmpty := by
  iintro Hl
  simp only [msgEmpty, msgDecSt]
  iexists _, [], []
  iframe Hl
  simp only [msgFEmpty, PbDec.cellOwn, PbDec.bytesOwn, snapDecOpt, respsDecSt]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iempintro
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-- A message being decoded is not nil. -/
theorem msgDecSt_ne (l : Loc) (c : MsgT) : msgDecSt (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ msgDecSt l c := by
  cases c with
  | mk f rs =>
    simp only [msgDecSt]
    iintro ⟨%v, %els, %ls, Hl, H⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
    isplitr
    · ipureintro; exact Hnn
    iexists v, els, ls
    iframe

end defs

/-! ## Freezing the decoded message into the registered instance's decoded object -/

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem bytesOwn_bytesCC (ds : GoSlice) (o : Option (List w8)) :
    PbDec.bytesOwn (GF := GF) ds o ⊢ bytesCC ds (DFrac.own 1) o := by
  cases o with
  | none => unfold PbDec.bytesOwn bytesCC; iintro H; iexact H
  | some x => unfold PbDec.bytesOwn bytesCC; iintro H; iexact H

/-- A decoded conf state, owned at its content (`csPtsCC`, `AutoLeave` not claimed set). -/
theorem csDecSt_freeze (p : Loc) (c : CSC) (hu : ufWire csSchema c.uf) (E : CoPset) :
    csDecSt (GF := GF) p c ⊢ |={E}=> csPtsCC p (DFrac.own 1) c false := by
  unfold csDecSt csPtsCC
  iintro ⟨%v, Hl, Hv, -, Hle, -, Hvo, -, Hln, -, Ha, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HV, HL, HO, HN, HA, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.ConfState p c.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.ConfState = raftpb.ConfState.ty from rfl, pbSchemaOf_confState]
      exact hu))
    iframe
  imod Hpb with #Hpb
  imod PbDec.cellOwn_freeze _ _ $$ Ha with #Ha
  imodintro
  iexists v.Voters', v.Learners', v.VotersOutgoing', v.LearnersNext', v.AutoLeave'
  isplitr
  · ipureintro; exact Hnn
  iframe
  iframe Ha Hpb
  ipureintro; intro h; cases h

theorem csDecOpt_freeze (p : Loc) (o : Option CSC) (hu : ∀ c ∈ o, ufWire csSchema c.uf) (E : CoPset) :
    csDecOpt (GF := GF) p o ⊢ |={E}=> csOptCC p (DFrac.own 1) o := by
  cases o with
  | none => unfold csDecOpt csOptCC; iintro %H; imodintro; ipureintro; exact H
  | some c =>
    unfold csDecOpt csOptCC
    iintro H
    imod csDecSt_freeze p c (hu c rfl) E $$ H with H
    imodintro
    ileft
    iexact H

/-- A decoded snapshot metadata, owned at its content (`smPtsCC`). -/
theorem smDecSt_freeze (p : Loc) (m : SnapMetaC) (hu : ufWire metaSchema m.uf) (hcu : smUfOk m)
    (E : CoPset) : smDecSt (GF := GF) p m ⊢ |={E}=> smPtsCC p (DFrac.own 1) m := by
  unfold smDecSt smPtsCC
  iintro ⟨%v, Hl, Hc, Hi, Ht, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HC, HI, HT, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.SnapshotMetadata p m.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.SnapshotMetadata = raftpb.SnapshotMetadata.ty from rfl,
        pbSchemaOf_snapshotMetadata]
      exact hu))
    iframe
  imod Hpb with #Hpb
  imod csDecOpt_freeze _ _ hcu E $$ Hc with Hc
  imod PbDec.cellOwn_freeze _ _ $$ Hi with #Hi
  imod PbDec.cellOwn_freeze _ _ $$ Ht with #Ht
  imodintro
  iexists v.ConfState', v.Index', v.Term'
  isplitr
  · ipureintro; exact Hnn
  iframe
  iframe Hi Ht Hpb

theorem smDecOpt_freeze (p : Loc) (o : Option SnapMetaC)
    (hu : ∀ m ∈ o, ufWire metaSchema m.uf ∧ smUfOk m) (E : CoPset) :
    smDecOpt (GF := GF) p o ⊢ |={E}=> smOptCC p (DFrac.own 1) o := by
  cases o with
  | none => unfold smDecOpt smOptCC; iintro %H; imodintro; ipureintro; exact H
  | some m =>
    unfold smDecOpt smOptCC
    iintro H
    iapply (smDecSt_freeze p m (hu m rfl).1 (hu m rfl).2 E)
    iexact H

/-- A decoded snapshot, owned at its content (`ownSnapCC`). -/
theorem snapDecSt_freeze (p : Loc) (s : SnapC) (hu : snapUfOk s) (E : CoPset) :
    snapDecSt (GF := GF) p s ⊢ |={E}=> ownSnapCC p (DFrac.own 1) s := by
  unfold snapDecSt ownSnapCC
  iintro ⟨%v, Hl, Hd, Hm, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HD, HM, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.Snapshot p s.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.Snapshot = raftpb.Snapshot.ty from rfl, pbSchemaOf_snapshot]
      exact hu.1))
    iframe
  imod Hpb with #Hpb
  imod smDecOpt_freeze _ _ hu.2 E $$ Hm with Hm
  ihave Hd := bytesOwn_bytesCC _ _ $$ Hd
  imodintro
  iexists v.Data', v.Metadata'
  isplitr
  · ipureintro; exact Hnn
  iframe
  iframe Hpb

theorem snapDecOpt_freeze (p : Loc) (o : Option SnapC) (hu : ∀ s ∈ o, snapUfOk s) (E : CoPset) :
    snapDecOpt (GF := GF) p o ⊢ |={E}=> snapOptCC p (DFrac.own 1) o := by
  cases o with
  | none => unfold snapDecOpt snapOptCC; iintro %H; imodintro; ipureintro; exact H
  | some s =>
    unfold snapDecOpt snapOptCC
    iintro H
    iapply (snapDecSt_freeze p s (hu s rfl) E)
    iexact H

/-- An entry at a content, frozen (`entPtsCC_freeze`, at any `HasLC`). -/
theorem entPtsCC_freezeG (l : Loc) (dq : DFrac) (c : EntryC) :
    entPtsCC (GF := GF) l dq c ⊢ |==> entRoC l c := by
  unfold entPtsCC entRoC
  iintro ⟨%pt, %pi, %pty, %ds, %Hnn, HT, #cT, HI, #cI, HY, #cY, HD, #Hd, #Hpb⟩
  imod (typedPointsto_dfractional (GF := GF) _ pt).dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ pi).dfractional_persist _ $$ HI with #HI
  imod (typedPointsto_dfractional (GF := GF) _ pty).dfractional_persist _ $$ HY with #HY
  imod (typedPointsto_dfractional (GF := GF) _ ds).dfractional_persist _ $$ HD with #HD
  imodintro
  iexists pt, pi, pty, ds
  isplitr
  · ipureintro; exact Hnn
  iframe HT cT HI cI HY cY HD Hd Hpb

/-- The decoded entries, frozen (`entRoC`). -/
theorem entsDecSt_freeze (E : CoPset) : ∀ (els : List Loc) (es : List EntryC),
    (∀ e ∈ es, ufWire entrySchema e.uf) →
    ([∗list] q;e ∈ els;es, entDecSt (GF := GF) q e) ⊢ |={E}=> [∗list] q;e ∈ els;es, entRoC q e
  | [], [], _ => by
    iintro -; imodintro; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _, _ => false_elim
  | _ :: _, [], _ => false_elim
  | q :: qs, e :: es, hu => by
    iintro ⟨H, Hr⟩
    imod entDecSt_freeze q e (hu e (by simp)) E $$ H with H
    imod entPtsCC_freezeG q (DFrac.own 1) e $$ H with #H
    imod entsDecSt_freeze E qs es (fun e' he' => hu e' (by simp [he'])) $$ Hr with Hr
    imodintro
    isplitr
    · iexact H
    · iexact Hr

/-- **The decoded message, frozen into the registered instance's decoded object** (`pbMessageC`'s
`decC`, `msgPtsCC l (own 1) (own 1) true`): its cells and `Context` persisted, its entries frozen, its
snapshot owned at its content (each level's hidden fields into `pbMsg`), its own hidden fields into
`pbMsg`, its responses' pointers kept (their objects dropped: `msgPtsCC` pins them as pointers only),
their contents `MsgC.blank`. -/
theorem msgDecSt_freeze (l : Loc) (t : MsgT) (hu : msgUfOk t) (E : CoPset) :
    msgDecSt (GF := GF) l t ⊢ |={E}=> ∃ c : MsgC,
      msgPtsCC l (DFrac.own 1) (DFrac.own 1) true c ∗ ⌜c.f = t.f ∧ c.resps.length = t.resps.length⌝ := by
  obtain ⟨huf, hue, hus⟩ := hu
  cases t with
  | mk f rs =>
    simp only [msgDecSt, MsgT.f_mk, MsgT.resps_mk] at huf hue hus ⊢
    iintro ⟨%v, %els, %ls, Hl, Hty, Hto, Hfr, Hte, Hlt, Hix, Hes, Hescap, Hents, Hco, Hsn, Hrj, Hrh,
      Hcx, Hvo, Hrs, -, Hresps, Hu, -⟩
    ihave %Hlen := respsDecSt_length _ _ $$ Hresps
    iclear Hresps
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
    icases typedPointsto_split _ _ _ $$ Hl with Hl
    simp only [TypedPointsto.typedPointstoDef]
    icases Hl with ⟨HS, HTY, HTO, HFR, HTE, HLT, HIX, HES, HCO, HVO, HSN, HRJ, HRH, HCX, HRS, HU, HSC, -⟩
    ihave Hpb : |={E}=> pbMsg raftpb.Message l f.uf $$ [HS HSC HU Hu]
    · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
        rw [show PbGoType.goTy raftpb.Message = raftpb.Message.ty from rfl, pbSchemaOf_message]
        exact huf))
      iframe
    imod Hpb with #Hpb
    imod entsDecSt_freeze E els f.entries hue $$ Hents with #Hents
    imod snapDecOpt_freeze _ _ hus E $$ Hsn with Hsn
    imod PbDec.cellOwn_freeze _ _ $$ Hty with #Hty
    imod PbDec.cellOwn_freeze _ _ $$ Hto with #Hto
    imod PbDec.cellOwn_freeze _ _ $$ Hfr with #Hfr
    imod PbDec.cellOwn_freeze _ _ $$ Hte with #Hte
    imod PbDec.cellOwn_freeze _ _ $$ Hlt with #Hlt
    imod PbDec.cellOwn_freeze _ _ $$ Hix with #Hix
    imod PbDec.cellOwn_freeze _ _ $$ Hco with #Hco
    imod PbDec.cellOwn_freeze _ _ $$ Hvo with #Hvo
    imod PbDec.cellOwn_freeze _ _ $$ Hrj with #Hrj
    imod PbDec.cellOwn_freeze _ _ $$ Hrh with #Hrh
    imod PbDec.bytesOwn_freeze _ _ $$ Hcx with #Hcx
    imodintro
    iexists (MsgC.mk f (ls.map fun q => (q, MsgC.blank)))
    unfold msgPtsCC
    isplitl
    · iexists v.Type', v.To', v.From', v.Term', v.LogTerm', v.Index', v.Commit', v.Vote', v.Reject',
        v.RejectHint', v.Entries', els, v.Snapshot', v.Context', v.Responses'
      simp only [MsgC.f, MsgC.resps, List.map_map]
      isplitr
      · ipureintro; exact Hnn
      have hm : (Prod.fst ∘ fun q : Loc => (q, MsgC.blank)) = id := rfl
      rw [hm, List.map_id]
      iframe
      iframe Hty Hto Hfr Hte Hlt Hix Hco Hvo Hrj Hrh Hents Hcx Hpb
      simp only [ite_true]
      iframe
    · ipureintro
      simp only [MsgC.f, MsgC.resps, List.length_map]
      exact ⟨trivial, Hlen⟩

end freeze

end EtcdGrove
end Perennial
