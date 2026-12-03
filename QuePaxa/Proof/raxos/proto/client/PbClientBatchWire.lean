/-
**The wire format of a `client.ClientBatch`** (#37 S5, 2026-12-03, pb37-h-cb): its wire content `CbC`, the
bytes protobuf-go writes for it (`cbEnc`, `Msg.lean`'s encoders with each level's unknown fields
appended), protobuf's size (`cbSize`), and what `proto.Unmarshal` makes of bytes (`cbDecodeC`, a
transparent Lean function over `Wire.lean`'s generic decoder, until 2026-12-03 the opaque `cbDecode`),
with the round trip (`cbDecodeC_enc`; `cbEncC_ok`, until then an axiom, a theorem with its statement
unchanged) and the decoded size bound (`cbDecodeC_size`). Pure (no Go type); the message type over them
is `PbClientBatch.lean`, which imported these definitions from here since 2026-12-03 (names unchanged).

`client.proto` (proto3):

    message ClientBatch {
      int64 sender = 1;
      message SingleMessage { string message = 1; }
      repeated SingleMessage messages = 2;
      string id = 3;
    }

proto3 fields have no presence: protobuf-go writes a scalar or string iff it is not its zero value,
every element of a repeated message field, in number order, then the unknown fields verbatim. The
decoder writes each known record into the message (a scalar or string: the last one wins; a string that
is not valid UTF-8 is an error, protobuf-go's proto3 check; a `messages` record: a new message decoded
from its bytes and appended), and keeps every other record in the unknown fields.
-/
module

public import QuePaxa.Proof.raxos.Msg
public import Proof.google_golang_org.protobuf.proto.WireRead
public import Proof.google_golang_org.protobuf.proto.WireSize
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.raxos.msg

open Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open Perennial.models_lab.pbcodec (utf8Valid utf8Cont)

/-! ## The wire content and its model -/

/-- **A `ClientBatch_SingleMessage`'s wire content**: its `Message`, its unknown fields. -/
structure CbSingleC where
  str : GoString
  uf : List w8
deriving DecidableEq

/-- **A `ClientBatch`'s wire content**: `Sender`, the messages, `Id`, the unknown fields. -/
structure CbC where
  sender : w64
  msgs : List CbSingleC
  id : GoString
  uf : List w8
deriving DecidableEq

/-- **A `ClientBatch`'s model**: what the program reads (`Sender`, the messages' strings, `Id`). -/
structure CbM where
  sender : w64
  cmds : List GoString
  id : GoString
deriving DecidableEq

/-- The model of a wire content. -/
def CbC.model (c : CbC) : CbM := ⟨c.sender, c.msgs.map (·.str), c.id⟩

/-- **A model as the consensus proof's `Batch`** (the sender as the `int64` it is). -/
def CbM.batch (m : CbM) : Batch := ⟨m.id, sint.Z m.sender, m.cmds⟩

/-- `ClientBatch`'s schema: `sender` (int64: varint), `messages` (a message: length-delimited), `id`
(a string: length-delimited). Checked against the descriptor by `TestClientBatchSchema`. -/
def cbSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2])]

/-- `ClientBatch_SingleMessage`'s schema: `message` (a string). -/
def cbSingleSchema : FieldSchema := [(1, [2])]

/-- Each level's schema and unknown fields: the batch's, then each message's. -/
def CbC.levels (c : CbC) : List (FieldSchema × List w8) :=
  (cbSchema, c.uf) :: c.msgs.map (fun s => (cbSingleSchema, s.uf))

/-- **A single message's encoding**: its string (omitted when empty), then its unknown fields. -/
def cbSingleEnc (s : CbSingleC) : List w8 := fStr 1 s.str ++ s.uf

/-- **A `ClientBatch`'s encoding** (`proto.Marshal`'s, deterministic for this type: fields in number
order, a field at its zero value omitted, each message always written, each level's unknown fields
last). Transcribed by `cbEnc` in `examples/dsverify/quepaxa/examples/raxospb/clientbatch_test.go`. -/
def cbEnc (c : CbC) : List w8 :=
  fVarint 1 (sint.Z c.sender) ++ (c.msgs.map (fun s => fBytes 2 (cbSingleEnc s))).flatten ++
    fStr 3 c.id ++ c.uf

/-- **protobuf's size of a `ClientBatch`** (`proto.Size`): its encoding's length. -/
def cbSize (c : CbC) : Nat := (cbEnc c).length

/-- With no unknown fields, the encoding is `Msg.lean`'s `encBatch` of the model. -/
theorem cbEnc_noUF (c : CbC) (hu : c.uf = []) (hs : ∀ s ∈ c.msgs, s.uf = []) :
    cbEnc c = encBatch c.model.batch := by
  have hm : c.msgs.map (fun s => fBytes 2 (cbSingleEnc s)) =
      (c.msgs.map (·.str)).map (fun m => fBytes 2 (encSingle m)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s h
    simp [cbSingleEnc, encSingle, hs s h]
  simp only [cbEnc, encBatch, CbC.model, CbM.batch, hu, List.append_nil, hm]

/-- **The wire content of a batch with no unknown fields** (each command one message): what the
program builds and what a decode of `encBatch b` gives back. -/
def cbOfBatch (b : Batch) : CbC := ⟨W64 b.sender, b.cmds.map (fun m => ⟨m, []⟩), b.id, []⟩

theorem cbOfBatch_batch (b : Batch) (h : i64Ok b.sender) : (cbOfBatch b).model.batch = b := by
  obtain ⟨id, s, cmds⟩ := b
  unfold i64Ok at h
  have hs : sint.Z (W64 s) = s := by word
  simp [cbOfBatch, CbC.model, CbM.batch, List.map_map, Function.comp_def, hs]

theorem cbOfBatch_levels (b : Batch) : ∀ p ∈ (cbOfBatch b).levels, ufWire p.1 p.2 := by
  intro p hp
  simp only [cbOfBatch, CbC.levels, List.map_map, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨s, -, rfl⟩ <;> exact ufWire_nil _

theorem cbEnc_cbOfBatch (b : Batch) (h : i64Ok b.sender) : cbEnc (cbOfBatch b) = encBatch b := by
  rw [cbEnc_noUF _ rfl (by
    intro s hs
    simp only [cbOfBatch, List.mem_map] at hs
    obtain ⟨m, -, rfl⟩ := hs
    rfl), cbOfBatch_batch b h]

/-! ## `Msg.lean`'s encoders as `Wire.lean`'s -/

theorem varint_eq_varintEnc : ∀ n : Nat, varint n = varintEnc n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [varint, varintEnc]
    split
    · rfl
    · rename_i h
      rw [ih (n / 128) (by omega)]

theorem tag_eq_wire (num wt : Nat) : tag num wt = Wire.tag num wt := by
  simp [tag, Wire.tag, varint_eq_varintEnc]

/-- `Msg.lean`'s `validUtf8` is `pbcodec`'s `utf8Valid` (the same function). -/
theorem validUtf8_eq_utf8Valid : ∀ (n : Nat) (bs : List w8), bs.length ≤ n → validUtf8 bs = utf8Valid bs := by
  intro n
  induction n with
  | zero =>
    intro bs h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    rfl
  | succ n ih =>
    intro bs hl
    have hc : ∀ c, contB c = utf8Cont c := fun _ => rfl
    match bs with
    | [] => rfl
    | c :: rest =>
      simp only [List.length_cons] at hl
      have hr0 := ih rest (by omega)
      have hr1 := ih rest.tail (by simp; omega)
      have hr2 := ih (rest.drop 2) (by simp; omega)
      have hr3 := ih (rest.drop 3) (by simp; omega)
      rw [validUtf8.eq_def, utf8Valid.eq_def]
      simp only [hc]
      match rest with
      | [] => rfl
      | [c1] => simp only [List.tail, List.drop] at hr0 hr1 hr2 hr3; simp only [hr0, hr1]
      | [c1, c2] => simp only [List.tail, List.drop] at hr0 hr1 hr2 hr3; simp only [hr0, hr1, hr2]
      | c1 :: c2 :: c3 :: r =>
        simp only [List.tail, List.drop] at hr0 hr1 hr2 hr3
        simp only [hr0, hr1, hr2, hr3]

theorem strOk_iff (s : GoString) : strOk s ↔ utf8Valid s = true := by
  unfold strOk; rw [validUtf8_eq_utf8Valid s.length s (Nat.le_refl _)]

/-- A proto3 string (or `bytes`) field numbered `num`: its record iff non-empty. -/
def cbLenF (num : Nat) (bs : List w8) : List (Nat × Wire.FVal) :=
  if bs = [] then [] else [(num, .len bs)]

/-- A proto3 varint field numbered `num` of value `v`: its record iff non-zero. -/
def cbVarF (num : Nat) (v : Nat) : List (Nat × Wire.FVal) :=
  if v = 0 then [] else [(num, .varint v)]

/-- A single message's fields as `Wire.lean`'s records. -/
def cbSingleRecs (s : CbSingleC) : List (Nat × Wire.FVal) := cbLenF 1 s.str

/-- A batch's fields as `Wire.lean`'s records, in number order. -/
def cbRecs (c : CbC) : List (Nat × Wire.FVal) :=
  cbVarF 1 (uint.nat c.sender) ++ c.msgs.map (fun s => (2, Wire.FVal.len (cbSingleEnc s))) ++
    cbLenF 3 c.id

theorem fStr_wire (num : Nat) (s : GoString) : fStr num s = Wire.encFields (cbLenF num s) := by
  unfold fStr cbLenF
  split
  · rfl
  · simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, fBytes, tag_eq_wire,
      varint_eq_varintEnc]

theorem u64_sint (x : w64) : u64 (sint.Z x) = uint.nat x := by
  unfold u64; word

theorem sint_eq_zero (x : w64) : sint.Z x = 0 ↔ uint.nat x = 0 := by
  constructor <;> intro h <;> word

theorem fVarint_wire (num : Nat) (x : w64) :
    fVarint num (sint.Z x) = Wire.encFields (cbVarF num (uint.nat x)) := by
  unfold fVarint cbVarF
  by_cases h : uint.nat x = 0
  · simp [h, (sint_eq_zero x).2 h, Wire.encFields]
  · have h' : ¬ sint.Z x = 0 := fun e => h ((sint_eq_zero x).1 e)
    simp [h, h', Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, tag_eq_wire,
      varint_eq_varintEnc, u64_sint]

theorem cbSingleEnc_wire (s : CbSingleC) : cbSingleEnc s = Wire.encode (cbSingleRecs s) s.uf := by
  simp [cbSingleEnc, cbSingleRecs, Wire.encode, fStr_wire]

theorem encFields_map2 (ms : List CbSingleC) :
    (ms.map (fun s => fBytes 2 (cbSingleEnc s))).flatten =
      Wire.encFields (ms.map (fun s => (2, Wire.FVal.len (cbSingleEnc s)))) := by
  induction ms with
  | nil => rfl
  | cons s ms ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.map_cons, Wire.encFields]
    simp only [Wire.record, Wire.FVal.wt, Wire.FVal.payload, fBytes, tag_eq_wire, varint_eq_varintEnc,
      List.append_assoc]

/-- **`cbEnc` as `Wire.lean`'s encoding** of its records and unknown fields. -/
theorem cbEnc_wire (c : CbC) : cbEnc c = Wire.encode (cbRecs c) c.uf := by
  simp only [cbEnc, cbRecs, Wire.encode, Wire.encFields_append, fVarint_wire, fStr_wire,
    encFields_map2, List.append_assoc]

/-! ## Sizes -/

/-- A proto3 string's size. -/
def cbStrSize (bs : List w8) : Nat := if bs = [] then 0 else 1 + varintSize bs.length + bs.length

/-- A single message's size. -/
def cbSingleSize (s : CbSingleC) : Nat := cbStrSize s.str + s.uf.length

/-- A sender's size. -/
def cbSenderSize (x : w64) : Nat := if uint.nat x = 0 then 0 else 1 + varintSize (uint.nat x)

/-- The messages' size: each its tag, its length and its bytes. -/
def cbMsgsSize (ms : List CbSingleC) : Nat :=
  (ms.map fun s => 1 + varintSize (cbSingleSize s) + cbSingleSize s).sum

theorem cbLenF_length (num : Nat) (h : num * 8 + 2 < 128) (bs : List w8) :
    (Wire.encFields (cbLenF num bs)).length = cbStrSize bs := by
  unfold cbLenF cbStrSize
  split
  · rfl
  · simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, Wire.tag_length_small _ _ h,
      varintSize]
    omega

theorem cbVarF_length (num : Nat) (h : num * 8 < 128) (v : Nat) :
    (Wire.encFields (cbVarF num v)).length = if v = 0 then 0 else 1 + varintSize v := by
  unfold cbVarF
  split
  · rfl
  · simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small _ _ (show num * 8 + 0 < 128 by omega), varintSize]

theorem cbSingleEnc_length (s : CbSingleC) : (cbSingleEnc s).length = cbSingleSize s := by
  rw [cbSingleEnc_wire, Wire.encode_length, cbSingleRecs, cbLenF_length 1 (by decide)]
  rfl

theorem cbMsgs_length (ms : List CbSingleC) :
    (Wire.encFields (ms.map (fun s => (2, Wire.FVal.len (cbSingleEnc s))))).length = cbMsgsSize ms := by
  induction ms with
  | nil => rfl
  | cons s ms ih =>
    simp only [List.map_cons, Wire.encFields, List.length_append, ih, cbMsgsSize, List.sum_cons,
      Wire.record, Wire.FVal.wt, Wire.FVal.payload, Wire.tag_length_small 2 2 (by decide),
      cbSingleEnc_length, varintSize]
    omega

theorem cbSingleSize_le_msgs : ∀ (ms : List CbSingleC) (s : CbSingleC), s ∈ ms →
    cbSingleSize s ≤ cbMsgsSize ms
  | [], _, h => by simp at h
  | t :: ms, s, h => by
    simp only [List.mem_cons] at h
    simp only [cbMsgsSize, List.map_cons, List.sum_cons] at *
    rcases h with rfl | h
    · omega
    · have := cbSingleSize_le_msgs ms s h
      simp only [cbMsgsSize] at this
      omega

/-- **`cbSize` field by field.** -/
theorem cbSize_eq (c : CbC) :
    cbSize c = cbSenderSize c.sender + cbMsgsSize c.msgs + cbStrSize c.id + c.uf.length := by
  rw [cbSize, cbEnc_wire, Wire.encode_length, cbRecs, Wire.encFields_append, Wire.encFields_append]
  simp only [List.length_append, cbVarF_length 1 (by decide), cbMsgs_length,
    cbLenF_length 3 (by decide), cbSenderSize]

theorem cbMsgsSize_take_succ (ms : List CbSingleC) (j : Nat) (s : CbSingleC) (h : ms[j]? = some s) :
    cbMsgsSize (ms.take (j + 1)) = cbMsgsSize (ms.take j) + (1 + varintSize (cbSingleSize s) + cbSingleSize s) := by
  unfold cbMsgsSize
  rw [List.take_add_one, h]
  simp

theorem cbMsgsSize_take_le (ms : List CbSingleC) (j : Nat) : cbMsgsSize (ms.take j) ≤ cbMsgsSize ms := by
  unfold cbMsgsSize
  conv => rhs; rw [← List.take_append_drop j ms]
  rw [List.map_append, List.sum_append]; omega

/-- The running size of the loop over the messages stays within the size. -/
theorem cbSize_loop_bound (c : CbC) (j : Nat) (s : CbSingleC) (h : c.msgs[j]? = some s) :
    cbSenderSize c.sender + cbMsgsSize (c.msgs.take j) + (1 + varintSize (cbSingleSize s) + cbSingleSize s) ≤
      cbSize c := by
  have h1 := cbMsgsSize_take_succ c.msgs j s h
  have h2 := cbMsgsSize_take_le c.msgs (j + 1)
  have h3 := cbSize_eq c
  omega

theorem cbSingleSize_le_cbSize (c : CbC) (s : CbSingleC) (h : s ∈ c.msgs) : cbSingleSize s ≤ cbSize c := by
  have h1 := cbSingleSize_le_msgs c.msgs s h
  have h3 := cbSize_eq c
  omega

theorem varintSize_le10 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 :=
  varintSize_le_of_lt128 9 n (by
    have : (2 : Nat) ^ 64 ≤ 128 ^ 10 := by decide
    omega)

/-! ## The decoding -/

/-- A single message's known record merged into it (`PbModelDecodeField`'s known case: the string,
if valid UTF-8, else an error). -/
def cbSingleApplyK (s : CbSingleC) (p : Nat × Wire.FVal) : Option CbSingleC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { s with str := bs } else none
  | _ => some s

/-- The records in order (the first that fails, fails). -/
def cbSingleFold (os : Option CbSingleC) (ks : List (Nat × Wire.FVal)) : Option CbSingleC :=
  ks.foldl (fun o p => o.bind (cbSingleApplyK · p)) os

/-- **`bs` decoded into a single message holding `s`** (merging), or `none` where it errs. -/
def cbSingleDecodeInto (s : CbSingleC) (bs : List w8) : Option CbSingleC :=
  (Wire.decode cbSingleSchema bs).bind fun p =>
    (cbSingleFold (some s) p.1).map fun s' => { s' with uf := s.uf ++ p.2 }

/-- The empty single message. -/
def cbSingleEmpty : CbSingleC := ⟨[], []⟩

/-- One record of a single message (`PbModelDecodeField`). -/
def cbSingleStep (s : CbSingleC) (num wt : Nat) (bs : List w8) : Option (CbSingleC × List w8) :=
  if Wire.known cbSingleSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (cbSingleApplyK s (num, v)).map fun s' => (s', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ s with uf := s.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- A batch's known record merged into it (`PbModelDecodeField`'s three known cases: the sender's
varint; a message decoded from its bytes into a new one, appended; the id, if valid UTF-8). -/
def cbApplyK (c : CbC) (p : Nat × Wire.FVal) : Option CbC :=
  match p with
  | (1, .varint n) => some { c with sender := BitVec.ofNat 64 n }
  | (2, .len bs) => (cbSingleDecodeInto cbSingleEmpty bs).map fun s => { c with msgs := c.msgs ++ [s] }
  | (3, .len bs) => if utf8Valid bs then some { c with id := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def cbFold (oc : Option CbC) (ks : List (Nat × Wire.FVal)) : Option CbC :=
  ks.foldl (fun oc p => oc.bind (cbApplyK · p)) oc

/-- **`bs` decoded into a `ClientBatch` holding `c`** (merging), or `none` where it errs. -/
def cbDecodeInto (c : CbC) (bs : List w8) : Option CbC :=
  (Wire.decode cbSchema bs).bind fun p =>
    (cbFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- The empty `ClientBatch` (`ClientBatch{}`). -/
def cbEmpty : CbC := ⟨0, [], [], []⟩

/-- **`proto.Unmarshal` into a `ClientBatch`**: what it then holds exactly, or `none` where it returns
an error. -/
def cbDecodeC (bs : List w8) : Option CbC := cbDecodeInto cbEmpty bs

/-- **Decoding a `ClientBatch`'s bytes** (`proto.Unmarshal`): the model, or `none`. (Until 2026-12-03 an
opaque constant.) -/
def cbDecode (bs : List w8) : Option CbM := (cbDecodeC bs).map CbC.model

/-- One record of a batch (`PbModelDecodeField`). -/
def cbStep (c : CbC) (num wt : Nat) (bs : List w8) : Option (CbC × List w8) :=
  if Wire.known cbSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (cbApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-! ### The folds -/

theorem cbSingleFold_none (ks : List (Nat × Wire.FVal)) : cbSingleFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [cbSingleFold] using ih

theorem cbFold_none (ks : List (Nat × Wire.FVal)) : cbFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [cbFold] using ih

theorem cbSingleApplyK_uf {s s' : CbSingleC} {p : Nat × Wire.FVal} (h : cbSingleApplyK s p = some s') :
    s'.uf = s.uf := by
  unfold cbSingleApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem cbApplyK_uf {c c' : CbC} {p : Nat × Wire.FVal} (h : cbApplyK c p = some c') : c'.uf = c.uf := by
  unfold cbApplyK at h
  split at h
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem cbSingleApplyK_setuf (s : CbSingleC) (u : List w8) (p : Nat × Wire.FVal) :
    cbSingleApplyK { s with uf := u } p = (cbSingleApplyK s p).map fun s' => { s' with uf := u } := by
  unfold cbSingleApplyK
  split
  · split <;> rfl
  · rfl

theorem cbApplyK_setuf (c : CbC) (u : List w8) (p : Nat × Wire.FVal) :
    cbApplyK { c with uf := u } p = (cbApplyK c p).map fun c' => { c' with uf := u } := by
  unfold cbApplyK
  split
  · rfl
  · cases cbSingleDecodeInto _ _ <;> rfl
  · split <;> rfl
  · rfl

theorem cbSingleFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (s : CbSingleC) (u : List w8),
    cbSingleFold (some { s with uf := u }) ks =
      (cbSingleFold (some s) ks).map fun s' => { s' with uf := u } := by
  induction ks with
  | nil => intro s u; rfl
  | cons p ks ih =>
    intro s u
    simp only [cbSingleFold, List.foldl_cons, Option.bind_some]
    rw [cbSingleApplyK_setuf]
    cases h : cbSingleApplyK s p with
    | none =>
      have h0 := cbSingleFold_none ks
      simp only [cbSingleFold] at h0
      simp [h0]
    | some s1 =>
      simp only [Option.map_some]
      have := ih s1 u
      simp only [cbSingleFold] at this
      exact this

theorem cbFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : CbC) (u : List w8),
    cbFold (some { c with uf := u }) ks = (cbFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [cbFold, List.foldl_cons, Option.bind_some]
    rw [cbApplyK_setuf]
    cases h : cbApplyK c p with
    | none =>
      have h0 := cbFold_none ks
      simp only [cbFold] at h0
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [cbFold] at this
      exact this

theorem cbSingleFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (s s' : CbSingleC),
    cbSingleFold (some s) ks = some s' → s'.uf = s.uf := by
  induction ks with
  | nil => intro s s' h; simp [cbSingleFold] at h; subst h; rfl
  | cons p ks ih =>
    intro s s' h
    simp only [cbSingleFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : cbSingleApplyK s p with
    | none =>
      rw [h1] at h
      have := cbSingleFold_none ks
      simp only [cbSingleFold] at this
      rw [this] at h; cases h
    | some s1 =>
      rw [h1] at h
      rw [ih s1 s' h, cbSingleApplyK_uf h1]

theorem cbFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : CbC),
    cbFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [cbFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [cbFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : cbApplyK c p with
    | none =>
      rw [h1] at h
      have := cbFold_none ks
      simp only [cbFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, cbApplyK_uf h1]

theorem cbSingleDecodeInto_nil (s : CbSingleC) : cbSingleDecodeInto s [] = some s := by
  simp [cbSingleDecodeInto, Wire.decode_nil, cbSingleFold]

theorem cbDecodeInto_nil (c : CbC) : cbDecodeInto c [] = some c := by
  simp [cbDecodeInto, Wire.decode_nil, cbFold]

/-- **A single message's decoder loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem cbSingleDecodeInto_step (s : CbSingleC) (bs : List w8) (hne : bs ≠ []) :
    cbSingleDecodeInto s bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match cbSingleStep s num wt r with
          | none => none
          | some (s', r') => cbSingleDecodeInto s' r' := by
  unfold cbSingleDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold cbSingleStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : cbSingleApplyK s (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode cbSingleSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, cbSingleFold, List.foldl_cons, ha]
            have := cbSingleFold_none p.1
            simp only [cbSingleFold] at this
            simp [this]
        | some s1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode cbSingleSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, cbSingleFold, List.foldl_cons, ha]
            have hu := cbSingleApplyK_uf ha
            cases hf : List.foldl (fun o p => o.bind (cbSingleApplyK · p)) (some s1) p.1 with
            | none => rfl
            | some s2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode cbSingleSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [cbSingleFold_setuf p.1 s (s.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : cbSingleFold (some s) p.1 with
          | none => rfl
          | some s2 =>
            simp only [Option.map_some, List.append_assoc]

/-- **A batch's decoder loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem cbDecodeInto_step (c : CbC) (bs : List w8) (hne : bs ≠ []) :
    cbDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match cbStep c num wt r with
          | none => none
          | some (c', r') => cbDecodeInto c' r' := by
  unfold cbDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold cbStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : cbApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode cbSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, cbFold, List.foldl_cons, ha]
            have := cbFold_none p.1
            simp only [cbFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode cbSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, cbFold, List.foldl_cons, ha]
            have hu := cbApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (cbApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode cbSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [cbFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : cbFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

theorem cb_ufWire_append {s : FieldSchema} {a b : List w8} (ha : ufWire s a) (hb : ufWire s b) :
    ufWire s (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons num wt tag v rest ht hv hr _ ih =>
    simpa [List.append_assoc] using ufWire.cons num wt tag v (rest ++ b) ht hv hr ih

/-- **Every level's unknown fields are as the decoder leaves them.** -/
def CbC.ufOk (c : CbC) : Prop := ∀ p ∈ c.levels, ufWire p.1 p.2

theorem CbC.ufOk_iff (c : CbC) :
    c.ufOk ↔ ufWire cbSchema c.uf ∧ ∀ s ∈ c.msgs, ufWire cbSingleSchema s.uf := by
  unfold CbC.ufOk CbC.levels
  constructor
  · intro h
    refine ⟨h _ (List.mem_cons_self ..), fun s hs => h _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨s, hs, rfl⟩))⟩
  · rintro ⟨h0, h1⟩ p hp
    simp only [List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨s, hs, rfl⟩
    · exact h0
    · exact h1 s hs

theorem cbSingleRecs_ok (s : CbSingleC) (hs : s.str.length < 2 ^ 64) :
    ∀ p ∈ cbSingleRecs s, Wire.RecOk cbSingleSchema p := by
  intro p hp
  simp only [cbSingleRecs, cbLenF] at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by simp, by simp, by simp [Wire.known, cbSingleSchema, Wire.FVal.wt], hs⟩

/-- **A single message's encoding decodes back to it**, its string valid UTF-8. -/
theorem cbSingleDecodeInto_enc (s : CbSingleC) (hu : ufWire cbSingleSchema s.uf)
    (hv : utf8Valid s.str = true) (hs : s.str.length < 2 ^ 64) :
    cbSingleDecodeInto cbSingleEmpty (cbSingleEnc s) = some s := by
  rw [cbSingleDecodeInto, cbSingleEnc_wire, Wire.decode_encode (cbSingleRecs_ok s hs) hu]
  rcases s with ⟨str, u⟩
  simp only [Option.bind_some, cbSingleRecs, cbLenF]
  by_cases h : str = []
  · subst h; simp [cbSingleFold, cbSingleEmpty]
  · simp only at hv
    simp [h, cbSingleFold, cbSingleApplyK, hv, cbSingleEmpty]

theorem cbRecs_ok (c : CbC) (hs : cbSize c < 2 ^ 63) :
    ∀ p ∈ cbRecs c, Wire.RecOk cbSchema p := by
  intro p hp
  have hsz := cbSize_eq c
  simp only [cbRecs, List.mem_append, List.mem_map] at hp
  rcases hp with (hp | ⟨s, hsm, rfl⟩) | hp
  · simp only [cbVarF] at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, cbSchema, Wire.FVal.wt], ?_⟩
      show uint.nat c.sender < 2 ^ 64
      have := c.sender.isLt; simpa [uint.nat] using this
  · refine ⟨by simp, by simp, by simp [Wire.known, cbSchema, Wire.FVal.wt], ?_⟩
    show (cbSingleEnc s).length < 2 ^ 64
    have h1 := cbSingleSize_le_msgs c.msgs s hsm
    rw [cbSingleEnc_length]
    omega
  · simp only [cbLenF] at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, cbSchema, Wire.FVal.wt], ?_⟩
      show c.id.length < 2 ^ 64
      have : c.id.length ≤ cbStrSize c.id := by unfold cbStrSize; split <;> simp_all <;> omega
      omega

theorem cbFold_cons (oc : Option CbC) (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) :
    cbFold oc (p :: ks) = cbFold (oc.bind (cbApplyK · p)) ks := rfl

theorem cbFold_msgs (ms : List CbSingleC) (hm : ∀ s ∈ ms, ufWire cbSingleSchema s.uf ∧
      utf8Valid s.str = true ∧ s.str.length < 2 ^ 64) :
    ∀ c : CbC, cbFold (some c) (ms.map (fun s => (2, Wire.FVal.len (cbSingleEnc s)))) =
      some { c with msgs := c.msgs ++ ms } := by
  induction ms with
  | nil => intro c; simp [cbFold]
  | cons s ms ih =>
    intro c
    obtain ⟨h1, h2, h3⟩ := hm s (by simp)
    have ha : cbApplyK c (2, .len (cbSingleEnc s)) = some { c with msgs := c.msgs ++ [s] } := by
      simp [cbApplyK, cbSingleDecodeInto_enc s h1 h2 h3]
    rw [List.map_cons, cbFold_cons, Option.bind_some, ha,
      ih (fun s' hs' => hm s' (by simp [hs'])) { c with msgs := c.msgs ++ [s] }]
    simp

theorem cb_ofNat_uint (x : w64) : BitVec.ofNat 64 (uint.nat x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [uint.nat]

theorem cb_uint_nat_eq_zero (x : w64) : (uint.nat x = 0) ↔ x = 0 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simpa [uint.nat] using h
  · intro h; subst h; rfl

theorem cbFold_append (oc : Option CbC) (a b : List (Nat × Wire.FVal)) :
    cbFold oc (a ++ b) = cbFold (cbFold oc a) b := by
  simp [cbFold, List.foldl_append]

theorem cbStrSize_ge (bs : List w8) : bs.length ≤ cbStrSize bs := by
  unfold cbStrSize; split
  · simp_all
  · omega

/-- **`proto.Unmarshal` decodes a `ClientBatch`'s encoding back to it**: every level's unknown fields
as the decoder leaves them, every string valid UTF-8, the encoding below `2^63` bytes. -/
theorem cbDecodeC_enc (c : CbC) (hu : c.ufOk)
    (hv : utf8Valid c.id = true ∧ ∀ s ∈ c.msgs, utf8Valid s.str = true)
    (hs : cbSize c < 2 ^ 63) : cbDecodeC (cbEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := (CbC.ufOk_iff c).1 hu
  have hsz := cbSize_eq c
  rw [cbDecodeC, cbDecodeInto, cbEnc_wire, Wire.decode_encode (cbRecs_ok c hs) hu0]
  simp only [Option.bind_some, cbRecs, cbFold_append]
  have e1 : cbFold (some cbEmpty) (cbVarF 1 (uint.nat c.sender)) =
      some { cbEmpty with sender := c.sender } := by
    unfold cbVarF
    by_cases h : uint.nat c.sender = 0
    · have : c.sender = 0 := (cb_uint_nat_eq_zero _).1 h
      simp [h, cbFold, cbEmpty, this]
    · simp [h, cbFold, cbApplyK, cbEmpty, cb_ofNat_uint]
  have hm : ∀ s ∈ c.msgs, ufWire cbSingleSchema s.uf ∧ utf8Valid s.str = true ∧ s.str.length < 2 ^ 64 := by
    intro s hs'
    refine ⟨hu1 s hs', hv.2 s hs', ?_⟩
    have h1 := cbSingleSize_le_msgs c.msgs s hs'
    have h2 := cbStrSize_ge s.str
    simp only [cbSingleSize] at h1
    omega
  rw [e1, cbFold_msgs c.msgs hm]
  have e3 : ∀ x : CbC, x.id = [] → cbFold (some x) (cbLenF 3 c.id) = some { x with id := c.id } := by
    intro x hx
    unfold cbLenF
    by_cases h : c.id = []
    · rcases x with ⟨_, _, _, _⟩
      simp only at hx
      simp [h, cbFold, hx]
    · simp [h, cbFold, cbApplyK, hv.1]
  rw [e3 _ rfl]
  rcases c with ⟨a, b, d, e⟩
  simp [cbEmpty]

/-- The registered round trip (`cbEncC_ok`, until 2026-12-03 an axiom; statement unchanged): with both
levels' unknown fields valid at their schemas and every string valid UTF-8, protobuf-go decodes
`cbEnc c` back to `c`'s model. -/
theorem cbEncC_ok (c : CbC) : (∀ p ∈ c.levels, ufWire p.1 p.2) → cbSize c < 2 ^ 63 →
    batchOk c.model.batch → cbDecode (cbEnc c) = some c.model := by
  intro hu hs hb
  obtain ⟨-, hid, hcmds⟩ := hb
  have hv : utf8Valid c.id = true ∧ ∀ s ∈ c.msgs, utf8Valid s.str = true := by
    refine ⟨(strOk_iff _).1 hid, fun s hs' => (strOk_iff _).1 (hcmds s.str ?_)⟩
    simp only [CbC.model, CbM.batch, List.mem_map]
    exact ⟨s, hs', rfl⟩
  simp [cbDecode, cbDecodeC_enc c hu hv hs]

theorem cbSingleStep_drop {s s' : CbSingleC} {num wt : Nat} {bs r : List w8}
    (h : cbSingleStep s num wt bs = some (s', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold cbSingleStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : cbSingleApplyK s (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem cbStep_drop {c c' : CbC} {num wt : Nat} {bs r : List w8}
    (h : cbStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold cbStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : cbApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_cbSingle (num wt : Nat) :
    Wire.known cbSingleSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, cbSingleSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq, List.contains_cons, List.contains_nil, Bool.or_false]
  constructor <;> intro h <;> omega

theorem known_cb (num wt : Nat) :
    Wire.known cbSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2) := by
  simp only [Wire.known, cbSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem cbSingleStep_len (s : CbSingleC) (bs : List w8) :
    cbSingleStep s 1 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (cbSingleApplyK s (1, .len body)).map fun s' => (s', r) := by
  unfold cbSingleStep
  have : Wire.known cbSingleSchema 1 2 = true := (known_cbSingle 1 2).2 ⟨rfl, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem cbSingleStep_unknown (s : CbSingleC) (num wt : Nat) (bs : List w8) (h : ¬ (num = 1 ∧ wt = 2)) :
    cbSingleStep s num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ s with uf := s.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold cbSingleStep
  have : Wire.known cbSingleSchema num wt = false := by
    cases hk : Wire.known cbSingleSchema num wt
    · rfl
    · exact absurd ((known_cbSingle num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

theorem cbStep_len (c : CbC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    cbStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (cbApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold cbStep
  have : Wire.known cbSchema num 2 = true := (known_cb num 2).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem cbStep_var (c : CbC) (bs : List w8) :
    cbStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with sender := BitVec.ofNat 64 p.1 }, p.2) := by
  unfold cbStep
  have : Wire.known cbSchema 1 0 = true := (known_cb 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem cbStep_unknown (c : CbC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2))) :
    cbStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold cbStep
  have : Wire.known cbSchema num wt = false := by
    cases hk : Wire.known cbSchema num wt
    · rfl
    · exact absurd ((known_cb num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

theorem cbStrSize_le (bs : List w8) : cbStrSize bs ≤ 1 + varintSize bs.length + bs.length := by
  unfold cbStrSize; split <;> omega

theorem cbSingleStep_size {s s1 : CbSingleC} {num wt : Nat} {r r1 : List w8}
    (h : cbSingleStep s num wt r = some (s1, r1)) :
    cbSingleSize s1 + r1.length ≤ cbSingleSize s + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨rfl, rfl⟩ := hk
    rw [cbSingleStep_len s] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      cases ha : cbSingleApplyK s (1, .len body) with
      | none => simp [ha] at h
      | some s' =>
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        simp only [cbSingleApplyK] at ha
        split at ha
        · simp only [Option.some.injEq] at ha
          subst ha
          have hb := cbStrSize_le (r0.take m)
          simp only [List.length_take, List.length_drop] at hb ⊢
          have : min m r0.length = m := by omega
          rw [this] at hb
          simp only [cbSingleSize]
          omega
        · cases ha
  · rw [cbSingleStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [cbSingleSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem cbSingleDecodeInto_size : ∀ (n : Nat) (bs : List w8) (s s' : CbSingleC), bs.length ≤ n →
    cbSingleDecodeInto s bs = some s' → cbSingleSize s' ≤ cbSingleSize s + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs s s' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [cbSingleDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs s s' hn h
    by_cases hne : bs = []
    · subst hne
      rw [cbSingleDecodeInto_nil] at h
      cases h; simp
    rw [cbSingleDecodeInto_step s bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : cbSingleStep s num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨s1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := cbSingleStep_size hst
        have hsuf := (cbSingleStep_drop hst).2
        have := ih r1 s1 s' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem cbMsgsSize_append (ms : List CbSingleC) (s : CbSingleC) :
    cbMsgsSize (ms ++ [s]) = cbMsgsSize ms + (1 + varintSize (cbSingleSize s) + cbSingleSize s) := by
  simp [cbMsgsSize, List.sum_append]

theorem cbSenderSize_ofNat_le (x : Nat) (hx : x < 2 ^ 64) :
    cbSenderSize (BitVec.ofNat 64 x) ≤ 1 + varintSize x := by
  unfold cbSenderSize
  have hu : uint.nat (BitVec.ofNat 64 x) = x := by
    simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
  rw [hu]
  split <;> omega

theorem cbStep_size {c c1 : CbC} {num wt : Nat} {r r1 : List w8}
    (h : cbStep c num wt r = some (c1, r1)) :
    cbSize c1 + r1.length ≤ cbSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [cbSize_eq, cbSize_eq]
  by_cases hk : (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨hn, rfl⟩
    · rw [cbStep_var c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := cbSenderSize_ofNat_le x hx
        have := cbSenderSize_ofNat_le x hx
        simp only
        have h0 : 0 ≤ cbSenderSize c.sender := Nat.zero_le _
        omega
    · rw [cbStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [cbApplyK] at h
          cases hd : cbSingleDecodeInto cbSingleEmpty (r0.take m) with
          | none => simp [hd] at h
          | some s' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := cbSingleDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : cbSingleSize cbSingleEmpty = 0 := by simp [cbSingleSize, cbSingleEmpty, cbStrSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (cbSingleSize s') (by omega)
            simp only [cbMsgsSize_append, List.length_drop]
            omega
        · simp only [cbApplyK] at h
          split at h
          · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := cbStrSize_le (r0.take m)
            rw [hbl] at hb
            have h0 : 0 ≤ cbStrSize c.id := Nat.zero_le _
            simp only [List.length_drop]
            omega
          · simp at h
  · rw [cbStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem cbDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : CbC), bs.length ≤ n →
    cbDecodeInto c bs = some c' → cbSize c' ≤ cbSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [cbDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [cbDecodeInto_nil] at h
      cases h; simp
    rw [cbDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : cbStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := cbStep_size hst
        have hsuf := (cbStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `ClientBatch` is no bigger than its bytes.** -/
theorem cbDecodeC_size {bs : List w8} {c : CbC} (h : cbDecodeC bs = some c) : cbSize c ≤ bs.length := by
  have := cbDecodeInto_size bs.length bs cbEmpty c (Nat.le_refl _) h
  have h0 : cbSize cbEmpty = 0 := by
    rw [cbSize_eq]; simp [cbEmpty, cbSenderSize, cbMsgsSize, cbStrSize]
  omega

/-! ## The decoded content's validity -/

theorem cbSingleDecodeInto_uf {bs : List w8} {s s' : CbSingleC} (hc : ufWire cbSingleSchema s.uf)
    (h : cbSingleDecodeInto s bs = some s') : ufWire cbSingleSchema s'.uf := by
  unfold cbSingleDecodeInto at h
  cases hd : Wire.decode cbSingleSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : cbSingleFold (some s) p.1 with
    | none => simp [hf] at h
    | some s1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact cb_ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem cbApplyK_valid {c c1 : CbC} {p : Nat × Wire.FVal}
    (hc : ∀ s ∈ c.msgs, ufWire cbSingleSchema s.uf)
    (h : cbApplyK c p = some c1) : ∀ s ∈ c1.msgs, ufWire cbSingleSchema s.uf := by
  unfold cbApplyK at h
  split at h
  · cases h; exact hc
  · simp at h
    obtain ⟨s', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact cbSingleDecodeInto_uf (by simp [cbSingleEmpty]; exact ufWire_nil _) hd
  · split at h
    · cases h; exact hc
    · cases h
  · cases h; exact hc

theorem cbFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : CbC),
    (∀ s ∈ c.msgs, ufWire cbSingleSchema s.uf) →
    cbFold (some c) ks = some c' → ∀ s ∈ c'.msgs, ufWire cbSingleSchema s.uf := by
  induction ks with
  | nil => intro c c' hc h; simp [cbFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [cbFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : cbApplyK c p with
    | none =>
      rw [h1] at h
      have := cbFold_none ks
      simp only [cbFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (cbApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem cbDecodeC_ufOk {bs : List w8} {c : CbC} (h : cbDecodeC bs = some c) : c.ufOk := by
  unfold cbDecodeC cbDecodeInto at h
  cases hd : Wire.decode cbSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : cbFold (some cbEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := cbFold_valid p.1 cbEmpty c' (by simp [cbEmpty]) hf
      refine (CbC.ufOk_iff _).2 ⟨?_, hv⟩
      simpa [cbEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])
