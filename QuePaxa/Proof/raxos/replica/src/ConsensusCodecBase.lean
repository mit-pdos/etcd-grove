/-
**QuePaxa's `Consensus` messages: the instances' wire contents read as the old models' values** (#81 K-a2,
step S6 preparation, 2026-12-04; survey rows 39-44), heap-free: each content type's `toM` (the old model's
value: `Msg.lean`'s `PM`, `RR`, `DSlot`, `Batch`, ..., its `int64` fields `sint.Z` of the content's words,
its unknown fields dropped), its "no unknown fields at any level" (`*NoUf`, what the old `rep*` pin with
`unknownFields'.len = 0` at every level), and the encodings agreeing: a content without unknown fields encodes
(`qp*Enc`, the instances' `Wire.encode`) to exactly `Msg.lean`'s `enc*` of its value (`*Enc_eq`). So the old
models' `wireLen` (`enc*`'s length, trusted as the instance's wire model) is the instance's `size` of such a
content: the send clause of `CodecAtE`.
-/
module

public import QuePaxa.Proof.raxos.Msg
public import QuePaxa.Proof.raxos.replica.src.PbEmptyWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestWire
public import QuePaxa.Proof.raxos.replica.src.PbDecisionsWire
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessageWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.raxos.msg

open Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb EtcdPb
open Perennial.raxos.pure (Batch)

/-! ## The building blocks -/

/-- `Msg.lean`'s varint is protobuf's minimal varint. -/
theorem varint_eq_varintEnc : ∀ n : Nat, varint n = varintEnc n
  | n => by
    rw [varint, varintEnc]
    split
    · rfl
    · rw [varint_eq_varintEnc (n / 128)]
termination_by n => n
decreasing_by omega

theorem tag_eq (num typ : Nat) : tag num typ = Wire.tag num typ := by
  unfold tag Wire.tag; exact varint_eq_varintEnc _

theorem fBytes_eq (num : Nat) (b : List w8) :
    fBytes num b = Wire.tag num 2 ++ (varintEnc b.length ++ b) := by
  unfold fBytes; rw [tag_eq, varint_eq_varintEnc, List.append_assoc]

theorem fStr_eq (num : Nat) (s : GoString) :
    fStr num s = if s = [] then [] else Wire.tag num 2 ++ (varintEnc s.length ++ s) := by
  unfold fStr; rw [fBytes_eq]

theorem fBool_eq (num : Nat) (b : Bool) :
    fBool num b = if b then Wire.tag num 0 ++ varintEnc 1 else [] := by
  unfold fBool; rw [tag_eq, varint_eq_varintEnc]

theorem sintZ_eq_zero (w : w64) : sint.Z w = 0 ↔ w = 0 := by
  constructor
  · intro h; word
  · intro h; subst h; rfl

theorem u64_sintZ (w : w64) : u64 (sint.Z w) = uint.nat w := by
  unfold u64; word

theorem fVarint_eq (num : Nat) (w : w64) :
    fVarint num (sint.Z w) = if w = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat w) := by
  unfold fVarint
  by_cases h : w = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((sintZ_eq_zero w).2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => h ((sintZ_eq_zero w).1 e))), ite_eq_right_of_eq_false _ _ (eq_false h),
      tag_eq, varint_eq_varintEnc, u64_sintZ]

theorem flatten_map_eq {α β : Type} (f : α → List w8) (g : β → List w8) (h : α → β) :
    ∀ ks : List α, (∀ k ∈ ks, f k = g (h k)) → ks.flatMap f = ((ks.map h).map g).flatten
  | [], _ => rfl
  | k :: ks, hk => by
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons]
    rw [hk k List.mem_cons_self, flatten_map_eq f g h ks (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))]

theorem fStrs_eq (num : Nat) (ss : List GoString) : fStrs num ss = ss.flatMap (bytesRec num) := by
  unfold fStrs
  have := flatten_map_eq (bytesRec num) (fBytes num) id ss (fun k _ => by rw [fBytes_eq]; rfl)
  rw [this, List.map_id]

/-! ## `Empty`, `DecideRequest` -/

theorem qpDecReqEnc_eq (c : QpDecReqC) (h : c.uf = []) : qpDecReqEnc c = encDReq c.ids := by
  rw [qpDecReqEnc_unfold, h, List.append_nil, encDReq, fStrs_eq]

/-! ## `RecorderResponse` -/

/-- A `RecorderResponse.Proposal`'s value. -/
def qpRrPropToM (k : QpRrPropC) : RRProp :=
  ⟨sint.Z k.priority, sint.Z k.proposerId, sint.Z k.threadId, k.ids⟩

/-- **A `RecorderResponse`'s value** (`RR`). -/
def qpRrToM (c : QpRrC) : RR :=
  ⟨sint.Z c.s, c.f.map qpRrPropToM, c.m.map qpRrPropToM, c.nf⟩

/-- **No unknown fields at any level of a `RecorderResponse`.** -/
def qpRrNoUf (c : QpRrC) : Prop :=
  c.uf = [] ∧ (∀ k, c.f = some k → k.uf = []) ∧ (∀ k, c.m = some k → k.uf = [])

theorem qpRrPropEnc_eq (k : QpRrPropC) (h : k.uf = []) : qpRrPropEnc k = encRRProp (qpRrPropToM k) := by
  rw [qpRrPropEnc_unfold, h, List.append_nil]
  simp only [encRRProp, qpRrPropToM, fVarint_eq, fStrs_eq, List.append_assoc]

theorem qpRrPropRec_eq (num : Nat) (k : QpRrPropC) (h : k.uf = []) :
    Wire.tag num 2 ++ (varintEnc (qpRrPropSize k) ++ qpRrPropEnc k) = fBytes num (encRRProp (qpRrPropToM k)) := by
  rw [fBytes_eq, ← qpRrPropEnc_eq k h, qpRrPropEnc_length]

theorem qpRrEnc_eq (c : QpRrC) (h : qpRrNoUf c) : qpRrEnc c = encRR (qpRrToM c) := by
  obtain ⟨hu, hf, hm⟩ := h
  rw [qpRrEnc_unfold, hu, List.append_nil]
  cases e1 : c.f with
  | none =>
    cases e2 : c.m with
    | none => simp only [encRR, qpRrToM, e1, e2, Option.map, fVarint_eq, fBool_eq]
    | some k2 =>
      simp only [encRR, qpRrToM, e1, e2, Option.map, fVarint_eq, fBool_eq, qpRrPropRec_eq 3 k2 (hm k2 e2)]
  | some k1 =>
    cases e2 : c.m with
    | none =>
      simp only [encRR, qpRrToM, e1, e2, Option.map, fVarint_eq, fBool_eq, qpRrPropRec_eq 2 k1 (hf k1 e1)]
    | some k2 =>
      simp only [encRR, qpRrToM, e1, e2, Option.map, fVarint_eq, fBool_eq, qpRrPropRec_eq 2 k1 (hf k1 e1),
        qpRrPropRec_eq 3 k2 (hm k2 e2)]

/-! ## `Decisions` -/

/-- A `Decisions.DecidedSlot`'s value. -/
def qpDecSlotToM (k : QpDecSlotC) : DSlot := ⟨sint.Z k.index, k.ids, sint.Z k.proposer⟩

/-- **A `Decisions`' value.** -/
def qpDecsToM (c : QpDecsC) : List DSlot := c.slots.map qpDecSlotToM

/-- **No unknown fields at any level of a `Decisions`.** -/
def qpDecsNoUf (c : QpDecsC) : Prop := c.uf = [] ∧ ∀ k ∈ c.slots, k.uf = []

theorem qpDecSlotEnc_eq (k : QpDecSlotC) (h : k.uf = []) : qpDecSlotEnc k = encDSlot (qpDecSlotToM k) := by
  rw [qpDecSlotEnc_unfold, h, List.append_nil]
  simp only [encDSlot, qpDecSlotToM, fVarint_eq, fStrs_eq, List.append_assoc]

theorem qpDecsEnc_eq (c : QpDecsC) (h : qpDecsNoUf c) : qpDecsEnc c = encDecs (qpDecsToM c) := by
  rw [qpDecsEnc_unfold, h.1, List.append_nil, encDecs, qpDecsToM]
  exact flatten_map_eq _ _ _ c.slots (fun k hk => by
    unfold qpDecSlotRec
    rw [fBytes_eq, ← qpDecSlotEnc_eq k (h.2 k hk), qpDecSlotEnc_length])

/-! ## `DecideResponse` -/

/-- A `DecideResponse.ClientBatch`'s value. -/
def qpDrBatchToM (k : QpDrBatchC) : Batch := ⟨k.id, sint.Z k.sender, k.msgs.map (·.name)⟩

/-- **A `DecideResponse`'s value.** -/
def qpDecRespToM (c : QpDecRespC) : List Batch := c.batches.map qpDrBatchToM

/-- No unknown fields at any level of a `DecideResponse.ClientBatch`. -/
def qpDrBatchNoUf (k : QpDrBatchC) : Prop := k.uf = [] ∧ ∀ s ∈ k.msgs, s.uf = []

/-- **No unknown fields at any level of a `DecideResponse`.** -/
def qpDecRespNoUf (c : QpDecRespC) : Prop := c.uf = [] ∧ ∀ k ∈ c.batches, qpDrBatchNoUf k

theorem qpDrSingleEnc_eq (s : QpDrSingleC) (h : s.uf = []) : qpDrSingleEnc s = encSingle s.name := by
  rw [qpDrSingleEnc_unfold, h, List.append_nil, encSingle, fStr_eq]

theorem qpDrBatchEnc_eq (k : QpDrBatchC) (h : qpDrBatchNoUf k) : qpDrBatchEnc k = encBatch (qpDrBatchToM k) := by
  rw [qpDrBatchEnc_unfold, h.1, List.append_nil]
  have hm : k.msgs.flatMap (qpDrSingleRec 2) = ((k.msgs.map (·.name)).map (fun m => fBytes 2 (encSingle m))).flatten :=
    flatten_map_eq _ _ _ k.msgs (fun s hs => by
      unfold qpDrSingleRec
      rw [fBytes_eq, ← qpDrSingleEnc_eq s (h.2 s hs), qpDrSingleEnc_length])
  rw [hm]
  simp only [encBatch, qpDrBatchToM, fVarint_eq, fStr_eq]

theorem qpDecRespEnc_eq (c : QpDecRespC) (h : qpDecRespNoUf c) : qpDecRespEnc c = encDResp (qpDecRespToM c) := by
  rw [qpDecRespEnc_unfold, h.1, List.append_nil, encDResp, qpDecRespToM]
  exact flatten_map_eq _ _ _ c.batches (fun k hk => by
    unfold qpDrBatchRec
    rw [fBytes_eq, ← qpDrBatchEnc_eq k (h.2 k hk), qpDrBatchEnc_length])

/-! ## `ProposerMessage` -/

/-- A `ProposerMessage.ClientBatch`'s value. -/
def qpPmBatchToM (k : QpPmBatchC) : Batch := ⟨k.id, sint.Z k.sender, k.msgs.map (·.name)⟩

/-- A `ProposerMessage.DecidedSlot`'s value. -/
def qpPmSlotToM (k : QpPmSlotC) : DSlot := ⟨sint.Z k.index, k.ids, sint.Z k.proposer⟩

/-- A `ProposerMessage.Proposal`'s value. -/
def qpPmPropToM (k : QpPmPropC) : Prop' :=
  ⟨sint.Z k.priority, sint.Z k.proposerId, sint.Z k.threadId, k.ids, k.batches.map qpPmBatchToM⟩

/-- **A `ProposerMessage`'s value** (`PM`). -/
def qpPmToM (c : QpPmC) : PM :=
  ⟨sint.Z c.sender, sint.Z c.index, c.p.map qpPmPropToM, sint.Z c.s, c.slots.map qpPmSlotToM⟩

/-- No unknown fields at any level of a `ProposerMessage.ClientBatch`. -/
def qpPmBatchNoUf (k : QpPmBatchC) : Prop := k.uf = [] ∧ ∀ s ∈ k.msgs, s.uf = []

/-- No unknown fields at any level of a `ProposerMessage.Proposal`. -/
def qpPmPropNoUf (k : QpPmPropC) : Prop := k.uf = [] ∧ ∀ b ∈ k.batches, qpPmBatchNoUf b

/-- **No unknown fields at any level of a `ProposerMessage`.** -/
def qpPmNoUf (c : QpPmC) : Prop :=
  c.uf = [] ∧ (∀ k, c.p = some k → qpPmPropNoUf k) ∧ ∀ k ∈ c.slots, k.uf = []

theorem qpPmSingleEnc_eq (s : QpPmSingleC) (h : s.uf = []) : qpPmSingleEnc s = encSingle s.name := by
  rw [qpPmSingleEnc_unfold, h, List.append_nil, encSingle, fStr_eq]

theorem qpPmBatchEnc_eq (k : QpPmBatchC) (h : qpPmBatchNoUf k) : qpPmBatchEnc k = encBatch (qpPmBatchToM k) := by
  rw [qpPmBatchEnc_unfold, h.1, List.append_nil]
  have hm : k.msgs.flatMap (qpPmSingleRec 2) = ((k.msgs.map (·.name)).map (fun m => fBytes 2 (encSingle m))).flatten :=
    flatten_map_eq _ _ _ k.msgs (fun s hs => by
      unfold qpPmSingleRec
      rw [fBytes_eq, ← qpPmSingleEnc_eq s (h.2 s hs), qpPmSingleEnc_length])
  rw [hm]
  simp only [encBatch, qpPmBatchToM, fVarint_eq, fStr_eq]

theorem qpPmSlotEnc_eq (k : QpPmSlotC) (h : k.uf = []) : qpPmSlotEnc k = encDSlot (qpPmSlotToM k) := by
  rw [qpPmSlotEnc_unfold, h, List.append_nil]
  simp only [encDSlot, qpPmSlotToM, fVarint_eq, fStrs_eq, List.append_assoc]

theorem qpPmPropEnc_eq (k : QpPmPropC) (h : qpPmPropNoUf k) : qpPmPropEnc k = encProp (qpPmPropToM k) := by
  rw [qpPmPropEnc_unfold, h.1, List.append_nil]
  have hb : k.batches.flatMap (qpPmBatchRec 5) =
      ((k.batches.map qpPmBatchToM).map (fun b => fBytes 5 (encBatch b))).flatten :=
    flatten_map_eq _ _ _ k.batches (fun b hb => by
      unfold qpPmBatchRec
      rw [fBytes_eq, ← qpPmBatchEnc_eq b (h.2 b hb), qpPmBatchEnc_length])
  rw [hb]
  simp only [encProp, qpPmPropToM, fVarint_eq, fStrs_eq, List.append_assoc]

theorem qpPmPropRec_eq (k : QpPmPropC) (h : qpPmPropNoUf k) :
    Wire.tag 3 2 ++ (varintEnc (qpPmPropSize k) ++ qpPmPropEnc k) = fBytes 3 (encProp (qpPmPropToM k)) := by
  rw [fBytes_eq, ← qpPmPropEnc_eq k h, qpPmPropEnc_length]

theorem qpPmEnc_eq (c : QpPmC) (h : qpPmNoUf c) : qpPmEnc c = encPM (qpPmToM c) := by
  obtain ⟨hu, hp, hs⟩ := h
  rw [qpPmEnc_unfold, hu, List.append_nil]
  have es : c.slots.flatMap (qpPmSlotRec 5) =
      ((c.slots.map qpPmSlotToM).map (fun d => fBytes 5 (encDSlot d))).flatten :=
    flatten_map_eq _ _ _ c.slots (fun k hk => by
      unfold qpPmSlotRec
      rw [fBytes_eq, ← qpPmSlotEnc_eq k (hs k hk), qpPmSlotEnc_length])
  rw [es]
  cases e1 : c.p with
  | none => simp only [encPM, qpPmToM, e1, Option.map, fVarint_eq]
  | some k => simp only [encPM, qpPmToM, e1, Option.map, fVarint_eq, qpPmPropRec_eq k (hp k e1)]

end Perennial.raxos.msg
