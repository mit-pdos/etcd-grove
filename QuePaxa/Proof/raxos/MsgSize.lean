/-
**The sizes of QuePaxa's messages** (notes/quepaxa-plain-plan.md §8, "the size argument", F2-F3 and
the encodings' arithmetic): the main tree's gRPC specs need every request's encoding below
`grpcMsgMax` (`grpcInvokerOk`) and every reply's (`grpcRepliesBounded`), and the encodings
(`Msg.lean`'s `enc*`) are bounded here from bounds on their parts:

* the encodings' building blocks: a varint of a value below `2^64` is at most 10 bytes, a tag of a
  field below 16 one byte, so `fVarint` is at most 11 bytes, `fBytes`/`fStr` add at most 11 to their
  payload, and a flattened list of fields is at most its length times a bound of each;
* F2: every registered id (`batchReg γ x b`) is at most 1025 bytes (an epoch summary of at most
  255 replicas, `5 + 4 · 255`), and at most 32 unless it is a summary's (`"nil"`, `opId c j` with
  `c < nC < 50000`, `j < 20`); a value's ids fit (`idsFit`: one only, or each at most 32 bytes);
* F3: every registered batch encodes to at most 2100 bytes (its id, its sender, one command: a
  summary's id, or at most `1 + 8 + 64` bytes, `inputOk`'s key and value bounds, F1).
-/
module

public import QuePaxa.Proof.raxos.Proxy.SumPure
public import QuePaxa.Proof.raxos.Smr.OpId

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos.msg

open Perennial.raxos.pure

/-! ## The building blocks -/

/-- A varint of a value below `128 ^ k` (`k ≥ 1`) is at most `k` bytes. -/
theorem varint_len_pow : ∀ (k v : Nat), 1 ≤ k → v < 128 ^ k → (varint v).length ≤ k
  | 0, _, h, _ => absurd h (by omega)
  | k + 1, v, _, hv => by
    rw [varint]
    split
    · simp
    · rename_i hlt
      simp only [List.length_cons]
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at hv; omega
        · exact h0
      have := varint_len_pow k (v / 128) hk (by rw [Nat.pow_succ] at hv; omega)
      omega

/-- A varint of a value below `2^64` is at most 10 bytes. -/
theorem varint_len (v : Nat) (h : v < 2 ^ 64) : (varint v).length ≤ 10 :=
  varint_len_pow 10 v (by omega) (by
    have : (2 : Nat) ^ 64 ≤ 128 ^ 10 := by decide
    omega)

/-- A varint of a value below `128` is one byte. -/
theorem varint_len_small (v : Nat) (h : v < 128) : (varint v).length = 1 := by
  rw [varint, dite_eq_left_iff.mpr (fun h' => absurd h h')]; rfl

theorem u64_lt (x : Int) : u64 x < 2 ^ 64 := by
  unfold u64
  have h1 : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- A tag of a field below 16 is one byte. -/
theorem tag_len (num typ : Nat) (hn : num < 16) (ht : typ < 8) : (tag num typ).length = 1 := by
  unfold tag; exact varint_len_small _ (by omega)

theorem fVarint_len (num : Nat) (x : Int) (hn : num < 16) : (fVarint num x).length ≤ 11 := by
  unfold fVarint
  split
  · simp
  · simp only [List.length_append]
    rw [tag_len num 0 hn (by omega)]
    have := varint_len (u64 x) (u64_lt x)
    omega

theorem fBytes_len (num : Nat) (b : List w8) (hn : num < 16) (hb : b.length < 2 ^ 64) :
    (fBytes num b).length ≤ b.length + 11 := by
  unfold fBytes
  simp only [List.length_append]
  rw [tag_len num 2 hn (by omega)]
  have := varint_len b.length hb
  omega

theorem fStr_len (num : Nat) (s : GoString) (hn : num < 16) (hs : s.length < 2 ^ 64) :
    (fStr num s).length ≤ s.length + 11 := by
  unfold fStr
  split
  · simp
  · exact fBytes_len num s hn hs

theorem fBool_len (num : Nat) (b : Bool) (hn : num < 16) : (fBool num b).length ≤ 2 := by
  unfold fBool
  split
  · simp only [List.length_append]
    rw [tag_len num 0 hn (by omega), varint_len_small 1 (by omega)]; omega
  · simp

/-- A flattened list of parts, each at most `B` bytes, is at most `length * B` bytes. -/
theorem flatten_map_len {α : Type} (l : List α) (f : α → List w8) (B : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ B) : ((l.map f).flatten).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]; omega

theorem fStrs_len (num : Nat) (ss : List GoString) (B : Nat) (hn : num < 16) (hB : B < 2 ^ 63)
    (h : ∀ s ∈ ss, s.length ≤ B) : (fStrs num ss).length ≤ ss.length * (B + 11) := by
  unfold fStrs
  exact flatten_map_len ss (fBytes num) (B + 11) (fun s hs =>
    Nat.le_trans (fBytes_len num s hn (by have := h s hs; omega)) (by have := h s hs; omega))

/-! ## F2: registered ids -/

/-- A number below `10 ^ (k + 1)` has at most `k + 1` decimal digits (`KitGen.lean`'s). -/
theorem decStr_len_le : ∀ (k n : Nat), n < 10 ^ (k + 1) → (decStr n).length ≤ k + 1
  | 0, n, h => by
    rw [opid.decStr_eq, opid.bstr_toString_rec, if_pos (by simpa using h)]; simp
  | k + 1, n, h => by
    rw [opid.decStr_eq, opid.bstr_toString_rec]
    split
    · simp
    · have := decStr_len_le k (n / 10) (by rw [Nat.pow_succ] at h; omega)
      rw [opid.decStr_eq] at this
      simp; omega

/-- **F2**: a registered id is at most 1025 bytes, and at most 32 unless it is a summary's. -/
theorem regId_len (x : GoString) (e : RegEntry)
    (hnil : e = .nil → x = go!"nil")
    (hsum : e = .sum → ∃ p : List Nat, x = summaryId p ∧ sumPerm p)
    (hop : ∀ c j inp q t, e = .op c j inp q t → x = opId c j ∧ c < nC ∧ j < 20 ∧ inputOk inp) :
    x.length ≤ 1025 ∧ (e ≠ .sum → x.length ≤ 32) := by
  cases e with
  | nil => rw [hnil rfl]; exact ⟨by decide, fun _ => by decide⟩
  | sum =>
    obtain ⟨p, hx, hp⟩ := hsum rfl
    rw [hx]; exact ⟨summaryId_len p hp, fun h => absurd rfl h⟩
  | op c j inp q t =>
    obtain ⟨hx, hc, hj, -⟩ := hop c j inp q t rfl
    rw [hx, opid.opId_length]
    have := nC_lt
    have h1 := decStr_len_le 4 (21 + c) (by omega)
    have h2 := decStr_len_le 1 j (by omega)
    exact ⟨by omega, fun _ => by omega⟩

/-! ## F3: registered batches -/

/-- A batch's encoding from bounds on its id and its commands. -/
theorem encBatch_len (b : Batch) (B : Nat) (hB : B < 2 ^ 32) (hid : b.id.length ≤ B)
    (hcmds : b.cmds.length ≤ 1) (hcmd : ∀ m ∈ b.cmds, m.length ≤ B) :
    (encBatch b).length ≤ 2 * B + 44 := by
  unfold encBatch
  simp only [List.length_append]
  have h1 := fVarint_len 1 b.sender (by omega)
  have h3 := fStr_len 3 b.id (by omega) (by omega)
  have h2 := flatten_map_len b.cmds (fun m => fBytes 2 (encSingle m)) (B + 22) (fun m hm => by
    have hm' := hcmd m hm
    have hs : (encSingle m).length ≤ m.length + 11 := fStr_len 1 m (by omega) (by omega)
    have := fBytes_len 2 (encSingle m) (by omega) (by omega)
    omega)
  have : b.cmds.length * (B + 22) ≤ B + 22 := by
    rcases (show b.cmds.length = 0 ∨ b.cmds.length = 1 by omega) with h | h <;> rw [h] <;> omega
  omega

/-- **F3**: a registered batch encodes to at most 2100 bytes. -/
theorem regBatch_len (x : GoString) (e : RegEntry)
    (hnil : e = .nil → x = go!"nil")
    (hsum : e = .sum → ∃ p : List Nat, x = summaryId p ∧ sumPerm p)
    (hop : ∀ c j inp q t, e = .op c j inp q t → x = opId c j ∧ c < nC ∧ j < 20 ∧ inputOk inp) :
    (encBatch (e.batch x)).length ≤ 2100 := by
  have hx := regId_len x e hnil hsum hop
  cases e with
  | nil =>
    refine Nat.le_trans (encBatch_len _ 32 (by omega) (by simp [RegEntry.batch, nilBatch])
      (by simp [RegEntry.batch, nilBatch]) (fun m hm => by simp [RegEntry.batch, nilBatch] at hm))
      (by omega)
  | sum =>
    refine Nat.le_trans (encBatch_len _ 1025 (by omega) hx.1 (by simp [RegEntry.batch])
      (fun m hm => by simp [RegEntry.batch] at hm; subst hm; exact hx.1)) (by omega)
  | op c j inp q t =>
    obtain ⟨-, -, -, hk, -, hv, -⟩ := hop c j inp q t rfl
    refine Nat.le_trans (encBatch_len _ 73 (by omega)
      (by simp only [RegEntry.batch]; have := hx.2 (by simp); omega)
      (by simp [RegEntry.batch]) (fun m hm => ?_)) (by omega)
    simp [RegEntry.batch] at hm; subst hm
    unfold cmdOf
    split <;> simp [hk, keyLen] <;> omega

/-! ## F7, F8: the messages

A value's ids are short (`idsShort`: they fit, `idsFit`, at most 50, the proxy's batch size, one only
or each at most 32 bytes, and each is at most 1025 bytes, F2) and a message carries fewer than
`10 ^ 6` decided slots (the slots' bound, at most the tickets, which `WellFormed` keeps below
`10 ^ 6`): then every `Consensus` message encodes below `2 ^ 32` (`grpcMsgMax`). -/

/-- A value's ids: they fit (`idsFit`), each at most 1025 bytes. -/
def idsShort (ids : List GoString) : Prop := idsFit ids ∧ ∀ x ∈ ids, x.length ≤ 1025

theorem fStrs_short (num : Nat) (ids : List GoString) (hn : num < 16) (h : idsShort ids) :
    (fStrs num ids).length ≤ 2150 := by
  obtain ⟨⟨h50, h1 | h32⟩, h1025⟩ := h
  · have := fStrs_len num ids 1025 hn (by omega) h1025
    have : ids.length * (1025 + 11) ≤ 1 * 1036 := Nat.mul_le_mul_right _ h1
    omega
  · have := fStrs_len num ids 32 hn (by omega) h32
    have : ids.length * (32 + 11) ≤ 50 * 43 := Nat.mul_le_mul_right _ h50
    omega

theorem encDSlot_len (d : DSlot) (h : idsShort d.ids) : (encDSlot d).length ≤ 2172 := by
  unfold encDSlot
  simp only [List.length_append]
  have := fVarint_len 1 d.index (by omega)
  have := fVarint_len 3 d.proposer (by omega)
  have := fStrs_short 2 d.ids (by omega) h
  omega

/-- Decided slots, fewer than `10 ^ 6`, of short values. -/
theorem slots_enc_len (ds : List DSlot) (hl : ds.length < 10 ^ 6) (h : ∀ d ∈ ds, idsShort d.ids) :
    ((ds.map (fun d => fBytes 5 (encDSlot d))).flatten).length ≤ ds.length * 2183 := by
  refine flatten_map_len ds _ 2183 (fun d hd => ?_)
  have h1 := encDSlot_len d (h d hd)
  have := fBytes_len 5 (encDSlot d) (by omega) (by omega)
  omega

/-- A proposal of short ids and at most 50 batches of at most 2100 bytes. -/
def propShort (p : Prop') : Prop :=
  idsShort p.ids ∧ p.batches.length ≤ 50 ∧ ∀ b ∈ p.batches, (encBatch b).length ≤ 2100

theorem encProp_len (p : Prop') (h : propShort p) : (encProp p).length ≤ 107733 := by
  unfold encProp
  simp only [List.length_append]
  have := fVarint_len 1 p.prio (by omega)
  have := fVarint_len 2 p.pid (by omega)
  have := fVarint_len 3 p.tid (by omega)
  have := fStrs_short 4 p.ids (by omega) h.1
  have hb := flatten_map_len p.batches (fun b => fBytes 5 (encBatch b)) 2111 (fun b hb => by
    have := h.2.2 b hb
    have := fBytes_len 5 (encBatch b) (by omega) (by omega)
    omega)
  have : p.batches.length * 2111 ≤ 50 * 2111 := Nat.mul_le_mul_right _ h.2.1
  omega

/-- **F7: an ESP request** encodes below `2 ^ 32`. -/
theorem encPM_len (m : PM) (hp : ∀ p, m.p = some p → propShort p) (hl : m.slots.length < 10 ^ 6)
    (hd : ∀ d ∈ m.slots, idsShort d.ids) : (encPM m).length < 2 ^ 32 := by
  have := fVarint_len 1 m.sender (by omega)
  have := fVarint_len 2 m.index (by omega)
  have := fVarint_len 4 m.s (by omega)
  have hs := slots_enc_len m.slots hl hd
  have : m.slots.length * 2183 ≤ (10 ^ 6 - 1) * 2183 := Nat.mul_le_mul_right _ (by omega)
  unfold encPM
  rcases hq : m.p with _ | p
  · simp only [List.length_append, List.length_nil]; omega
  · have := encProp_len p (hp p hq)
    have := fBytes_len 3 (encProp p) (by omega) (by omega)
    simp only [List.length_append]; omega

/-- **F7: an InformDecision request** encodes below `2 ^ 32`. -/
theorem encDecs_len (ds : List DSlot) (hl : ds.length < 10 ^ 6) (h : ∀ d ∈ ds, idsShort d.ids) :
    (encDecs ds).length < 2 ^ 32 := by
  unfold encDecs
  have := slots_enc_len ds hl h
  have : ds.length * 2183 ≤ (10 ^ 6 - 1) * 2183 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **F7: a FetchBatches request** encodes below `2 ^ 32`. -/
theorem encDReq_len (ids : List GoString) (h : idsShort ids) : (encDReq ids).length < 2 ^ 32 := by
  unfold encDReq
  have := fStrs_short 1 ids (by omega) h
  omega

/-- **F8: an ESP reply** whose proposals have short ids encodes below `2 ^ 32`. -/
theorem encRR_len (r : RR) (hf : ∀ p, r.f = some p → idsShort p.ids)
    (hm : ∀ p, r.m = some p → idsShort p.ids) : (encRR r).length < 2 ^ 32 := by
  have hp : ∀ p : RRProp, idsShort p.ids → (fBytes 3 (encRRProp p)).length ≤ 2194 ∧
      (fBytes 2 (encRRProp p)).length ≤ 2194 := by
    intro p h
    have : (encRRProp p).length ≤ 2183 := by
      unfold encRRProp
      simp only [List.length_append]
      have := fVarint_len 1 p.prio (by omega)
      have := fVarint_len 2 p.pid (by omega)
      have := fVarint_len 3 p.tid (by omega)
      have := fStrs_short 4 p.ids (by omega) h
      omega
    have := fBytes_len 3 (encRRProp p) (by omega) (by omega)
    have := fBytes_len 2 (encRRProp p) (by omega) (by omega)
    omega
  have := fVarint_len 1 r.s (by omega)
  have := fBool_len 4 r.notFound (by omega)
  unfold encRR
  rcases hq1 : r.f with _ | p1 <;> rcases hq2 : r.m with _ | p2
  · simp only [List.length_append, List.length_nil]; omega
  · have := (hp p2 (hm p2 hq2)).1; simp only [List.length_append, List.length_nil]; omega
  · have := (hp p1 (hf p1 hq1)).2; simp only [List.length_append, List.length_nil]; omega
  · have := (hp p2 (hm p2 hq2)).1; have := (hp p1 (hf p1 hq1)).2
    simp only [List.length_append]; omega

/-- **F8: a FetchBatches reply** of at most 50 batches of at most 2100 bytes encodes below `2 ^ 32`. -/
theorem encDResp_len (bs : List Batch) (hl : bs.length ≤ 50) (h : ∀ b ∈ bs, (encBatch b).length ≤ 2100) :
    (encDResp bs).length < 2 ^ 32 := by
  unfold encDResp
  have := flatten_map_len bs (fun b => fBytes 1 (encBatch b)) 2111 (fun b hb => by
    have := h b hb
    have := fBytes_len 1 (encBatch b) (by omega) (by omega)
    omega)
  have : bs.length * 2111 ≤ 50 * 2111 := Nat.mul_le_mul_right _ hl
  omega

end Perennial.raxos.msg

namespace Perennial.raxos

open Iris Iris.BI Iris.ProofMode Perennial.raxos.pure Perennial.raxos.msg

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A registered id is valid UTF-8 (ASCII: `"nil"`, an epoch summary's or an operation's id). -/
theorem regId_strOk (x : GoString) (e : RegEntry)
    (hnil : e = .nil → x = go!"nil")
    (hsum : e = .sum → ∃ p : List Nat, x = summaryId p ∧ sumPerm p)
    (hop : ∀ c j inp q t, e = .op c j inp q t → x = opId c j ∧ c < nC ∧ j < 20 ∧ inputOk inp) :
    strOk x := by
  cases e with
  | nil => rw [hnil rfl]; unfold strOk; decide
  | sum =>
    obtain ⟨p, hx, -⟩ := hsum rfl
    rw [hx]; exact ascii_strOk' _ (sumid.summaryId_ascii p)
  | op c j inp q t =>
    obtain ⟨hx, -⟩ := hop c j inp q t rfl
    rw [hx]; exact ascii_strOk' _ (opid.opId_ascii c j)

/-- **F2, F3 of a registered batch**: its id is at most 1025 bytes, its encoding at most 2100. -/
theorem batchReg_short (γ : QNames) (x : GoString) (b : Batch) :
    batchReg (GF := GF) γ x b ⊢ ⌜x.length ≤ 1025 ∧ (encBatch b).length ≤ 2100⌝ := by
  unfold batchReg
  iintro ⟨%e, -, %h⟩
  ipureintro
  obtain ⟨hb, hnil, hsum, hop⟩ := h
  subst hb
  exact ⟨(regId_len x e hnil hsum hop).1, regBatch_len x e hnil hsum hop⟩

/-- Registered ids are at most 1025 bytes (F2). -/
theorem regs_short (γ : QNames) :
    ∀ ids : List GoString, ([∗list] x ∈ ids, ∃ b, batchReg (GF := GF) γ x b) ⊢
      ⌜∀ x ∈ ids, x.length ≤ 1025⌝
  | [] => by iintro -; ipureintro; simp
  | a :: l => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%b, Hb⟩, Hl⟩
    ihave %h1 := batchReg_short γ a b $$ Hb
    ihave %h2 := regs_short γ l $$ Hl
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.1
    · exact h2 x hx

/-- Registered batches encode to at most 2100 bytes (F3). -/
theorem bregs_short (γ : QNames) :
    ∀ bs : List Batch, ([∗list] b ∈ bs, batchReg (GF := GF) γ b.id b) ⊢
      ⌜∀ b ∈ bs, (encBatch b).length ≤ 2100⌝
  | [] => by iintro -; ipureintro; simp
  | a :: l => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hb, Hl⟩
    ihave %h1 := batchReg_short γ a.id a $$ Hb
    ihave %h2 := bregs_short γ l $$ Hl
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.2
    · exact h2 x hx

/-- Registered ids are valid UTF-8. -/
theorem regs_strOk (γ : QNames) :
    ∀ ids : List GoString, ([∗list] x ∈ ids, ∃ b, batchReg (GF := GF) γ x b) ⊢
      ⌜∀ x ∈ ids, strOk x⌝
  | [] => by iintro -; ipureintro; simp
  | a :: l => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%b, Hb⟩, Hl⟩
    ihave %h1 : ⌜strOk a⌝ $$ [Hb]
    · unfold batchReg
      icases Hb with ⟨%e, -, %h⟩
      ipureintro
      exact regId_strOk a e h.2.1 h.2.2.1 h.2.2.2
    ihave %h2 := regs_strOk γ l $$ Hl
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- An input's command is ASCII (`inputOk`'s key and value are). -/
theorem cmdOf_ascii (i : KIn) (h : inputOk i) : asciiOk (cmdOf i) := by
  obtain ⟨-, -, -, hk, hv⟩ := h
  intro b hb
  unfold cmdOf at hb
  split at hb
  · simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · revert b hb; decide
    · exact hk b hb
    · exact hv b hb
  · simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · revert b hb; decide
    · exact hk b hb

/-- A registered batch is well formed: it marshals (item 7: `proto.MarshalPb.spec`'s premise). -/
theorem regBatch_ok (x : GoString) (e : RegEntry)
    (hnil : e = .nil → x = go!"nil")
    (hsum : e = .sum → ∃ p : List Nat, x = summaryId p ∧ sumPerm p)
    (hop : ∀ c j inp q t, e = .op c j inp q t → x = opId c j ∧ c < nC ∧ j < 20 ∧ inputOk inp) :
    batchOk (e.batch x) := by
  have hx := regId_strOk x e hnil hsum hop
  cases e with
  | nil =>
    refine ⟨by unfold i64Ok; simp [RegEntry.batch, nilBatch], ?_, by simp [RegEntry.batch, nilBatch]⟩
    simp only [RegEntry.batch, nilBatch]; unfold strOk; decide
  | sum =>
    refine ⟨by unfold i64Ok; simp [RegEntry.batch], hx, ?_⟩
    intro m hm; simp [RegEntry.batch] at hm; subst hm; exact hx
  | op c j inp q t =>
    obtain ⟨-, hc, -, hinp⟩ := hop c j inp q t rfl
    have := nC_lt
    refine ⟨by unfold i64Ok; simp [RegEntry.batch, clientName]; omega, hx, ?_⟩
    intro m hm; simp [RegEntry.batch] at hm; subst hm
    exact ascii_strOk' _ (cmdOf_ascii inp hinp)

/-- **A registered batch marshals**: well formed, its encoding at most 2100 bytes (F3). -/
theorem batchReg_ok (γ : QNames) (x : GoString) (b : Batch) :
    batchReg (GF := GF) γ x b ⊢ ⌜batchOk b ∧ (encBatch b).length ≤ 2100⌝ := by
  unfold batchReg
  iintro ⟨%e, -, %h⟩
  ipureintro
  obtain ⟨hb, hnil, hsum, hop⟩ := h
  subst hb
  exact ⟨regBatch_ok x e hnil hsum hop, regBatch_len x e hnil hsum hop⟩

/-- The store's answer to an input the kit makes is ASCII (its key is, and a value it reads is a
put's, `goodVal`). -/
theorem ansOf_ascii (i : KIn) (o : KOut) (hi : inputOk i) (hg : ∀ v, o = ⟨true, v⟩ → goodVal v) :
    asciiOk (ansOf i o) := by
  obtain ⟨-, -, -, hk, -⟩ := hi
  obtain ⟨found, v⟩ := o
  intro b hb
  unfold ansOf at hb
  split at hb
  · simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · revert b hb; decide
    · exact hk b hb
    · revert b hb; decide
  · split at hb
    · rename_i hf
      simp only at hf
      subst hf
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · revert b hb; decide
      · exact hk b hb
      · exact (hg v rfl).2.2.2 b hb
    · simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · revert b hb; decide
      · exact hk b hb
      · revert b hb; decide

/-- The store's answer to an input the kit makes is at most `1 + 8 + 64` bytes. -/
theorem ansOf_len (i : KIn) (o : KOut) (hi : inputOk i) (hg : ∀ v, o = ⟨true, v⟩ → goodVal v) :
    (ansOf i o).length ≤ 73 := by
  obtain ⟨hk, -⟩ := hi
  obtain ⟨found, v⟩ := o
  unfold ansOf
  split
  · simp [hk, keyLen]
  · split
    · rename_i hf
      simp only at hf
      subst hf
      have := (hg v rfl).2.2.1
      simp [hk, keyLen]; omega
    · simp [hk, keyLen]

/-- **An answer marshals** (item 7): the request's id `x` is registered as an operation's, so the
answer `r` to it (`opAns`) is the store's ASCII answer to an input the kit makes; the answer batch
to client `c` is well formed and short. -/
theorem ans_ok (γ : QNames) (x r : GoString) (b : Batch) (c : Nat) (hc : c < nC) :
    ⊢@{IProp GF} batchReg γ x b -∗ opAns γ x r -∗
      ⌜batchOk ⟨x, clientName c, [r]⟩ ∧ (encBatch ⟨x, clientName c, [r]⟩).length ≤ 192⌝ := by
  unfold batchReg opAns
  iintro ⟨%e, H1, %h⟩ ⟨%c', %j, %inp, %q, %tok, %o, H2, -, %Ho⟩
  ihave %he := ghostMapElem_agree $$ H1 H2
  ipureintro
  subst he
  obtain ⟨-, hnil, hsum, hop⟩ := h
  obtain ⟨-, -, -, hinp⟩ := hop c' j inp q tok rfl
  obtain ⟨rfl, hgood⟩ := Ho
  have hxs := regId_strOk x _ hnil hsum hop
  have hxl := regId_len x _ hnil hsum hop
  have hra := ansOf_ascii inp o hinp hgood
  have hrl := ansOf_len inp o hinp hgood
  refine ⟨⟨?_, hxs, ?_⟩, ?_⟩
  · show i64Ok (clientName c)
    have := nC_lt
    unfold i64Ok clientName; omega
  · intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact ascii_strOk' _ hra
  · exact Nat.le_trans (encBatch_len _ 73 (by omega)
      (by show x.length ≤ 73; have := hxl.2 (by simp); omega) (by simp)
      (fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact hrl)) (by omega)

/-- A proposer's message is well formed (`pmOk`) from its parts. -/
theorem pmOk_of (sender index s prio pid tid : Int) (ids : List GoString) (bs : List Batch)
    (ds : List DSlot) (h1 : i64Ok sender) (h2 : i64Ok index) (h3 : i64Ok s) (h4 : i64Ok prio)
    (h5 : i64Ok pid) (h6 : i64Ok tid) (hids : ∀ x ∈ ids, strOk x) (hbs : ∀ b ∈ bs, batchFit b)
    (hds : ∀ d ∈ ds, dslotOk d) :
    pmOk ⟨sender, index, some ⟨prio, pid, tid, ids, bs⟩, s, ds⟩ := by
  refine ⟨h1, h2, h3, fun p hp => ?_, hds⟩
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨h4, h5, h6, hids, fun b hb => (hbs b hb).1⟩

end reg

end Perennial.raxos
