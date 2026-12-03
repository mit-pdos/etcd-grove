/-
**The encoder side of `raftpb.Message`'s generated methods** (#37 stage S3d, `PbModelSize`,
`PbModelAppend`, `PbModelMergeFrom`, `PbModelClone`): the vocabulary of their specs.

- `msgEncC` (with `respsEncC`) and `msgEncC_length_nil`, with the length lemmas they use: rafthttp's
  (`PerTypeMessage.lean`, S2's message encoder) until 2026-12-03, moved down into raft unchanged (the
  methods' specs name them), as `csEncC`/`metaEncC`/`snapEncC` were (`PbEncLoop.lean`).
- `msgOwnCC l dq dqe cap c`: a `*Message` at its content with its responses owned too, each at its own
  content (`msgPtsCC` pins the responses as pointers only, and `PbModelSize`/`PbModelAppend` read them
  through their own methods); with no responses it is `msgPtsCC` (`msgOwnCC_nil`).
- `msgSizeParts c`: `msgSize c` field by field in the order `PbModelSize` adds them (field-number order),
  `msgSizeParts_sum`, and the running sum's step `partStep`, with the arithmetic of each field's step
  proved here, apart from the long proofs (`notes/decisions.md`, "A Lean quirk").
- `msgEncParts c`: `msgEncC c` field by field (`msgEncC_unfold`), and `msgEncC_length` with responses.
- `msgMergeC t c`: protobuf-go's `mergePointer` of a message holding `c` into one being decoded
  holding `t` (each entry merged into a fresh entry, the snapshot into the destination's, each response
  into a fresh message, recursively).
-/
module

public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc
public import Proof.go_etcd_io.raft.v3.PbEntryEnc
public import Proof.go_etcd_io.raft.v3.PbMsgDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 Wire

/-! ## The encoding (moved from rafthttp's `PerTypeMessage.lean`, 2026-12-03) -/

mutual
/-- **The encoding of a `Message`'s wire content**: protobuf-go's `Marshal`, `msgEncRaw`
(`PbWireRaft.lean`) at each level, checked against protobuf-go by `MessageWireVectors.lean`. -/
def msgEncC [GooseExts] : MsgC → List w8
  | .mk f rs =>
    msgEncRaw f.type f.to f.frm f.term f.logTerm f.index (f.entries.map entryEncC) f.commit
      (f.snapshot.map snapEncC) f.reject f.rejectHint f.context f.vote (respsEncC rs) f.uf
/-- The responses' encodings. -/
def respsEncC [GooseExts] : List (Loc × MsgC) → List (List w8)
  | [] => []
  | (_, c) :: rs => msgEncC c :: respsEncC rs
end

theorem nat_le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **Each entry's size is at most its message's.** -/
theorem entrySize_le_msgSize [GooseExts] (c : MsgC) (e : EntryC) (he : e ∈ c.f.entries) :
    entrySize e ≤ msgSize c := by
  cases c with
  | mk f rs =>
  simp only [MsgC.f] at he
  have h1 : lenSize (entrySize e) ≤ (f.entries.map fun e => lenSize (entrySize e)).sum :=
    nat_le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  simp only [msgSize, MsgFC.size, lenSize] at *
  omega

theorem encFields_map_length {α : Type} (xs : List α) (f : α → Nat × FVal) :
    (Wire.encFields (xs.map f)).length = (xs.map fun x => (Wire.record (f x).1 (f x).2).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Wire.encFields, ih]

theorem encFields_optF_length {α : Type} (num : Nat) (f : α → FVal) (o : Option α) :
    (Wire.encFields (optF num f o)).length =
      (match o with | none => 0 | some a => (Wire.record num (f a)).length) := by
  cases o <;> simp [optF, Wire.encFields]

/-- A record numbered below 16: a one-byte tag, then the value. -/
theorem record_length_small (num : Nat) (v : FVal) (h : num < 16) :
    (Wire.record num v).length = 1 + v.payload.length := by
  have hw : v.wt < 8 := (val_wt_lt v).1
  rw [Wire.record_length, Wire.tag_length_small _ _ (by omega)]

theorem payload_varint (n : Nat) : (FVal.varint n).payload.length = varintSize n := rfl

theorem payload_len (bs : List w8) : (FVal.len bs).payload.length = varintSize bs.length + bs.length := by
  simp [FVal.payload, varintSize]

theorem uintZ_toNat (v : w64) : (uint.Z v).toNat = v.toNat := by simp

theorem repW64_length (xs : List w64) (num : Nat) (h : num < 16) :
    (Wire.encFields (xs.map fun v => (num, FVal.varint v.toNat))).length = repW64Size xs := by
  rw [encFields_map_length]
  unfold repW64Size
  congr 1
  apply List.map_congr_left
  intro v _
  rw [record_length_small _ _ h, payload_varint, uintZ_toNat]

theorem optW64_length (o : Option w64) (num : Nat) (h : num < 16) :
    (Wire.encFields (optF num (fun v => FVal.varint v.toNat) o)).length = optW64Size o := by
  rw [encFields_optF_length]
  cases o <;> simp [optW64Size, optVarintSize, record_length_small _ _ h, payload_varint]

theorem optBool_length (o : Option Bool) (num : Nat) (h : num < 16) :
    (Wire.encFields (optF num (fun b => FVal.varint (boolVarint b)) o)).length = optBoolSize o := by
  rw [encFields_optF_length]
  cases o with
  | none => rfl
  | some b =>
    simp only [record_length_small _ _ h, payload_varint, optBoolSize]
    cases b <;> simp [boolVarint, varintSize, varintEnc_lt128]

theorem optLen_length (o : Option (List w8)) (num : Nat) (h : num < 16) :
    (Wire.encFields (optF num FVal.len o)).length = optBytesSize o := by
  rw [encFields_optF_length]
  cases o <;> simp [optBytesSize, lenSize, record_length_small _ _ h, payload_len] <;> omega

theorem optSub_length {α : Type} (o : Option α) (enc : α → List w8) (sz : α → Nat)
    (he : ∀ a, (enc a).length = sz a) (num : Nat) (h : num < 16) :
    (Wire.encFields (optF num FVal.len (o.map enc))).length =
      (match o with | none => 0 | some a => lenSize (sz a)) := by
  rw [encFields_optF_length]
  cases o <;> simp [lenSize, record_length_small _ _ h, payload_len, he] <;> omega

theorem enumVarint_eq [GooseExts] (t : raftpb.MessageType) :
    (uint.Z (W64 (sint.Z t))).toNat = enumVarint t := by
  simp [enumVarint]

/-- The length of a message without responses, given its entries' encodings' lengths. -/
theorem msgEncC_length_nil [GooseExts] (f : MsgFC)
    (he : ∀ e ∈ f.entries, (entryEncC e).length = entrySize e) :
    (msgEncC (.mk f [])).length = msgSize (.mk f []) := by
  have hents : (Wire.encFields ((f.entries.map entryEncC).map fun e => (7, FVal.len e))).length =
      (f.entries.map fun e => lenSize (entrySize e)).sum := by
    rw [encFields_map_length, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he'
    simp only [Function.comp, record_length_small _ _ (by decide : 7 < 16), payload_len, he e he',
      lenSize]
    omega
  have htype : (Wire.encFields (optF 1 (fun t => FVal.varint (enumVarint t)) f.type)).length =
      optVarintSize (f.type.map fun t => (uint.Z (W64 (sint.Z t))).toNat) := by
    simp only [enumVarint_eq]
    rw [encFields_optF_length]
    cases f.type <;> simp [optVarintSize, record_length_small _ _ (by decide : 1 < 16), payload_varint]
  simp only [msgEncC, respsEncC, msgEncRaw, Wire.encode_length, msgRecs, Wire.encFields_append,
    List.length_append, List.map_nil, Wire.encFields, List.length_nil, htype, hents,
    optW64_length _ _ (by decide : 2 < 16), optW64_length _ _ (by decide : 3 < 16),
    optW64_length _ _ (by decide : 4 < 16), optW64_length _ _ (by decide : 5 < 16),
    optW64_length _ _ (by decide : 6 < 16), optW64_length _ _ (by decide : 8 < 16),
    optSub_length _ _ _ snapEncC_length _ (by decide : 9 < 16),
    optBool_length _ _ (by decide : 10 < 16), optW64_length _ _ (by decide : 11 < 16),
    optLen_length _ _ (by decide : 12 < 16), optW64_length _ _ (by decide : 13 < 16),
    msgSize, respsSize, MsgFC.size]
  cases f.snapshot <;> simp only <;> omega



/-! ## The size, field by field -/

section pure
variable [GooseExts]

/-- The responses' size, response by response. -/
theorem respsSize_eq (rs : List (Loc × MsgC)) :
    respsSize rs = (rs.map fun r => lenSize (msgSize r.2)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨p, c⟩; simp only [respsSize, ih, List.map_cons, List.sum_cons]

/-- **A message's size, field by field**, in the order `PbModelSize` adds the fields (their numbers'). -/
def msgSizeParts (c : MsgC) : List Nat :=
  [optVarintSize (c.f.type.map fun t => (uint.Z (W64 (sint.Z t))).toNat), optW64Size c.f.to,
   optW64Size c.f.frm, optW64Size c.f.term, optW64Size c.f.logTerm, optW64Size c.f.index,
   (c.f.entries.map fun e => lenSize (entrySize e)).sum, optW64Size c.f.commit,
   (match c.f.snapshot with | none => 0 | some s => lenSize (snapSize s)),
   optBoolSize c.f.reject, optW64Size c.f.rejectHint, optBytesSize c.f.context, optW64Size c.f.vote,
   (c.resps.map fun r => lenSize (msgSize r.2)).sum, c.f.uf.length]

theorem msgSizeParts_sum (c : MsgC) : (msgSizeParts c).sum = msgSize c := by
  rcases c with ⟨f, rs⟩
  simp only [msgSizeParts, msgSize, MsgFC.size, MsgC.f, MsgC.resps, List.sum_cons, List.sum_nil,
    respsSize_eq]
  cases f.snapshot <;> simp only <;> omega

theorem take_succ_sum (ps : List Nat) (k x : Nat) (h : ps[k]? = some x) :
    (ps.take (k + 1)).sum = (ps.take k).sum + x := by
  rw [List.take_add_one, h]; simp

theorem take_sum_le (ps : List Nat) (k : Nat) : (ps.take k).sum ≤ ps.sum := by
  conv => rhs; rw [← List.take_append_drop k ps]
  rw [List.sum_append]; omega

/-- **One field's part added to the running sum**: below the whole size's bound, the step's. -/
theorem partStep (c : MsgC) (k x : Nat) (hx : (msgSizeParts c)[k]? = some x) (Q : Prop) (nv nv' : w64)
    (hn : Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take k).sum : Int))
    (hs : Q → ∀ A : Nat, sint.Z nv = (A : Int) → A + x < 2 ^ 63 → sint.Z nv' = (A : Int) + (x : Int)) :
    Q → msgSize c < 2 ^ 63 → sint.Z nv' = (((msgSizeParts c).take (k + 1)).sum : Int) := by
  intro hq hb
  have h1 := take_sum_le (msgSizeParts c) (k + 1)
  rw [take_succ_sum _ k x hx] at h1 ⊢
  rw [msgSizeParts_sum] at h1
  rw [hs hq _ (hn hq hb) (by omega)]
  push_cast; rfl

/-- **One element of a repeated field (part `k`, the elements' parts `xs`) added to the running sum.** -/
theorem loopStep (c : MsgC) (k : Nat) (xs : List Nat) (hk : (msgSizeParts c)[k]? = some xs.sum)
    (j x : Nat) (hx : xs[j]? = some x) (Q : Prop) (nv nv' : w64)
    (hn : Q → msgSize c < 2 ^ 63 → sint.Z nv = ((((msgSizeParts c).take k).sum + (xs.take j).sum : Nat) : Int))
    (hs : Q → ∀ A : Nat, sint.Z nv = (A : Int) → A + x < 2 ^ 63 → sint.Z nv' = (A : Int) + (x : Int)) :
    Q → msgSize c < 2 ^ 63 →
      sint.Z nv' = ((((msgSizeParts c).take k).sum + (xs.take (j + 1)).sum : Nat) : Int) := by
  intro hq hb
  have h1 := take_sum_le (msgSizeParts c) (k + 1)
  rw [take_succ_sum _ k _ hk, msgSizeParts_sum] at h1
  have h2 := take_sum_le xs (j + 1)
  rw [take_succ_sum _ j x hx] at h2 ⊢
  rw [hs hq _ (hn hq hb) (by omega)]
  push_cast; omega

/-- The loop's start. -/
theorem loopStart (c : MsgC) (k : Nat) (xs : List Nat) (Q : Prop) (nv : w64)
    (hn : Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take k).sum : Int)) :
    Q → msgSize c < 2 ^ 63 → sint.Z nv = ((((msgSizeParts c).take k).sum + (xs.take 0).sum : Nat) : Int) := by
  intro hq hb; rw [hn hq hb]; simp

/-- The loop's end: the part's whole sum. -/
theorem loopEnd (c : MsgC) (k : Nat) (xs : List Nat) (hk : (msgSizeParts c)[k]? = some xs.sum)
    (j : Nat) (hj : xs.length ≤ j) (Q : Prop) (nv : w64)
    (hn : Q → msgSize c < 2 ^ 63 →
      sint.Z nv = ((((msgSizeParts c).take k).sum + (xs.take j).sum : Nat) : Int)) :
    Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take (k + 1)).sum : Int) := by
  intro hq hb
  rw [hn hq hb, take_succ_sum _ k _ hk, List.take_of_length_le hj]

/-- The whole sum. -/
theorem partAll (c : MsgC) : ((msgSizeParts c).take (14 + 1)).sum = msgSize c := by
  rw [← msgSizeParts_sum]
  rfl

/-- An unset field adds nothing. -/
theorem stepNone (nv : w64) : ∀ A : Nat, sint.Z nv = (A : Int) → A + 0 < 2 ^ 63 →
    sint.Z nv = (A : Int) + ((0 : Nat) : Int) := by
  intro A h _; rw [h]; simp

/-- A set `uint64` field: its tag and varint. -/
theorem stepW64 (nv v : w64) : ∀ A : Nat, sint.Z nv = (A : Int) → A + optW64Size (some v) < 2 ^ 63 →
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat v) : Int)) = (A : Int) + (optW64Size (some v) : Int) := by
  intro A h hb
  have := sizeStep1 nv v A h (by simpa [optW64Size, optVarintSize] using hb)
  rw [this]; try simp [optW64Size, optVarintSize]

/-- A set enum field (`Type`): its tag and its value's varint, sign-extended. -/
theorem stepEnum (nv : w64) (t : w32) : ∀ A : Nat, sint.Z nv = (A : Int) →
    A + optVarintSize (some (uint.Z (W64 (sint.Z t))).toNat) < 2 ^ 63 →
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 (sint.Z t))) : Int)) =
      (A : Int) + (optVarintSize (some (uint.Z (W64 (sint.Z t))).toNat) : Int) := by
  intro A h hb
  have := sizeStep1 nv (W64 (sint.Z t)) A h (by simpa [optVarintSize] using hb)
  rw [this]; try simp [optVarintSize]

/-- A set `bool` field (`Reject`): its tag and a one-byte varint. -/
theorem stepBool (nv : w64) (b : Bool) : ∀ A : Nat, sint.Z nv = (A : Int) → A + optBoolSize (some b) < 2 ^ 63 →
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (if b then W64 1 else W64 0)) : Int)) =
      (A : Int) + (optBoolSize (some b) : Int) := by
  intro A h hb
  have := sizeStepBool nv A b h (by simpa [optBoolSize] using hb)
  rw [this]; simp [optBoolSize]

/-- A set `bytes` field (`Context`): its tag, its length's varint and its bytes. -/
theorem stepBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) :
    ∀ A : Nat, sint.Z nv = (A : Int) → A + optBytesSize (some d) < 2 ^ 63 →
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A : Int) + (optBytesSize (some d) : Int) := by
  intro A h hb
  simp only [optBytesSize, lenSize] at hb ⊢
  rw [hL]
  have hd : d.length < 2 ^ 63 := by omega
  have hv : varintSize d.length ≤ 10 := varintSize_le_10_of_lt _ (by omega)
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

/-- A nested message (the snapshot, an entry, a response) of size `s`: its tag, its size's varint and
its bytes. -/
theorem stepSub (nv k : w64) (s : Nat) (hk : s < 2 ^ 63 → sint.Z k = (s : Int)) :
    ∀ A : Nat, sint.Z nv = (A : Int) → A + lenSize s < 2 ^ 63 →
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = (A : Int) + (lenSize s : Int) := by
  intro A h hb
  have hs : s < 2 ^ 63 := by simp only [lenSize] at hb; omega
  rw [sizeStep nv k A s h (hk hs) (by simpa [lenSize] using hb)]
  simp [lenSize]

/-- The unknown fields. -/
theorem stepUf (nv : w64) (u : List w8) : ∀ A : Nat, sint.Z nv = (A : Int) → A + u.length < 2 ^ 63 →
    sint.Z (nv + W64 (u.length : Int)) = (A : Int) + (u.length : Int) := by
  intro A h hb
  rw [sizeAdd nv A u.length h hb]

/-- A response is smaller than its message (the induction over responses). -/
theorem MsgC.sizeOf_resp {f : MsgFC} {rs : List (Loc × MsgC)} {p : Loc} {c : MsgC} (h : (p, c) ∈ rs) :
    sizeOf c < sizeOf (MsgC.mk f rs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [MsgC.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at *
  omega

theorem MsgC.sizeOf_resp' {c : MsgC} {j : Nat} {p : Loc} {r : MsgC} (h : c.resps[j]? = some (p, r)) :
    sizeOf r < sizeOf c := by
  rcases c with ⟨f, rs⟩
  exact MsgC.sizeOf_resp (List.mem_of_getElem? h)

end pure


/-! ## The encoding, field by field -/

section enc
variable [GooseExts]

/-- An entry's encoding has its size (`entryEncC_ok`'s second half, which needs neither premise). -/
theorem entryEncC_length (c : EntryC) : (entryEncC c).length = entrySize c := by
  unfold entryEncC entryEncRaw
  rw [Wire.encode_length, entryRecs_length]
  have he : ∀ t : w32, (uint.Z (W64 (sint.Z t))).toNat = enumVarint t := fun t => by
    simp [enumVarint]
  rcases c with ⟨tm, ix, ty, d, uf⟩
  simp only [entrySize, optVarintSize, he]
  cases ty <;> cases tm <;> cases ix <;> cases d <;> simp

theorem respsEncC_eq (rs : List (Loc × MsgC)) : respsEncC rs = rs.map fun r => msgEncC r.2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨p, c⟩; simp only [respsEncC, ih, List.map_cons]

/-- **A message's encoding, field by field**, in the order `PbModelAppend` writes the fields. -/
def msgEncParts (c : MsgC) : List (List w8) :=
  [encFields (optF 1 (fun t => .varint (enumVarint t)) c.f.type),
   encFields (optF 2 (fun v => .varint v.toNat) c.f.to),
   encFields (optF 3 (fun v => .varint v.toNat) c.f.frm),
   encFields (optF 4 (fun v => .varint v.toNat) c.f.term),
   encFields (optF 5 (fun v => .varint v.toNat) c.f.logTerm),
   encFields (optF 6 (fun v => .varint v.toNat) c.f.index),
   encFields ((c.f.entries.map entryEncC).map fun e => (7, .len e)),
   encFields (optF 8 (fun v => .varint v.toNat) c.f.commit),
   encFields (optF 9 .len (c.f.snapshot.map snapEncC)),
   encFields (optF 10 (fun b => .varint (boolVarint b)) c.f.reject),
   encFields (optF 11 (fun v => .varint v.toNat) c.f.rejectHint),
   encFields (optF 12 .len c.f.context),
   encFields (optF 13 (fun v => .varint v.toNat) c.f.vote),
   encFields ((c.resps.map fun r => msgEncC r.2).map fun e => (14, .len e)),
   c.f.uf]

/-- **`msgEncC` field by field.** -/
theorem msgEncC_unfold (c : MsgC) : msgEncC c = (msgEncParts c).flatten := by
  rcases c with ⟨f, rs⟩
  simp only [msgEncC, msgEncRaw, Wire.encode, msgRecs, Wire.encFields_append, msgEncParts, MsgC.f,
    MsgC.resps, respsEncC_eq, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil]

theorem msgEncTake_succ (ps : List (List w8)) (k : Nat) (x : List w8) (h : ps[k]? = some x) :
    (ps.take (k + 1)).flatten = (ps.take k).flatten ++ x := by
  rw [List.take_add_one, h]; simp

/-- **One field's part appended**: the bytes so far are the first `k` parts', then the `k`-th's. -/
theorem msgEncPart (c : MsgC) (k : Nat) (x : List w8) (hx : (msgEncParts c)[k]? = some x)
    (bs acc y : List w8) (hacc : acc = bs ++ ((msgEncParts c).take k).flatten) (hy : y = x) :
    acc ++ y = bs ++ ((msgEncParts c).take (k + 1)).flatten := by
  rw [msgEncTake_succ _ k x hx, hacc, hy, List.append_assoc]

/-- An unset field: nothing appended. -/
theorem msgEncPartNil (c : MsgC) (k : Nat) (x : List w8) (hx : (msgEncParts c)[k]? = some x) (hx0 : x = [])
    (bs acc : List w8) (hacc : acc = bs ++ ((msgEncParts c).take k).flatten) :
    acc = bs ++ ((msgEncParts c).take (k + 1)).flatten := by
  rw [msgEncTake_succ _ k x hx, hacc, hx0, List.append_nil]

/-- A field written in two appends (a tag, then a varint or the bytes). -/
theorem msgEncPart2 (c : MsgC) (k : Nat) (x : List w8) (hx : (msgEncParts c)[k]? = some x)
    (bs acc t v : List w8) (hacc : acc = bs ++ ((msgEncParts c).take k).flatten) (hy : t ++ v = x) :
    acc ++ t ++ v = bs ++ ((msgEncParts c).take (k + 1)).flatten := by
  rw [List.append_assoc]; exact msgEncPart c k x hx bs acc _ hacc hy

/-- A nested message written in three appends (its tag, its length, its bytes). -/
theorem msgEncPart3 (c : MsgC) (k : Nat) (x : List w8) (hx : (msgEncParts c)[k]? = some x)
    (bs acc t v e : List w8) (hacc : acc = bs ++ ((msgEncParts c).take k).flatten) (hy : t ++ (v ++ e) = x) :
    acc ++ t ++ v ++ e = bs ++ ((msgEncParts c).take (k + 1)).flatten := by
  rw [List.append_assoc, List.append_assoc]; exact msgEncPart c k x hx bs acc _ hacc hy

/-- The whole message: the fifteen parts, the last the unknown fields. -/
theorem msgEncAll (c : MsgC) (bs acc : List w8) (hacc : acc = bs ++ ((msgEncParts c).take 14).flatten) :
    acc ++ c.f.uf = bs ++ msgEncC c := by
  rw [msgEncPart c 14 c.f.uf rfl bs acc c.f.uf hacc rfl, msgEncC_unfold]
  rfl

theorem msgEncNone {α : Type} (num : Nat) (f : α → FVal) : encFields (optF num f none) = [] := rfl

/-- A set `uint64` field: its tag and varint, as `pbcodec.AppendTag`/`AppendVarint` write them. -/
theorem msgEncW64 (num : Nat) (kw tw : Nat) (v : w64) (hk : kw = num) (ht : tw = 0) :
    Wire.tag kw tw ++ varintEnc (uint.nat v) =
      encFields (optF num (fun v => .varint v.toNat) (some v)) := by
  rw [hk, ht]; simp [encFields, optF, Wire.record, FVal.wt, FVal.payload]

/-- A set enum field (`Type`). -/
theorem msgEncEnum (t : w32) (kw tw : Nat) (x : w64) (hk : kw = 1) (ht : tw = 0)
    (hx : uint.nat x = enumVarint t) :
    Wire.tag kw tw ++ varintEnc (uint.nat x) =
      encFields (optF 1 (fun t => .varint (enumVarint t)) (some t)) := by
  rw [hk, ht, hx]; simp [encFields, optF, Wire.record, FVal.wt, FVal.payload]

/-- A set `bool` field (`Reject`). -/
theorem msgEncBool (b : Bool) (kw tw : Nat) (hk : kw = 10) (ht : tw = 0) :
    Wire.tag kw tw ++ varintEnc (uint.nat (if b then W64 1 else W64 0)) =
      encFields (optF 10 (fun b => .varint (boolVarint b)) (some b)) := by
  rw [hk, ht]; cases b <;> simp [encFields, optF, Wire.record, FVal.wt, FVal.payload, boolVarint]

/-- A set `bytes` field (`Context`), as `pbcodec.AppendBytes` writes it. -/
theorem msgEncBytes (d : List w8) (kw tw : Nat) (hk : kw = 12) (ht : tw = 2) :
    Wire.tag kw tw ++ FVal.payload (.len d) = encFields (optF 12 .len (some d)) := by
  rw [hk, ht]; simp [encFields, optF, Wire.record, FVal.wt]

/-- A nested message's record: its tag, its length (checked: `uint.nat k` is the bytes' length) and
its bytes. -/
theorem msgEncSub (num : Nat) (kw tw : Nat) (k : w64) (e : List w8) (hk : kw = num) (ht : tw = 2)
    (he : uint.nat k = e.length) :
    Wire.tag kw tw ++ (varintEnc (uint.nat k) ++ e) = Wire.record num (.len e) := by
  rw [hk, ht, he]; simp [Wire.record, FVal.wt, FVal.payload]

/-- The snapshot's part, when set. -/
theorem msgEncSnap (s : SnapC) : encFields (optF 9 .len ((some s).map snapEncC)) =
    Wire.record 9 (.len (snapEncC s)) := by
  simp [encFields, optF]

/-- A nested message's record as the encoding's part. -/
theorem msgEncSubOpt (num : Nat) (kw tw : Nat) (k : w64) (e : List w8) (hk : kw = num) (ht : tw = 2)
    (he : uint.nat k = e.length) :
    Wire.tag kw tw ++ (varintEnc (uint.nat k) ++ e) = encFields (optF num .len (some e)) := by
  rw [msgEncSub num kw tw k e hk ht he]; simp [encFields, optF]

/-- **One element of a repeated message field (part `k`, numbered `num`) appended.** -/
theorem msgEncLoopStep (c : MsgC) (k num : Nat) (es : List (List w8))
    (_hk : (msgEncParts c)[k]? = some (encFields (es.map fun e => (num, .len e))))
    (bs acc : List w8) (j : Nat) (e : List w8) (he : es[j]? = some e)
    (hacc : acc = bs ++ ((msgEncParts c).take k).flatten ++ encFields ((es.take j).map fun e => (num, .len e)))
    (t v : List w8) (hy : t ++ (v ++ e) = Wire.record num (.len e)) :
    acc ++ t ++ v ++ e =
      bs ++ ((msgEncParts c).take k).flatten ++ encFields ((es.take (j + 1)).map fun e => (num, .len e)) := by
  rw [List.append_assoc, List.append_assoc, hacc, hy, List.take_add_one, he]
  simp [Wire.encFields_append, encFields]

/-- The loop's start. -/
theorem msgEncLoopStart (c : MsgC) (k num : Nat) (es : List (List w8)) (bs acc : List w8)
    (hacc : acc = bs ++ ((msgEncParts c).take k).flatten) :
    acc = bs ++ ((msgEncParts c).take k).flatten ++ encFields ((es.take 0).map fun e => (num, .len e)) := by
  rw [hacc]; simp [encFields]

/-- The loop's end: the part whole. -/
theorem msgEncLoopEnd (c : MsgC) (k num : Nat) (es : List (List w8))
    (hk : (msgEncParts c)[k]? = some (encFields (es.map fun e => (num, .len e))))
    (bs acc : List w8) (j : Nat) (hj : es.length ≤ j)
    (hacc : acc = bs ++ ((msgEncParts c).take k).flatten ++ encFields ((es.take j).map fun e => (num, .len e))) :
    acc = bs ++ ((msgEncParts c).take (k + 1)).flatten := by
  rw [hacc, msgEncTake_succ _ k _ hk, List.take_of_length_le hj, List.append_assoc]

/-- **Each part's length is its size's part**, given the responses' encodings' lengths. -/
theorem msgEncParts_length (c : MsgC) (hr : ∀ r ∈ c.resps, (msgEncC r.2).length = msgSize r.2) :
    (msgEncParts c).map List.length = msgSizeParts c := by
  have hents : (Wire.encFields ((c.f.entries.map entryEncC).map fun e => (7, FVal.len e))).length =
      (c.f.entries.map fun e => lenSize (entrySize e)).sum := by
    rw [encFields_map_length, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [Function.comp, record_length_small _ _ (by decide : 7 < 16), payload_len,
      entryEncC_length, lenSize]
    omega
  have hresps : (Wire.encFields ((c.resps.map fun r => msgEncC r.2).map fun e => (14, FVal.len e))).length =
      (c.resps.map fun r => lenSize (msgSize r.2)).sum := by
    rw [encFields_map_length, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr'
    simp only [Function.comp, record_length_small _ _ (by decide : 14 < 16), payload_len, hr r hr', lenSize]
    omega
  have htype : (Wire.encFields (optF 1 (fun t => FVal.varint (enumVarint t)) c.f.type)).length =
      optVarintSize (c.f.type.map fun t => (uint.Z (W64 (sint.Z t))).toNat) := by
    simp only [enumVarint_eq]
    rw [encFields_optF_length]
    cases c.f.type <;> simp [optVarintSize, record_length_small _ _ (by decide : 1 < 16), payload_varint]
  simp only [msgEncParts, msgSizeParts, List.map_cons, List.map_nil, htype, hents, hresps,
    optW64_length _ _ (by decide : 2 < 16), optW64_length _ _ (by decide : 3 < 16),
    optW64_length _ _ (by decide : 4 < 16), optW64_length _ _ (by decide : 5 < 16),
    optW64_length _ _ (by decide : 6 < 16), optW64_length _ _ (by decide : 8 < 16),
    optSub_length _ _ _ snapEncC_length _ (by decide : 9 < 16),
    optBool_length _ _ (by decide : 10 < 16), optW64_length _ _ (by decide : 11 < 16),
    optLen_length _ _ (by decide : 12 < 16), optW64_length _ _ (by decide : 13 < 16)]
  cases c.f.snapshot <;> rfl

theorem msgEncC_length_aux (N : Nat) : ∀ c : MsgC, sizeOf c < N → (msgEncC c).length = msgSize c := by
  induction N with
  | zero => intro c h; omega
  | succ N ih =>
    intro c hc
    rw [msgEncC_unfold, List.length_flatten, ← msgSizeParts_sum,
      msgEncParts_length c (fun r hr => ih r.2 (by
        rcases c with ⟨f, rs⟩
        simp only [MsgC.resps] at hr
        have := MsgC.sizeOf_resp (f := f) (p := r.1) (c := r.2) hr
        omega))]

/-- **A message's encoding has `PbModelSize`'s length**, its responses' included. -/
theorem msgEncC_length (c : MsgC) : (msgEncC c).length = msgSize c :=
  msgEncC_length_aux _ c (Nat.lt_succ_self _)

/-- Each part is at most the whole size. -/
theorem part_le (c : MsgC) (k x : Nat) (hx : (msgSizeParts c)[k]? = some x) : x ≤ msgSize c := by
  rw [← msgSizeParts_sum]; exact nat_le_sum_of_mem (List.mem_of_getElem? hx)

theorem snapSize_lt (c : MsgC) (s : SnapC) (h : c.f.snapshot = some s) (hb : msgSize c < 2 ^ 63) :
    snapSize s < 2 ^ 63 := by
  have := part_le c 8 _ rfl
  simp only [h, lenSize] at this; omega

theorem entrySize_lt (c : MsgC) (j : Nat) (e : EntryC) (h : c.f.entries[j]? = some e) (hb : msgSize c < 2 ^ 63) :
    entrySize e < 2 ^ 63 := by
  have h1 := part_le c 6 _ rfl
  have h2 : lenSize (entrySize e) ≤ (c.f.entries.map fun e => lenSize (entrySize e)).sum :=
    nat_le_sum_of_mem (List.mem_map.2 ⟨e, List.mem_of_getElem? h, rfl⟩)
  have h3 : entrySize e ≤ lenSize (entrySize e) := by unfold lenSize; omega
  omega

theorem respSize_lt (c : MsgC) (j : Nat) (p : Loc) (r : MsgC) (h : c.resps[j]? = some (p, r))
    (hb : msgSize c < 2 ^ 63) : msgSize r < 2 ^ 63 := by
  have h1 := part_le c 13 _ rfl
  have h2 : lenSize (msgSize r) ≤ (c.resps.map fun r => lenSize (msgSize r.2)).sum :=
    nat_le_sum_of_mem (List.mem_map.2 ⟨(p, r), List.mem_of_getElem? h, rfl⟩)
  have h3 : msgSize r ≤ lenSize (msgSize r) := by unfold lenSize; omega
  omega

end enc


/-! ## The merge -/

section merge
variable [GooseExts]

/-- **A message's own fields holding `s` merged into ones holding `d`** (protobuf-go's `mergePointer`):
each scalar and `Context` set in `s` overwrites (`Context` copied into a fresh non-nil slice), each of `s`'s
entries merged into a fresh entry and appended, a set snapshot merged into `d`'s (empty if none), the
unknown fields appended. -/
def snapMergeOpt (d s : Option SnapC) : Option SnapC :=
  match s with | none => d | some x => some (snapMergeC (d.getD snapEmpty) x)

def msgFMerge (d s : MsgFC) : MsgFC :=
  ⟨s.type.or d.type, s.to.or d.to, s.frm.or d.frm, s.term.or d.term, s.logTerm.or d.logTerm,
   s.index.or d.index, d.entries ++ s.entries.map (entMergeC entEmpty), s.commit.or d.commit,
   s.vote.or d.vote,
   snapMergeOpt d.snapshot s.snapshot,
   s.reject.or d.reject, s.rejectHint.or d.rejectHint, s.context.or d.context, d.uf ++ s.uf⟩

mutual
/-- **A message holding `c` merged into one being decoded holding `t`**: its own fields by `msgFMerge`,
each response merged into a fresh message (recursively) and appended. -/
def msgMergeC : MsgT → MsgC → MsgT
  | t, .mk f rs => .mk (msgFMerge t.f f) (t.resps ++ respsMergeC rs)
/-- The responses, each merged into a fresh message. -/
def respsMergeC : List (Loc × MsgC) → List MsgT
  | [] => []
  | (_, r) :: rs => msgMergeC msgEmpty r :: respsMergeC rs
end

theorem respsMergeC_eq (rs : List (Loc × MsgC)) :
    respsMergeC rs = rs.map fun r => msgMergeC msgEmpty r.2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨p, c⟩; simp only [respsMergeC, ih, List.map_cons]

theorem msgMergeC_eq (t : MsgT) (c : MsgC) :
    msgMergeC t c = .mk (msgFMerge t.f c.f) (t.resps ++ c.resps.map fun r => msgMergeC msgEmpty r.2) := by
  rcases c with ⟨f, rs⟩
  simp only [msgMergeC, respsMergeC_eq, MsgC.f, MsgC.resps]

end merge

/-! ## A message with its responses owned -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

mutual
/-- **A `*Message` at `dq` holding exactly `c`, its responses owned too** (each at `dq`, at its own
content): `msgPtsCC` and its responses, recursively. -/
def msgOwnCC : Loc → DFrac → DFrac → Bool → MsgC → IProp GF
  | l, dq, dqe, cap, .mk f rs => iprop(msgPtsCC l dq dqe cap (.mk f rs) ∗ respsOwnCC dq rs)
/-- The responses, each owned at its content. -/
def respsOwnCC : DFrac → List (Loc × MsgC) → IProp GF
  | _, [] => iprop(emp)
  | dq, (p, c) :: rs => iprop(msgOwnCC p dq dq false c ∗ respsOwnCC dq rs)
end

open Iris.ProofMode in
theorem msgOwnCC_unfold (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) :
    msgOwnCC (GF := GF) l dq dqe cap c ⊣⊢ msgPtsCC l dq dqe cap c ∗ respsOwnCC dq c.resps := by
  rcases c with ⟨f, rs⟩
  simp only [msgOwnCC, MsgC.resps]
  exact .rfl

open Iris.ProofMode in
theorem respsOwnCC_big (dq : DFrac) (rs : List (Loc × MsgC)) :
    respsOwnCC (GF := GF) dq rs ⊣⊢ [∗list] x ∈ rs, msgOwnCC x.1 dq dq false x.2 := by
  induction rs with
  | nil => simp only [respsOwnCC]; exact .rfl
  | cons x rs ih =>
    rcases x with ⟨p, c⟩
    simp only [respsOwnCC]
    exact BI.sep_congr .rfl ih

open Iris.ProofMode in
theorem entRoC_nn (p : Loc) (c : EntryC) : entRoC (GF := GF) p c ⊢ ⌜p ≠ null⌝ := by
  unfold entRoC
  iintro ⟨%pt, %pi, %pty, %ds, %Hnn, -⟩
  ipureintro; exact Hnn

open Iris.ProofMode in
theorem msgOwnCC_nn (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) :
    msgOwnCC (GF := GF) l dq dqe cap c ⊢ ⌜l ≠ null⌝ ∗ msgOwnCC l dq dqe cap c := by
  iintro H
  ihave ⟨Hm, Hr⟩ := (msgOwnCC_unfold l dq dqe cap c).1 $$ H
  ihave %Hnn : ⌜l ≠ null⌝ $$ [Hm]
  · iunfold msgPtsCC at Hm
    icases Hm with ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rsl,
      %Hnn, -⟩
    ipureintro; exact Hnn
  isplitr
  · ipureintro; exact Hnn
  iapply (msgOwnCC_unfold l dq dqe cap c).2
  iframe

open Iris.ProofMode in
theorem ownSnapCC_nn (p : Loc) (dq : DFrac) (s : SnapC) :
    ownSnapCC (GF := GF) p dq s ⊢ ⌜p ≠ null⌝ := by
  unfold ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, -⟩
  ipureintro; exact Hnn

open Iris.ProofMode in
/-- One response taken out of the responses, to be put back. -/
theorem respsOwnCC_acc (dq : DFrac) (rs : List (Loc × MsgC)) (j : Nat) (p : Loc) (c : MsgC)
    (h : rs[j]? = some (p, c)) :
    respsOwnCC (GF := GF) dq rs ⊢ msgOwnCC p dq dq false c ∗ (msgOwnCC p dq dq false c -∗ respsOwnCC dq rs) := by
  induction rs generalizing j with
  | nil => simp at h
  | cons r rs ih =>
    rcases r with ⟨p0, c0⟩
    simp only [respsOwnCC]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      iintro ⟨H, Hr⟩
      iframe H
      iintro H
      iframe
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      iintro ⟨H0, Hr⟩
      ihave ⟨H, Hback⟩ := ih j h $$ Hr
      iframe H
      iintro H
      iframe H0
      iapply Hback $$ H

open Iris.ProofMode in
/-- With no responses, `msgOwnCC` is `msgPtsCC`. -/
theorem msgOwnCC_nil (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) (h : c.resps = []) :
    msgOwnCC (GF := GF) l dq dqe cap c ⊣⊢ msgPtsCC l dq dqe cap c := by
  refine (msgOwnCC_unfold l dq dqe cap c).trans ?_
  rw [h]
  simp only [respsOwnCC]
  exact BI.sep_emp

open Iris.ProofMode in
/-- Folding `msgPtsCC` back from its fields. -/
theorem msgPtsCC_fold (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC)
    (pty pto pfr pte plt pix pco pvo prj prh : Loc) (es : GoSlice) (els : List Loc)
    (ps : Loc) (cs rs : GoSlice) (hl : l ≠ null) :
    (l.[raftpb.Message, go!"Type"] ↦{dq} pty : IProp GF) -∗ optCell pty c.f.type -∗
    l.[raftpb.Message, go!"To"] ↦{dq} pto -∗ optCell pto c.f.to -∗
    l.[raftpb.Message, go!"From"] ↦{dq} pfr -∗ optCell pfr c.f.frm -∗
    l.[raftpb.Message, go!"Term"] ↦{dq} pte -∗ optCell pte c.f.term -∗
    l.[raftpb.Message, go!"LogTerm"] ↦{dq} plt -∗ optCell plt c.f.logTerm -∗
    l.[raftpb.Message, go!"Index"] ↦{dq} pix -∗ optCell pix c.f.index -∗
    l.[raftpb.Message, go!"Commit"] ↦{dq} pco -∗ optCell pco c.f.commit -∗
    l.[raftpb.Message, go!"Vote"] ↦{dq} pvo -∗ optCell pvo c.f.vote -∗
    l.[raftpb.Message, go!"Reject"] ↦{dq} prj -∗ optCell prj c.f.reject -∗
    l.[raftpb.Message, go!"RejectHint"] ↦{dq} prh -∗ optCell prh c.f.rejectHint -∗
    l.[raftpb.Message, go!"Entries"] ↦{dq} es -∗ es ↦*{dqe} els -∗
      ([∗list] p;e ∈ els;c.f.entries, entRoC p e) -∗
      (if cap then ownSliceCap Loc es (DFrac.own 1) else emp) -∗
    l.[raftpb.Message, go!"Snapshot"] ↦{dq} ps -∗ snapOptCC ps dq c.f.snapshot -∗
    l.[raftpb.Message, go!"Context"] ↦{dq} cs -∗ bytesC cs c.f.context -∗
    l.[raftpb.Message, go!"Responses"] ↦{dq} rs -∗ rs ↦*{dq} c.resps.map Prod.fst -∗
    pbMsg raftpb.Message l c.f.uf -∗ msgPtsCC l dq dqe cap c := by
  iintro Hty Cty Hto Cto Hfr Cfr Hte Cte Hlt Clt Hix Cix Hco Cco Hvo Cvo Hrj Crj Hrh Crh HE He Hents Hcap
    HS Hs HC Hc HR Hr Hpb
  unfold msgPtsCC
  iexists pty, pto, pfr, pte, plt, pix, pco, pvo, prj, prh, es, els, ps, cs, rs
  iframe
  ipureintro; exact hl


end defs

/-! ## The recursive carrier (2026-12-03): agreement, freezing, and the witness -/

section carrier
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

open Iris.ProofMode in
/-- A frozen entry's fields, its unknown fields included, are a frozen view of it. -/
theorem entRoC_cellsU (l : Loc) (c : EntryC) : entRoC (GF := GF) l c ⊢ entCellsU l c := by
  unfold entRoC entCellsU entCells
  iintro ⟨%pt, %pi, %pty, %ds, -, #HT, #HTc, #HI, #HIc, #HY, #HYc, #HD, #HDc, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  isplitl
  · iexists pt, pi, pty, ds
    iframe #
  · iexists us
    iframe HU Hu

theorem entsRoC_cellsU (els : List Loc) (es : List EntryC) :
    ([∗list] p;e ∈ els;es, entRoC (GF := GF) p e) ⊢ [∗list] p;e ∈ els;es, entCellsU (GF := GF) p e :=
  BigSepL2.bigSepL2_mono_of_forall (fun {_ p e} => entRoC_cellsU p e)

open Iris.ProofMode in
theorem snapOptCC_fcAgree (p : Loc) (dq : DFrac) : ∀ o o' : Option SnapC,
    snapOptCC (GF := GF) p dq o ⊢ snapOptCells p o' -∗ ⌜o' = o⌝ ∗ snapOptCC p dq o
  | none, none => by
    simp only [snapOptCC, snapOptCells]; iintro %h _; ipureintro; exact ⟨trivial, h⟩
  | none, some _ => by
    simp only [snapOptCC, snapOptCells]; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some c, none => by
    simp only [snapOptCC, snapOptCells]
    iintro H %h
    ihave %hn := ownSnapCC_ne_null' _ _ _ $$ H
    exact absurd h hn
  | some c, some c' => by
    simp only [snapOptCC, snapOptCells]
    iintro H ⟨-, #Hc⟩
    ihave ⟨%e, H⟩ := ownSnapCC_fcAgree p dq c c' $$ H Hc
    iframe; ipureintro; rw [e]

open Iris.ProofMode in
theorem snapOptCC_cells (p : Loc) : ∀ o : Option SnapC,
    snapOptCC (GF := GF) p DFrac.discard o ⊢ snapOptCells p o
  | none => by simp only [snapOptCC, snapOptCells]; exact .rfl
  | some s => by
    simp only [snapOptCC, snapOptCells]
    iintro #H
    ihave %hn := ownSnapCC_ne_null' _ _ _ $$ H
    isplitr
    · ipureintro; exact hn
    iapply ownSnapCC_cells; iexact H

open Iris.ProofMode in
/-- **A message's own fields at `dq` agree with every frozen view of them.** -/
theorem msgPtsCC_fcAgree (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) (f : MsgFC) (rps : List Loc) :
    msgPtsCC (GF := GF) l dq dqe cap c ⊢ msgFCells l f rps -∗
      ⌜f = c.f ∧ rps = c.resps.map Prod.fst⌝ ∗ msgPtsCC l dq dqe cap c := by
  unfold msgPtsCC msgFCells
  iintro ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rs,
      %Hl, HTy, #CTy, HTo, #CTo, HFr, #CFr, HTe, #CTe, HLt, #CLt, HIx, #CIx, HCo, #CCo, HVo, #CVo,
      HRj, #CRj, HRh, #CRh, HE, He, #Hents, Hcap, HS, Hs, HC, #Cc, HR, Hr, #Hpb⟩
    ⟨%pty', %pto', %pfr', %pte', %plt', %pix', %pco', %pvo', %prj', %prh', %es', %els', %ps', %cs', %rs',
      %us', #HTy', #CTy', #HTo', #CTo', #HFr', #CFr', #HTe', #CTe', #HLt', #CLt', #HIx', #CIx', #HCo', #CCo',
      #HVo', #CVo', #HRj', #CRj', #HRh', #CRh', #HE', #He', #Hents', #HS', #Hs', #HC', #Cc', #HR', #Hr',
      #HU', #Hu'⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  icombine HTy' HTy gives %a1
  icombine HTo' HTo gives %a2
  icombine HFr' HFr gives %a3
  icombine HTe' HTe gives %a4
  icombine HLt' HLt gives %a5
  icombine HIx' HIx gives %a6
  icombine HCo' HCo gives %a7
  icombine HVo' HVo gives %a8
  icombine HRj' HRj gives %a9
  icombine HRh' HRh gives %a10
  icombine HE' HE gives %a11
  icombine HS' HS gives %a12
  icombine HC' HC gives %a13
  icombine HR' HR gives %a14
  ihave %a15 := typedPointsto_agree_wand _ _ _ _ _ $$ HU' HU
  subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  ihave %b1 := optCell_agree _ _ _ $$ CTy' CTy
  ihave %b2 := optCell_agree _ _ _ $$ CTo' CTo
  ihave %b3 := optCell_agree _ _ _ $$ CFr' CFr
  ihave %b4 := optCell_agree _ _ _ $$ CTe' CTe
  ihave %b5 := optCell_agree _ _ _ $$ CLt' CLt
  ihave %b6 := optCell_agree _ _ _ $$ CIx' CIx
  ihave %b7 := optCell_agree _ _ _ $$ CCo' CCo
  ihave %b8 := optCell_agree _ _ _ $$ CVo' CVo
  ihave %b9 := optCell_agree _ _ _ $$ CRj' CRj
  ihave %b10 := optCell_agree _ _ _ $$ CRh' CRh
  icombine He' He gives %b11
  subst b11
  ihave #Hents2 := entsRoC_cellsU _ _ $$ Hents
  ihave %b12 := entsCellsU_agree _ _ _ $$ Hents' Hents2
  ihave ⟨%b13, Hs⟩ := snapOptCC_fcAgree ps' dq _ _ $$ Hs Hs'
  ihave %b14 := bytesC_agree _ _ _ $$ Cc' Cc
  icombine Hr' Hr gives %b15
  ihave %b16 := ownSlice_agree _ _ _ _ _ $$ Hu' Hu
  isplitr
  · ipureintro
    refine ⟨?_, b15⟩
    rcases c with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
    rcases f with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [MsgC.f] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12 b13 b14 b16 ⊢
    subst b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12 b13 b14 b16
    rfl
  iexists pty', pto', pfr', pte', plt', pix', pco', pvo', prj', prh', es', els', ps', cs', rs'
  iframe
  iframe #
  ipureintro; exact Hl

open Iris.ProofMode in
/-- A frozen message's own fields are a frozen view of them (the slice's capacity, if held, given back). -/
theorem msgPtsCC_fcells (l : Loc) (cap : Bool) (c : MsgC) :
    msgPtsCC (GF := GF) l DFrac.discard DFrac.discard cap c ⊢
      msgFCells l c.f (c.resps.map Prod.fst) ∗ msgPtsCC l DFrac.discard DFrac.discard cap c := by
  unfold msgPtsCC
  iintro ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rs,
      %Hl, #HTy, #CTy, #HTo, #CTo, #HFr, #CFr, #HTe, #CTe, #HLt, #CLt, #HIx, #CIx, #HCo, #CCo, #HVo, #CVo,
      #HRj, #CRj, #HRh, #CRh, #HE, #He, #Hents, Hcap, #HS, #Hs, #HC, #Cc, #HR, #Hr, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  ihave #Hents2 := entsRoC_cellsU _ _ $$ Hents
  ihave #Hs2 := snapOptCC_cells _ _ $$ Hs
  isplitr [Hcap]
  · unfold msgFCells
    iexists pty, pto, pfr, pte, plt, pix, pco, pvo, prj, prh, es, els, ps, cs, rs, us
    iframe #
  · iexists pty, pto, pfr, pte, plt, pix, pco, pvo, prj, prh, es, els, ps, cs, rs
    iframe
    iframe #
    ipureintro; exact Hl

open Iris.ProofMode in
mutual
/-- **A message at `dq`, its responses owned too, agrees with every frozen view of it.** -/
theorem msgOwnCC_fcAgree : ∀ (l : Loc) (dq dqe : DFrac) (cap : Bool) (c c' : MsgC),
    msgOwnCC (GF := GF) l dq dqe cap c ⊢ msgCells l c' -∗ ⌜c' = c⌝ ∗ msgOwnCC l dq dqe cap c
  | l, dq, dqe, cap, .mk f rs, .mk f' rs' => by
    simp only [msgOwnCC, msgCells]
    iintro ⟨H, Hrs⟩ ⟨#Hc, #Hrc⟩
    ihave ⟨%h, H⟩ := msgPtsCC_fcAgree l dq dqe cap (.mk f rs) f' _ $$ H Hc
    obtain ⟨hf, hr⟩ := h
    simp only [MsgC.f, MsgC.resps] at hf hr
    subst hf
    ihave ⟨%e, Hrs⟩ := respsOwnCC_fcAgree dq rs rs' hr $$ Hrs Hrc
    iframe H Hrs
    ipureintro; rw [e]
theorem respsOwnCC_fcAgree : ∀ (dq : DFrac) (rs rs' : List (Loc × MsgC)), rs'.map Prod.fst = rs.map Prod.fst →
    respsOwnCC (GF := GF) dq rs ⊢ respsCells rs' -∗ ⌜rs' = rs⌝ ∗ respsOwnCC dq rs
  | _, [], [], _ => by
    simp only [respsOwnCC, respsCells]; iintro _ _; isplitl <;> first | (ipureintro; trivial) | itrivial
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | dq, (p, c) :: rs, (p', c') :: rs', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hrs⟩ := h
    subst hp
    simp only [respsOwnCC, respsCells]
    iintro ⟨H, Hrs⟩ ⟨#Hc, #Hrc⟩
    ihave ⟨%e1, H⟩ := msgOwnCC_fcAgree p' dq dq false c c' $$ H Hc
    ihave ⟨%e2, Hrs⟩ := respsOwnCC_fcAgree dq rs rs' hrs $$ Hrs Hrc
    iframe H Hrs
    ipureintro; rw [e1, e2]
end

open Iris.ProofMode in
mutual
/-- **A frozen message, its responses frozen too, is a frozen view of it.** -/
theorem msgOwnCC_cells : ∀ (l : Loc) (cap : Bool) (c : MsgC),
    msgOwnCC (GF := GF) l DFrac.discard DFrac.discard cap c ⊢
      msgCells l c ∗ msgOwnCC l DFrac.discard DFrac.discard cap c
  | l, cap, .mk f rs => by
    simp only [msgOwnCC, msgCells]
    iintro ⟨H, Hrs⟩
    ihave ⟨#Hc, H⟩ := msgPtsCC_fcells l cap (.mk f rs) $$ H
    ihave ⟨#Hrc, Hrs⟩ := respsOwnCC_cells rs $$ Hrs
    simp only [MsgC.f, MsgC.resps]
    iframe H Hrs Hc Hrc
theorem respsOwnCC_cells : ∀ (rs : List (Loc × MsgC)),
    respsOwnCC (GF := GF) DFrac.discard rs ⊢ respsCells rs ∗ respsOwnCC DFrac.discard rs
  | [] => by simp only [respsOwnCC, respsCells]; iintro _; isplitl <;> itrivial
  | (p, c) :: rs => by
    simp only [respsOwnCC, respsCells]
    iintro ⟨H, Hrs⟩
    ihave ⟨#Hc, H⟩ := msgOwnCC_cells p false c $$ H
    ihave ⟨#Hrc, Hrs⟩ := respsOwnCC_cells rs $$ Hrs
    iframe H Hrs Hc Hrc
end

open Iris.ProofMode in
/-- **The message's fields at any fraction agree with every carrier of it** (`pbCacheSt_store`'s `hag`). -/
theorem msgOwnCC_agree (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) :
    msgOwnCC (GF := GF) l dq dqe cap c ⊢
      ∀ n, pbCells raftpb.Message l c.f.uf n -∗ ⌜n = msgSize c⌝ ∗ msgOwnCC l dq dqe cap c := by
  simp only [pbCells_message]
  iintro H %n ⟨%c', #Hc, %Hm⟩
  ihave ⟨%e, H⟩ := msgOwnCC_fcAgree l dq dqe cap c c' $$ H Hc
  iframe H
  ipureintro; rw [← Hm.2, e]

open Iris.ProofMode in
/-- **A frozen message is a carrier of it** (`pbCacheSt_store`'s `hset`). -/
theorem msgOwnCC_pbCells (l : Loc) (cap : Bool) (c : MsgC) :
    msgOwnCC (GF := GF) l DFrac.discard DFrac.discard cap c ⊢
      pbCells raftpb.Message l c.f.uf (msgSize c) ∗ msgOwnCC l DFrac.discard DFrac.discard cap c := by
  simp only [pbCells_message]
  iintro H
  ihave ⟨#Hc, H⟩ := msgOwnCC_cells l cap c $$ H
  iframe H
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The entries' witnesses**, at the pointers the frozen `Entries` slice holds. -/
def msgEntsFresh (l : Loc) (es : List EntryC) : IProp GF :=
  iprop(∃ (s : GoSlice) (els : List Loc), l.[raftpb.Message, go!"Entries"] ↦□ s ∗ s ↦*□ els ∗
    [∗list] p;e ∈ els;es, entFresh p e)

instance msgEntsFresh_persistent (l : Loc) (es : List EntryC) :
    Persistent (msgEntsFresh (GF := GF) l es) := by
  unfold msgEntsFresh; infer_instance

/-- **The snapshot's witness**, at the pointer the frozen `Snapshot` field holds. -/
def msgSnapFresh (l : Loc) : Option SnapC → IProp GF
  | none => iprop(True)
  | some s => iprop(∃ ps : Loc, l.[raftpb.Message, go!"Snapshot"] ↦□ ps ∗ rsnapFresh ps s)

instance msgSnapFresh_persistent (l : Loc) (o : Option SnapC) :
    Persistent (msgSnapFresh (GF := GF) l o) := by
  cases o <;> unfold msgSnapFresh <;> infer_instance

mutual
/-- **A message's size caches are fresh, for good** (persistent): its own flag set to its size (`pbFresh`),
each entry's (`entFresh`), its snapshot's (`rsnapFresh`, with its metadata's and conf state's), and each
response's, recursively. Left by an uncached `PbModelSize` of the frozen message (2026-12-03); what a cached
one needs (a cached recompute reads every nested level's cache). -/
def msgFresh : Loc → MsgC → IProp GF
  | l, .mk f rs => iprop(pbFresh raftpb.Message l f.uf (msgSize (.mk f rs)) ∗ msgEntsFresh l f.entries ∗
      msgSnapFresh l f.snapshot ∗ respsFresh rs)
/-- The responses' witnesses. -/
def respsFresh : List (Loc × MsgC) → IProp GF
  | [] => iprop(emp)
  | (p, c) :: rs => iprop(msgFresh p c ∗ respsFresh rs)
end

mutual
theorem msgFresh_persistent : ∀ (l : Loc) (c : MsgC), Persistent (msgFresh (GF := GF) l c)
  | l, .mk f rs => by
    have := respsFresh_persistent rs
    simp only [msgFresh]; infer_instance
theorem respsFresh_persistent : ∀ rs : List (Loc × MsgC), Persistent (respsFresh (GF := GF) rs)
  | [] => by simp only [respsFresh]; infer_instance
  | (p, c) :: rs => by
    have := msgFresh_persistent p c
    have := respsFresh_persistent rs
    simp only [respsFresh]; infer_instance
end

instance msgFresh_persistent' (l : Loc) (c : MsgC) : Persistent (msgFresh (GF := GF) l c) :=
  msgFresh_persistent l c

instance respsFresh_persistent' (rs : List (Loc × MsgC)) : Persistent (respsFresh (GF := GF) rs) :=
  respsFresh_persistent rs

theorem msgFresh_unfold (l : Loc) (c : MsgC) :
    msgFresh (GF := GF) l c = iprop(pbFresh raftpb.Message l c.f.uf (msgSize c) ∗
      msgEntsFresh l c.f.entries ∗ msgSnapFresh l c.f.snapshot ∗ respsFresh c.resps) := by
  rcases c with ⟨f, rs⟩; rfl

open Iris.ProofMode in
/-- One response's witness, out of the responses'. -/
theorem respsFresh_lookup (rs : List (Loc × MsgC)) (j : Nat) (p : Loc) (c : MsgC) (h : rs[j]? = some (p, c)) :
    respsFresh (GF := GF) rs ⊢ msgFresh p c := by
  induction rs generalizing j with
  | nil => simp at h
  | cons r rs ih =>
    rcases r with ⟨p0, c0⟩
    simp only [respsFresh]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      iintro ⟨H, -⟩; iexact H
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      iintro ⟨-, H⟩
      iapply ih j h $$ H



open Iris.ProofMode in
/-- An entry's witness, out of the message's, at the pointer the `Entries` slice (at `dqe`) holds. -/
theorem msgEntsFresh_at (l : Loc) (dq dqe : DFrac) (es : GoSlice) (els : List Loc) (ents : List EntryC)
    (j : Nat) (x : Loc) (en : EntryC) (hx : els[j]? = some x) (hen : ents[j]? = some en) (fr : Bool) :
    (l.[raftpb.Message, go!"Entries"] ↦{dq} es : IProp GF) -∗ es ↦*{dqe} els -∗
      (if fr then msgEntsFresh l ents else iprop(True)) -∗
      l.[raftpb.Message, go!"Entries"] ↦{dq} es ∗ es ↦*{dqe} els ∗ (if fr then entFresh x en else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro HE He _
    iframe HE He
  · simp only [↓reduceIte]
    unfold msgEntsFresh
    iintro HE He ⟨%s, %els', #Hs, #Hels, #Hb⟩
    icombine Hs HE gives %e1
    subst e1
    icombine Hels He gives %e2
    subst e2
    iframe HE He
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => entFresh (GF := GF) a b) hx hen) $$ Hb

theorem take_succ_of_getElem? {α : Type} (xs : List α) (j : Nat) (x : α) (h : xs[j]? = some x) :
    xs.take (j + 1) = xs.take j ++ [x] := by
  rw [List.take_succ, h]; rfl

open Iris.ProofMode in
/-- The entries' witnesses collected through `PbModelSize`'s loop, one more. -/
theorem entsFresh_snoc (P Pc : Prop) (hP : P → Pc) (els : List Loc) (ents : List EntryC) (j : Nat) (x : Loc)
    (en : EntryC) (hx : els[j]? = some x) (hen : ents[j]? = some en) :
    (⌜P⌝ -∗ [∗list] p;e ∈ els.take j;ents.take j, entFresh (GF := GF) p e) ⊢
      (⌜Pc⌝ -∗ entFresh x en) -∗
      (⌜P⌝ -∗ [∗list] p;e ∈ els.take (j + 1);ents.take (j + 1), entFresh (GF := GF) p e) := by
  rw [take_succ_of_getElem? els j x hx, take_succ_of_getElem? ents j en hen]
  iintro H1 H2 %hp
  iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ a b => entFresh (GF := GF) a b)).2
  isplitl [H1]
  · iapply H1; ipureintro; exact hp
  · iapply H2; ipureintro; exact hP hp

open Iris.ProofMode in
theorem respsFresh_append (a b : List (Loc × MsgC)) :
    respsFresh (GF := GF) (a ++ b) ⊣⊢ respsFresh a ∗ respsFresh b := by
  induction a with
  | nil => simp only [List.nil_append, respsFresh]; exact emp_sep.symm
  | cons r a ih =>
    rcases r with ⟨p, c⟩
    simp only [List.cons_append, respsFresh]
    exact (BI.sep_congr .rfl ih).trans BI.sep_assoc.symm

open Iris.ProofMode in
/-- The responses' witnesses collected through `PbModelSize`'s loop, one more. -/
theorem respsFresh_snoc (P Pc : Prop) (hP : P → Pc) (rs : List (Loc × MsgC)) (j : Nat) (p : Loc) (r : MsgC)
    (h : rs[j]? = some (p, r)) :
    (⌜P⌝ -∗ respsFresh (GF := GF) (rs.take j)) ⊢ (⌜Pc⌝ -∗ msgFresh p r) -∗
      (⌜P⌝ -∗ respsFresh (GF := GF) (rs.take (j + 1))) := by
  rw [take_succ_of_getElem? rs j (p, r) h]
  iintro H1 H2 %hp
  iapply (respsFresh_append _ _).2
  isplitl [H1]
  · iapply H1; ipureintro; exact hp
  · simp only [respsFresh]
    isplitl
    · iapply H2; ipureintro; exact hP hp
    · itrivial

open Iris.ProofMode in
/-- A response's witness, out of the message's. -/
theorem respsFresh_at (rs : List (Loc × MsgC)) (j : Nat) (p : Loc) (r : MsgC) (h : rs[j]? = some (p, r))
    (fr : Bool) :
    (if fr then respsFresh (GF := GF) rs else iprop(True)) ⊢ (if fr then msgFresh p r else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
  · simp only [↓reduceIte]; exact respsFresh_lookup rs j p r h

open Iris.ProofMode in
/-- The snapshot's witness, at the pointer a message's `Snapshot` field (at `dq`) holds. -/
theorem msgSnapFresh_at (l ps : Loc) (dq : DFrac) (o : Option SnapC) (s : SnapC) (ho : o = some s) (fr : Bool) :
    (l.[raftpb.Message, go!"Snapshot"] ↦{dq} ps : IProp GF) ⊢
      (if fr then msgSnapFresh l o else iprop(True)) -∗
      l.[raftpb.Message, go!"Snapshot"] ↦{dq} ps ∗ (if fr then rsnapFresh ps s else iprop(True)) := by
  subst ho
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H _
    iframe H
  · simp only [↓reduceIte, msgSnapFresh]
    iintro H ⟨%ps', #H', #Hf⟩
    icombine H' H gives %e
    subst e
    iframe H Hf

open Iris.ProofMode in
theorem msgSnapFresh_mk (l ps : Loc) (dq : DFrac) (o : Option SnapC) (s : SnapC) (ho : o = some s)
    (P Ps : Prop) (hP : P → dq = DFrac.discard ∧ Ps) :
    (⌜dq = DFrac.discard⌝ -∗ l.[raftpb.Message, go!"Snapshot"] ↦□ ps : IProp GF) ⊢
      (⌜Ps⌝ -∗ rsnapFresh ps s) -∗ (⌜P⌝ -∗ msgSnapFresh l o) := by
  subst ho
  iintro Hp Hw %h
  obtain ⟨h1, h2⟩ := hP h
  simp only [msgSnapFresh]
  iexists ps
  isplitl [Hp]
  · iapply Hp; ipureintro; exact h1
  · iapply Hw; ipureintro; exact h2

theorem msgSnapFresh_none (l : Loc) (o : Option SnapC) (ho : o = none) :
    (⊢ msgSnapFresh (GF := GF) l o) := by
  subst ho; simp only [msgSnapFresh]; exact BI.true_intro


end carrier

end EtcdGrove
end Perennial
