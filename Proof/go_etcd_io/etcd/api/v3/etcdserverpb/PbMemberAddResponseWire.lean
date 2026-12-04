/-
**The wire format of an `etcdserverpb.MemberAddResponse`** (#37 S4.3 batch H, 2026-12-04, pb37-h-s43m;
`PbMemberRemoveResponseWire.lean` with a singular `Member` (field 2) handled as its `Header` is, decoded into
(merged: `memberDecodeInto (c.member.getD memberEmpty)`), the repeated field moved to 3):
`header` (a `ResponseHeader`), `member` (a `Member`), `members` (`repeated Member`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  Member member = 2;  repeated Member members = 3;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`members`). A content
marshals iff every element does (its strings UTF-8: `memberAddRespStrValid`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `MemberAddResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure MemberAddRespC where
  header : Option HdrC
  member : Option MemberC
  members : List MemberC
  uf : List w8

/-- **protobuf's size of a `MemberAddResponse`.** -/
def memberAddRespSize (c : MemberAddRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + optLenSize (c.member.map memberSize) + memberRepSize c.members + c.uf.length

def memberAddRespRecs (c : MemberAddRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ Wire.optF 2 (fun m => .len (memberEnc m)) c.member ++
    memberRepF 3 c.members

/-- **The bytes protobuf-go writes for a `MemberAddResponse` holding `c`.** -/
def memberAddRespEnc (c : MemberAddRespC) : List w8 := Wire.encode (memberAddRespRecs c) c.uf

theorem memberAddRespEnc_length (c : MemberAddRespC) : (memberAddRespEnc c).length = memberAddRespSize c := by
  unfold memberAddRespEnc memberAddRespRecs memberAddRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_memberRepF,
    flatMap_memberRec_length 3 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  have hm : (Wire.encFields (Wire.optF 2 (fun m => .len (memberEnc m)) c.member)).length =
      optLenSize (c.member.map memberSize) := by
    cases c.member <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, memberEnc_length, varintSize] <;> omega
  rw [hh, hm]

/-- **`memberAddRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem memberAddRespEnc_unfold (c : MemberAddRespC) :
    memberAddRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (match c.member with
        | none => [] | some m => Wire.tag 2 2 ++ (varintEnc (memberSize m) ++ memberEnc m)) ++
      c.members.flatMap (memberRec 3) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (Wire.optF 2 (fun m => .len (memberEnc m)) c.member) =
      (match c.member with
        | none => [] | some m => Wire.tag 2 2 ++ (varintEnc (memberSize m) ++ memberEnc m)) := by
    cases c.member <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, memberEnc_length]
  unfold memberAddRespEnc memberAddRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h1, h2, encFields_memberRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def memberAddRespApplyK (c : MemberAddRespC) (p : Nat × Wire.FVal) : Option MemberAddRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (memberDecodeInto (c.member.getD memberEmpty) bs).map fun m => { c with member := some m }
  | (3, .len bs) => (memberDecodeInto memberEmpty bs).map fun k => { c with members := c.members ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def memberAddRespFold (oc : Option MemberAddRespC) (ks : List (Nat × Wire.FVal)) : Option MemberAddRespC :=
  ks.foldl (fun oc p => oc.bind (memberAddRespApplyK · p)) oc

/-- **`bs` decoded into a `MemberAddResponse` holding `c`** (merging), or `none` where it errs. -/
def memberAddRespDecodeInto (c : MemberAddRespC) (bs : List w8) : Option MemberAddRespC :=
  (Wire.decode memberAddRespSchema bs).bind fun p =>
    (memberAddRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def memberAddRespEmpty : MemberAddRespC := ⟨none, none, [], []⟩

/-- **`proto.Unmarshal` into a `MemberAddResponse`.** -/
def memberAddRespDecodeC (bs : List w8) : Option MemberAddRespC := memberAddRespDecodeInto memberAddRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def memberAddRespStep (c : MemberAddRespC) (num wt : Nat) (bs : List w8) : Option (MemberAddRespC × List w8) :=
  if Wire.known memberAddRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (memberAddRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem memberAddRespFold_none (ks : List (Nat × Wire.FVal)) : memberAddRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [memberAddRespFold] using ih

theorem memberAddRespApplyK_uf {c c' : MemberAddRespC} {p : Nat × Wire.FVal} (h : memberAddRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold memberAddRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem memberAddRespApplyK_setuf (c : MemberAddRespC) (u : List w8) (p : Nat × Wire.FVal) :
    memberAddRespApplyK { c with uf := u } p = (memberAddRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold memberAddRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases memberDecodeInto _ _ <;> rfl
  · cases memberDecodeInto _ _ <;> rfl
  · rfl

theorem memberAddRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : MemberAddRespC) (u : List w8),
    memberAddRespFold (some { c with uf := u }) ks = (memberAddRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [memberAddRespFold, List.foldl_cons, Option.bind_some]
    rw [memberAddRespApplyK_setuf]
    cases h : memberAddRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (memberAddRespApplyK · p)) none ks = none := memberAddRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [memberAddRespFold] at this
      exact this

theorem memberAddRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberAddRespC),
    memberAddRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [memberAddRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [memberAddRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberAddRespApplyK c p with
    | none =>
      rw [h1] at h
      have := memberAddRespFold_none ks
      simp only [memberAddRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, memberAddRespApplyK_uf h1]

theorem memberAddRespDecodeInto_nil (c : MemberAddRespC) : memberAddRespDecodeInto c [] = some c := by
  simp [memberAddRespDecodeInto, Wire.decode_nil, memberAddRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem memberAddRespDecodeInto_step (c : MemberAddRespC) (bs : List w8) (hne : bs ≠ []) :
    memberAddRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match memberAddRespStep c num wt r with
          | none => none
          | some (c', r') => memberAddRespDecodeInto c' r' := by
  unfold memberAddRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold memberAddRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : memberAddRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode memberAddRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberAddRespFold, List.foldl_cons, ha]
            have := memberAddRespFold_none p.1
            simp only [memberAddRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode memberAddRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberAddRespFold, List.foldl_cons, ha]
            have hu := memberAddRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (memberAddRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode memberAddRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [memberAddRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : memberAddRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def memberAddRespUfValid (c : MemberAddRespC) : Prop :=
  ufWire memberAddRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ m, c.member = some m → ufWire memberSchema m.uf) ∧ (∀ k ∈ c.members, ufWire memberSchema k.uf)

/-- **The `member`'s and every element's strings are valid UTF-8**: a content marshals iff they are. -/
def memberAddRespStrValid (c : MemberAddRespC) : Prop :=
  (∀ m, c.member = some m → memberStrValid m) ∧ ∀ k ∈ c.members, memberStrValid k

theorem memberAddRespRecs_ok (c : MemberAddRespC) (hs : memberAddRespSize c < 2 ^ 63) :
    ∀ p ∈ memberAddRespRecs c, Wire.RecOk memberAddRespSchema p := by
  intro p hp
  rcases c with ⟨h, om, ks, u⟩
  simp only [memberAddRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, memberAddRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [memberAddRespSize, Option.map_some, optLenSize] at hs
      omega
  · cases om with
    | none => simp at hp
    | some m =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, memberAddRespSchema, Wire.FVal.wt], ?_⟩
      show (memberEnc m).length < 2 ^ 64
      rw [memberEnc_length]
      simp only [memberAddRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [memberRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberAddRespSchema, Wire.FVal.wt], ?_⟩
    show (memberEnc k).length < 2 ^ 64
    rw [memberEnc_length]
    have := memberRepSize_mem_le ks k hk
    simp only [memberAddRespSize] at hs
    unfold memberRecSize at this
    omega

theorem memberAddRespFold_append (oc : Option MemberAddRespC) (a b : List (Nat × Wire.FVal)) :
    memberAddRespFold oc (a ++ b) = memberAddRespFold (memberAddRespFold oc a) b := by
  simp [memberAddRespFold, List.foldl_append]

theorem memberAddRespFold_memberRep (ks : List MemberC) (hk : ∀ k ∈ ks, memberDecodeInto memberEmpty (memberEnc k) = some k) :
    ∀ c : MemberAddRespC, memberAddRespFold (some c) (memberRepF 3 ks) = some { c with members := c.members ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberAddRespFold, memberRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with members := c.members ++ [k] }
    simp only [memberAddRespFold, memberRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberAddRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `MemberAddResponse`'s encoding back to it.** -/
theorem memberAddRespDecodeC_enc (c : MemberAddRespC) (hu : memberAddRespUfValid c)
    (he : memberAddRespStrValid c) (hs : memberAddRespSize c < 2 ^ 63) :
    memberAddRespDecodeC (memberAddRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hum, hu2⟩ := hu
  obtain ⟨hem, he⟩ := he
  rw [memberAddRespDecodeC, memberAddRespDecodeInto, memberAddRespEnc,
    Wire.decode_encode (memberAddRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.members, memberDecodeInto memberEmpty (memberEnc k) = some k := by
    intro k hk
    have := memberRepSize_mem_le c.members k hk
    simp only [memberAddRespSize] at hs
    unfold memberRecSize at this
    exact memberDecodeC_enc k (hu2 k hk) (he k hk) (by omega)
  have hmb : ∀ m, c.member = some m → memberSize m < 2 ^ 63 := by
    intro m hm
    simp only [memberAddRespSize, hm, Option.map_some, optLenSize] at hs
    omega
  rcases c with ⟨h, om, ks, u⟩
  simp only [Option.bind_some, memberAddRespRecs, memberAddRespFold_append]
  have e1 : memberAddRespFold (some memberAddRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { memberAddRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [memberAddRespFold, memberAddRespApplyK, memberAddRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : MemberAddRespC, c0.member = none →
      memberAddRespFold (some c0) (Wire.optF 2 (fun m => .len (memberEnc m)) om) = some { c0 with member := om } := by
    intro c0 h0
    cases om with
    | none =>
      rcases c0 with ⟨_, _, _, _⟩
      simp only at h0
      subst h0
      rfl
    | some m =>
      have := memberDecodeC_enc m (hum m rfl) (hem m rfl) (hmb m rfl)
      simp only [memberDecodeC] at this
      simp [memberAddRespFold, memberAddRespApplyK, h0, this, Wire.optF]
  rw [e1, e2 _ rfl, memberAddRespFold_memberRep ks hks]
  simp only [Option.map_some, Option.some.injEq, memberAddRespEmpty, List.nil_append]

theorem memberAddRespStep_drop {c c' : MemberAddRespC} {num wt : Nat} {bs r : List w8}
    (h : memberAddRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold memberAddRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : memberAddRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_memberAddResp (num wt : Nat) :
    Wire.known memberAddRespSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2 := by
  simp only [Wire.known, memberAddRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem memberAddRespStep_len (c : MemberAddRespC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    memberAddRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (memberAddRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold memberAddRespStep
  have : Wire.known memberAddRespSchema num 2 = true := (known_memberAddResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem memberAddRespStep_unknown (c : MemberAddRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2)) :
    memberAddRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold memberAddRespStep
  have : Wire.known memberAddRespSchema num wt = false := by
    cases hk : Wire.known memberAddRespSchema num wt
    · rfl
    · exact absurd ((known_memberAddResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem memberAddRespStep_size {c c1 : MemberAddRespC} {num wt : Nat} {r r1 : List w8}
    (h : memberAddRespStep c num wt r = some (c1, r1)) :
    memberAddRespSize c1 + r1.length ≤ memberAddRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [memberAddRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl
        · simp only [memberAddRespApplyK] at h
          cases hd : hdrDecodeInto (c.header.getD hdrEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some h' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hdrDecodeInto_size' hd
            rw [hbl] at h1
            have hE : hdrSize hdrEmpty = 0 := by simp [hdrSize, hdrEmpty, varSize]
            have h1' : hdrSize h' ≤ (c.header.map hdrSize).getD 0 + m := by
              cases hh : c.header with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            simp only [memberAddRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [memberAddRespApplyK] at h
          cases hd : memberDecodeInto (c.member.getD memberEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some h' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := memberDecodeInto_size' hd
            rw [hbl] at h1
            have hE := memberSize_empty
            have h1' : memberSize h' ≤ (c.member.map memberSize).getD 0 + m := by
              cases hh : c.member with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            simp only [memberAddRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [memberAddRespApplyK] at h
          cases hd : memberDecodeInto memberEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := memberDecodeInto_size (r0.take m).length (r0.take m) memberEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : memberSize memberEmpty = 0 := by simp [memberSize, memberEmpty, varSize, EtcdPb.lenSize, bytesRepSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (memberSize k') (by omega)
            simp only [memberAddRespSize, memberRepSize_append, memberRecSize, List.length_drop]
            omega
  · rw [memberAddRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [memberAddRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem memberAddRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : MemberAddRespC), bs.length ≤ n →
    memberAddRespDecodeInto c bs = some c' → memberAddRespSize c' ≤ memberAddRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [memberAddRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [memberAddRespDecodeInto_nil] at h
      cases h; simp
    rw [memberAddRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : memberAddRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := memberAddRespStep_size hst
        have hsuf := (memberAddRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `MemberAddResponse` is no bigger than its bytes.** -/
theorem memberAddRespDecodeC_size {bs : List w8} {c : MemberAddRespC} (h : memberAddRespDecodeC bs = some c) :
    memberAddRespSize c ≤ bs.length := by
  have := memberAddRespDecodeInto_size bs.length bs memberAddRespEmpty c (Nat.le_refl _) h
  simpa [memberAddRespSize, memberAddRespEmpty, optLenSize, memberRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def memberAddRespSubValid (c : MemberAddRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ m, c.member = some m → ufWire memberSchema m.uf ∧ memberStrValid m) ∧
    (∀ k ∈ c.members, ufWire memberSchema k.uf) ∧ (∀ k ∈ c.members, memberStrValid k)

theorem memberAddRespApplyK_valid {c c1 : MemberAddRespC} {p : Nat × Wire.FVal} (hc : memberAddRespSubValid c)
    (h : memberAddRespApplyK c p = some c1) : memberAddRespSubValid c1 := by
  obtain ⟨hu1, hum, hu2, hu3⟩ := hc
  unfold memberAddRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hum, hu2, hu3⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · simp at h
    obtain ⟨m', hd, rfl⟩ := h
    refine ⟨hu1, ?_, hu2, hu3⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    cases hh : c.member with
    | none =>
      rw [hh] at hd
      exact ⟨memberDecodeInto_uf .nil hd, memberDecodeInto_valid memberStrValid_empty hd⟩
    | some m0 =>
      rw [hh] at hd
      exact ⟨memberDecodeInto_uf (hum m0 hh).1 hd, memberDecodeInto_valid (hum m0 hh).2 hd⟩
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, hum, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hu2 x hx
      · exact (memberDecodeC_valid hd).1
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hu3 x hx
      · exact (memberDecodeC_valid hd).2
  · cases h; exact ⟨hu1, hum, hu2, hu3⟩

theorem memberAddRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberAddRespC), memberAddRespSubValid c →
    memberAddRespFold (some c) ks = some c' → memberAddRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [memberAddRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [memberAddRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberAddRespApplyK c p with
    | none =>
      rw [h1] at h
      have := memberAddRespFold_none ks
      simp only [memberAddRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (memberAddRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
elements' strings are UTF-8. -/
theorem memberAddRespDecodeC_valid {bs : List w8} {c : MemberAddRespC} (h : memberAddRespDecodeC bs = some c) :
    memberAddRespUfValid c ∧ memberAddRespStrValid c := by
  unfold memberAddRespDecodeC memberAddRespDecodeInto at h
  cases hd : Wire.decode memberAddRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberAddRespFold (some memberAddRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := memberAddRespFold_valid p.1 memberAddRespEmpty c' (by simp [memberAddRespSubValid, memberAddRespEmpty]) hf
      refine ⟨⟨?_, hv.1, fun m hm => (hv.2.1 m hm).1, hv.2.2.1⟩, fun m hm => (hv.2.1 m hm).2, hv.2.2.2⟩
      simpa [memberAddRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
