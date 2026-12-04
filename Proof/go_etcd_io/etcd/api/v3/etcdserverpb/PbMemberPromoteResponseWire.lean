/-
**The wire format of an `etcdserverpb.MemberPromoteResponse`** (#37 S4.3 batch H, 2026-12-04, pb37-h-s43m;
`PbMemberRemoveResponseWire.lean` renamed: `PbLeaseLeasesResponseWire.lean` with its elements `Member`s (`PbMemberWire.lean`, whose `memberRep*` the
repeated field uses), their UTF-8 condition as QuePaxa's `Decisions`' elements'):
`header` (a `ResponseHeader`), `members` (`repeated Member`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated Member members = 2;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`members`). A content
marshals iff every element does (its strings UTF-8: `memberPromoteRespStrValid`).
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

/-- **A `MemberPromoteResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure MemberPromoteRespC where
  header : Option HdrC
  members : List MemberC
  uf : List w8

/-- **protobuf's size of a `MemberPromoteResponse`.** -/
def memberPromoteRespSize (c : MemberPromoteRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + memberRepSize c.members + c.uf.length

def memberPromoteRespRecs (c : MemberPromoteRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ memberRepF 2 c.members

/-- **The bytes protobuf-go writes for a `MemberPromoteResponse` holding `c`.** -/
def memberPromoteRespEnc (c : MemberPromoteRespC) : List w8 := Wire.encode (memberPromoteRespRecs c) c.uf

theorem memberPromoteRespEnc_length (c : MemberPromoteRespC) : (memberPromoteRespEnc c).length = memberPromoteRespSize c := by
  unfold memberPromoteRespEnc memberPromoteRespRecs memberPromoteRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_memberRepF,
    flatMap_memberRec_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`memberPromoteRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem memberPromoteRespEnc_unfold (c : MemberPromoteRespC) :
    memberPromoteRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.members.flatMap (memberRec 2) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold memberPromoteRespEnc memberPromoteRespRecs Wire.encode
  rw [Wire.encFields_append, h1, encFields_memberRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def memberPromoteRespApplyK (c : MemberPromoteRespC) (p : Nat × Wire.FVal) : Option MemberPromoteRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (memberDecodeInto memberEmpty bs).map fun k => { c with members := c.members ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def memberPromoteRespFold (oc : Option MemberPromoteRespC) (ks : List (Nat × Wire.FVal)) : Option MemberPromoteRespC :=
  ks.foldl (fun oc p => oc.bind (memberPromoteRespApplyK · p)) oc

/-- **`bs` decoded into a `MemberPromoteResponse` holding `c`** (merging), or `none` where it errs. -/
def memberPromoteRespDecodeInto (c : MemberPromoteRespC) (bs : List w8) : Option MemberPromoteRespC :=
  (Wire.decode memberPromoteRespSchema bs).bind fun p =>
    (memberPromoteRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def memberPromoteRespEmpty : MemberPromoteRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `MemberPromoteResponse`.** -/
def memberPromoteRespDecodeC (bs : List w8) : Option MemberPromoteRespC := memberPromoteRespDecodeInto memberPromoteRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def memberPromoteRespStep (c : MemberPromoteRespC) (num wt : Nat) (bs : List w8) : Option (MemberPromoteRespC × List w8) :=
  if Wire.known memberPromoteRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (memberPromoteRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem memberPromoteRespFold_none (ks : List (Nat × Wire.FVal)) : memberPromoteRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [memberPromoteRespFold] using ih

theorem memberPromoteRespApplyK_uf {c c' : MemberPromoteRespC} {p : Nat × Wire.FVal} (h : memberPromoteRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold memberPromoteRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem memberPromoteRespApplyK_setuf (c : MemberPromoteRespC) (u : List w8) (p : Nat × Wire.FVal) :
    memberPromoteRespApplyK { c with uf := u } p = (memberPromoteRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold memberPromoteRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases memberDecodeInto _ _ <;> rfl
  · rfl

theorem memberPromoteRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : MemberPromoteRespC) (u : List w8),
    memberPromoteRespFold (some { c with uf := u }) ks = (memberPromoteRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [memberPromoteRespFold, List.foldl_cons, Option.bind_some]
    rw [memberPromoteRespApplyK_setuf]
    cases h : memberPromoteRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (memberPromoteRespApplyK · p)) none ks = none := memberPromoteRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [memberPromoteRespFold] at this
      exact this

theorem memberPromoteRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberPromoteRespC),
    memberPromoteRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [memberPromoteRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [memberPromoteRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberPromoteRespApplyK c p with
    | none =>
      rw [h1] at h
      have := memberPromoteRespFold_none ks
      simp only [memberPromoteRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, memberPromoteRespApplyK_uf h1]

theorem memberPromoteRespDecodeInto_nil (c : MemberPromoteRespC) : memberPromoteRespDecodeInto c [] = some c := by
  simp [memberPromoteRespDecodeInto, Wire.decode_nil, memberPromoteRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem memberPromoteRespDecodeInto_step (c : MemberPromoteRespC) (bs : List w8) (hne : bs ≠ []) :
    memberPromoteRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match memberPromoteRespStep c num wt r with
          | none => none
          | some (c', r') => memberPromoteRespDecodeInto c' r' := by
  unfold memberPromoteRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold memberPromoteRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : memberPromoteRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode memberPromoteRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberPromoteRespFold, List.foldl_cons, ha]
            have := memberPromoteRespFold_none p.1
            simp only [memberPromoteRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode memberPromoteRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberPromoteRespFold, List.foldl_cons, ha]
            have hu := memberPromoteRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (memberPromoteRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode memberPromoteRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [memberPromoteRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : memberPromoteRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def memberPromoteRespUfValid (c : MemberPromoteRespC) : Prop :=
  ufWire memberPromoteRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.members, ufWire memberSchema k.uf)

/-- **Every element's strings are valid UTF-8**: a content marshals iff they are. -/
def memberPromoteRespStrValid (c : MemberPromoteRespC) : Prop := ∀ k ∈ c.members, memberStrValid k

theorem memberPromoteRespRecs_ok (c : MemberPromoteRespC) (hs : memberPromoteRespSize c < 2 ^ 63) :
    ∀ p ∈ memberPromoteRespRecs c, Wire.RecOk memberPromoteRespSchema p := by
  intro p hp
  rcases c with ⟨h, ks, u⟩
  simp only [memberPromoteRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, memberPromoteRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [memberPromoteRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [memberRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberPromoteRespSchema, Wire.FVal.wt], ?_⟩
    show (memberEnc k).length < 2 ^ 64
    rw [memberEnc_length]
    have := memberRepSize_mem_le ks k hk
    simp only [memberPromoteRespSize] at hs
    unfold memberRecSize at this
    omega

theorem memberPromoteRespFold_append (oc : Option MemberPromoteRespC) (a b : List (Nat × Wire.FVal)) :
    memberPromoteRespFold oc (a ++ b) = memberPromoteRespFold (memberPromoteRespFold oc a) b := by
  simp [memberPromoteRespFold, List.foldl_append]

theorem memberPromoteRespFold_memberRep (ks : List MemberC) (hk : ∀ k ∈ ks, memberDecodeInto memberEmpty (memberEnc k) = some k) :
    ∀ c : MemberPromoteRespC, memberPromoteRespFold (some c) (memberRepF 2 ks) = some { c with members := c.members ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberPromoteRespFold, memberRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with members := c.members ++ [k] }
    simp only [memberPromoteRespFold, memberRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberPromoteRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `MemberPromoteResponse`'s encoding back to it.** -/
theorem memberPromoteRespDecodeC_enc (c : MemberPromoteRespC) (hu : memberPromoteRespUfValid c)
    (he : memberPromoteRespStrValid c) (hs : memberPromoteRespSize c < 2 ^ 63) :
    memberPromoteRespDecodeC (memberPromoteRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [memberPromoteRespDecodeC, memberPromoteRespDecodeInto, memberPromoteRespEnc,
    Wire.decode_encode (memberPromoteRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.members, memberDecodeInto memberEmpty (memberEnc k) = some k := by
    intro k hk
    have := memberRepSize_mem_le c.members k hk
    simp only [memberPromoteRespSize] at hs
    unfold memberRecSize at this
    exact memberDecodeC_enc k (hu2 k hk) (he k hk) (by omega)
  rcases c with ⟨h, ks, u⟩
  simp only [Option.bind_some, memberPromoteRespRecs, memberPromoteRespFold_append]
  have e1 : memberPromoteRespFold (some memberPromoteRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { memberPromoteRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [memberPromoteRespFold, memberPromoteRespApplyK, memberPromoteRespEmpty, this, Wire.optF]
  rw [e1, memberPromoteRespFold_memberRep ks hks]
  simp only [Option.map_some, Option.some.injEq, memberPromoteRespEmpty, List.nil_append]

theorem memberPromoteRespStep_drop {c c' : MemberPromoteRespC} {num wt : Nat} {bs r : List w8}
    (h : memberPromoteRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold memberPromoteRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : memberPromoteRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_memberPromoteResp (num wt : Nat) :
    Wire.known memberPromoteRespSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, memberPromoteRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem memberPromoteRespStep_len (c : MemberPromoteRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    memberPromoteRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (memberPromoteRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold memberPromoteRespStep
  have : Wire.known memberPromoteRespSchema num 2 = true := (known_memberPromoteResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem memberPromoteRespStep_unknown (c : MemberPromoteRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    memberPromoteRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold memberPromoteRespStep
  have : Wire.known memberPromoteRespSchema num wt = false := by
    cases hk : Wire.known memberPromoteRespSchema num wt
    · rfl
    · exact absurd ((known_memberPromoteResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem memberPromoteRespStep_size {c c1 : MemberPromoteRespC} {num wt : Nat} {r r1 : List w8}
    (h : memberPromoteRespStep c num wt r = some (c1, r1)) :
    memberPromoteRespSize c1 + r1.length ≤ memberPromoteRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [memberPromoteRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [memberPromoteRespApplyK] at h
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
            simp only [memberPromoteRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [memberPromoteRespApplyK] at h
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
            simp only [memberPromoteRespSize, memberRepSize_append, memberRecSize, List.length_drop]
            omega
  · rw [memberPromoteRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [memberPromoteRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem memberPromoteRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : MemberPromoteRespC), bs.length ≤ n →
    memberPromoteRespDecodeInto c bs = some c' → memberPromoteRespSize c' ≤ memberPromoteRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [memberPromoteRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [memberPromoteRespDecodeInto_nil] at h
      cases h; simp
    rw [memberPromoteRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : memberPromoteRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := memberPromoteRespStep_size hst
        have hsuf := (memberPromoteRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `MemberPromoteResponse` is no bigger than its bytes.** -/
theorem memberPromoteRespDecodeC_size {bs : List w8} {c : MemberPromoteRespC} (h : memberPromoteRespDecodeC bs = some c) :
    memberPromoteRespSize c ≤ bs.length := by
  have := memberPromoteRespDecodeInto_size bs.length bs memberPromoteRespEmpty c (Nat.le_refl _) h
  simpa [memberPromoteRespSize, memberPromoteRespEmpty, optLenSize, memberRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def memberPromoteRespSubValid (c : MemberPromoteRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.members, ufWire memberSchema k.uf) ∧
    (∀ k ∈ c.members, memberStrValid k)

theorem memberPromoteRespApplyK_valid {c c1 : MemberPromoteRespC} {p : Nat × Wire.FVal} (hc : memberPromoteRespSubValid c)
    (h : memberPromoteRespApplyK c p = some c1) : memberPromoteRespSubValid c1 := by
  obtain ⟨hu1, hu2, hu3⟩ := hc
  unfold memberPromoteRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hu2, hu3⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, ?_, ?_⟩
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
  · cases h; exact ⟨hu1, hu2, hu3⟩

theorem memberPromoteRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberPromoteRespC), memberPromoteRespSubValid c →
    memberPromoteRespFold (some c) ks = some c' → memberPromoteRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [memberPromoteRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [memberPromoteRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberPromoteRespApplyK c p with
    | none =>
      rw [h1] at h
      have := memberPromoteRespFold_none ks
      simp only [memberPromoteRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (memberPromoteRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
elements' strings are UTF-8. -/
theorem memberPromoteRespDecodeC_valid {bs : List w8} {c : MemberPromoteRespC} (h : memberPromoteRespDecodeC bs = some c) :
    memberPromoteRespUfValid c ∧ memberPromoteRespStrValid c := by
  unfold memberPromoteRespDecodeC memberPromoteRespDecodeInto at h
  cases hd : Wire.decode memberPromoteRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberPromoteRespFold (some memberPromoteRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := memberPromoteRespFold_valid p.1 memberPromoteRespEmpty c' (by simp [memberPromoteRespSubValid, memberPromoteRespEmpty]) hf
      refine ⟨⟨?_, hv.1, hv.2.1⟩, hv.2.2⟩
      simpa [memberPromoteRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
