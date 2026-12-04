/-
**The wire format of an `etcdserverpb.MemberListResponse`** (#37 S4.3 batch H, 2026-12-04, pb37-h-s43m;
`PbMemberRemoveResponseWire.lean` renamed: `PbLeaseLeasesResponseWire.lean` with its elements `Member`s (`PbMemberWire.lean`, whose `memberRep*` the
repeated field uses), their UTF-8 condition as QuePaxa's `Decisions`' elements'):
`header` (a `ResponseHeader`), `members` (`repeated Member`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated Member members = 2;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`members`). A content
marshals iff every element does (its strings UTF-8: `memberListRespStrValid`).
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

/-- **A `MemberListResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure MemberListRespC where
  header : Option HdrC
  members : List MemberC
  uf : List w8

/-- **protobuf's size of a `MemberListResponse`.** -/
def memberListRespSize (c : MemberListRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + memberRepSize c.members + c.uf.length

def memberListRespRecs (c : MemberListRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ memberRepF 2 c.members

/-- **The bytes protobuf-go writes for a `MemberListResponse` holding `c`.** -/
def memberListRespEnc (c : MemberListRespC) : List w8 := Wire.encode (memberListRespRecs c) c.uf

theorem memberListRespEnc_length (c : MemberListRespC) : (memberListRespEnc c).length = memberListRespSize c := by
  unfold memberListRespEnc memberListRespRecs memberListRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_memberRepF,
    flatMap_memberRec_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`memberListRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem memberListRespEnc_unfold (c : MemberListRespC) :
    memberListRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.members.flatMap (memberRec 2) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold memberListRespEnc memberListRespRecs Wire.encode
  rw [Wire.encFields_append, h1, encFields_memberRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def memberListRespApplyK (c : MemberListRespC) (p : Nat × Wire.FVal) : Option MemberListRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (memberDecodeInto memberEmpty bs).map fun k => { c with members := c.members ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def memberListRespFold (oc : Option MemberListRespC) (ks : List (Nat × Wire.FVal)) : Option MemberListRespC :=
  ks.foldl (fun oc p => oc.bind (memberListRespApplyK · p)) oc

/-- **`bs` decoded into a `MemberListResponse` holding `c`** (merging), or `none` where it errs. -/
def memberListRespDecodeInto (c : MemberListRespC) (bs : List w8) : Option MemberListRespC :=
  (Wire.decode memberListRespSchema bs).bind fun p =>
    (memberListRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def memberListRespEmpty : MemberListRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `MemberListResponse`.** -/
def memberListRespDecodeC (bs : List w8) : Option MemberListRespC := memberListRespDecodeInto memberListRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def memberListRespStep (c : MemberListRespC) (num wt : Nat) (bs : List w8) : Option (MemberListRespC × List w8) :=
  if Wire.known memberListRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (memberListRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem memberListRespFold_none (ks : List (Nat × Wire.FVal)) : memberListRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [memberListRespFold] using ih

theorem memberListRespApplyK_uf {c c' : MemberListRespC} {p : Nat × Wire.FVal} (h : memberListRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold memberListRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem memberListRespApplyK_setuf (c : MemberListRespC) (u : List w8) (p : Nat × Wire.FVal) :
    memberListRespApplyK { c with uf := u } p = (memberListRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold memberListRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases memberDecodeInto _ _ <;> rfl
  · rfl

theorem memberListRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : MemberListRespC) (u : List w8),
    memberListRespFold (some { c with uf := u }) ks = (memberListRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [memberListRespFold, List.foldl_cons, Option.bind_some]
    rw [memberListRespApplyK_setuf]
    cases h : memberListRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (memberListRespApplyK · p)) none ks = none := memberListRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [memberListRespFold] at this
      exact this

theorem memberListRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberListRespC),
    memberListRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [memberListRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [memberListRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberListRespApplyK c p with
    | none =>
      rw [h1] at h
      have := memberListRespFold_none ks
      simp only [memberListRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, memberListRespApplyK_uf h1]

theorem memberListRespDecodeInto_nil (c : MemberListRespC) : memberListRespDecodeInto c [] = some c := by
  simp [memberListRespDecodeInto, Wire.decode_nil, memberListRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem memberListRespDecodeInto_step (c : MemberListRespC) (bs : List w8) (hne : bs ≠ []) :
    memberListRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match memberListRespStep c num wt r with
          | none => none
          | some (c', r') => memberListRespDecodeInto c' r' := by
  unfold memberListRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold memberListRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : memberListRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode memberListRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberListRespFold, List.foldl_cons, ha]
            have := memberListRespFold_none p.1
            simp only [memberListRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode memberListRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberListRespFold, List.foldl_cons, ha]
            have hu := memberListRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (memberListRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode memberListRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [memberListRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : memberListRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def memberListRespUfValid (c : MemberListRespC) : Prop :=
  ufWire memberListRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.members, ufWire memberSchema k.uf)

/-- **Every element's strings are valid UTF-8**: a content marshals iff they are. -/
def memberListRespStrValid (c : MemberListRespC) : Prop := ∀ k ∈ c.members, memberStrValid k

theorem memberListRespRecs_ok (c : MemberListRespC) (hs : memberListRespSize c < 2 ^ 63) :
    ∀ p ∈ memberListRespRecs c, Wire.RecOk memberListRespSchema p := by
  intro p hp
  rcases c with ⟨h, ks, u⟩
  simp only [memberListRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, memberListRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [memberListRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [memberRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberListRespSchema, Wire.FVal.wt], ?_⟩
    show (memberEnc k).length < 2 ^ 64
    rw [memberEnc_length]
    have := memberRepSize_mem_le ks k hk
    simp only [memberListRespSize] at hs
    unfold memberRecSize at this
    omega

theorem memberListRespFold_append (oc : Option MemberListRespC) (a b : List (Nat × Wire.FVal)) :
    memberListRespFold oc (a ++ b) = memberListRespFold (memberListRespFold oc a) b := by
  simp [memberListRespFold, List.foldl_append]

theorem memberListRespFold_memberRep (ks : List MemberC) (hk : ∀ k ∈ ks, memberDecodeInto memberEmpty (memberEnc k) = some k) :
    ∀ c : MemberListRespC, memberListRespFold (some c) (memberRepF 2 ks) = some { c with members := c.members ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberListRespFold, memberRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with members := c.members ++ [k] }
    simp only [memberListRespFold, memberRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberListRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `MemberListResponse`'s encoding back to it.** -/
theorem memberListRespDecodeC_enc (c : MemberListRespC) (hu : memberListRespUfValid c)
    (he : memberListRespStrValid c) (hs : memberListRespSize c < 2 ^ 63) :
    memberListRespDecodeC (memberListRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [memberListRespDecodeC, memberListRespDecodeInto, memberListRespEnc,
    Wire.decode_encode (memberListRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.members, memberDecodeInto memberEmpty (memberEnc k) = some k := by
    intro k hk
    have := memberRepSize_mem_le c.members k hk
    simp only [memberListRespSize] at hs
    unfold memberRecSize at this
    exact memberDecodeC_enc k (hu2 k hk) (he k hk) (by omega)
  rcases c with ⟨h, ks, u⟩
  simp only [Option.bind_some, memberListRespRecs, memberListRespFold_append]
  have e1 : memberListRespFold (some memberListRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { memberListRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [memberListRespFold, memberListRespApplyK, memberListRespEmpty, this, Wire.optF]
  rw [e1, memberListRespFold_memberRep ks hks]
  simp only [Option.map_some, Option.some.injEq, memberListRespEmpty, List.nil_append]

theorem memberListRespStep_drop {c c' : MemberListRespC} {num wt : Nat} {bs r : List w8}
    (h : memberListRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold memberListRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : memberListRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_memberListResp (num wt : Nat) :
    Wire.known memberListRespSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, memberListRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem memberListRespStep_len (c : MemberListRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    memberListRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (memberListRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold memberListRespStep
  have : Wire.known memberListRespSchema num 2 = true := (known_memberListResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem memberListRespStep_unknown (c : MemberListRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    memberListRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold memberListRespStep
  have : Wire.known memberListRespSchema num wt = false := by
    cases hk : Wire.known memberListRespSchema num wt
    · rfl
    · exact absurd ((known_memberListResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem memberListRespStep_size {c c1 : MemberListRespC} {num wt : Nat} {r r1 : List w8}
    (h : memberListRespStep c num wt r = some (c1, r1)) :
    memberListRespSize c1 + r1.length ≤ memberListRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [memberListRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [memberListRespApplyK] at h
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
            simp only [memberListRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [memberListRespApplyK] at h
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
            simp only [memberListRespSize, memberRepSize_append, memberRecSize, List.length_drop]
            omega
  · rw [memberListRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [memberListRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem memberListRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : MemberListRespC), bs.length ≤ n →
    memberListRespDecodeInto c bs = some c' → memberListRespSize c' ≤ memberListRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [memberListRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [memberListRespDecodeInto_nil] at h
      cases h; simp
    rw [memberListRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : memberListRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := memberListRespStep_size hst
        have hsuf := (memberListRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `MemberListResponse` is no bigger than its bytes.** -/
theorem memberListRespDecodeC_size {bs : List w8} {c : MemberListRespC} (h : memberListRespDecodeC bs = some c) :
    memberListRespSize c ≤ bs.length := by
  have := memberListRespDecodeInto_size bs.length bs memberListRespEmpty c (Nat.le_refl _) h
  simpa [memberListRespSize, memberListRespEmpty, optLenSize, memberRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def memberListRespSubValid (c : MemberListRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.members, ufWire memberSchema k.uf) ∧
    (∀ k ∈ c.members, memberStrValid k)

theorem memberListRespApplyK_valid {c c1 : MemberListRespC} {p : Nat × Wire.FVal} (hc : memberListRespSubValid c)
    (h : memberListRespApplyK c p = some c1) : memberListRespSubValid c1 := by
  obtain ⟨hu1, hu2, hu3⟩ := hc
  unfold memberListRespApplyK at h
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

theorem memberListRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberListRespC), memberListRespSubValid c →
    memberListRespFold (some c) ks = some c' → memberListRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [memberListRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [memberListRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberListRespApplyK c p with
    | none =>
      rw [h1] at h
      have := memberListRespFold_none ks
      simp only [memberListRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (memberListRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
elements' strings are UTF-8. -/
theorem memberListRespDecodeC_valid {bs : List w8} {c : MemberListRespC} (h : memberListRespDecodeC bs = some c) :
    memberListRespUfValid c ∧ memberListRespStrValid c := by
  unfold memberListRespDecodeC memberListRespDecodeInto at h
  cases hd : Wire.decode memberListRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberListRespFold (some memberListRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := memberListRespFold_valid p.1 memberListRespEmpty c' (by simp [memberListRespSubValid, memberListRespEmpty]) hf
      refine ⟨⟨?_, hv.1, hv.2.1⟩, hv.2.2⟩
      simpa [memberListRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
