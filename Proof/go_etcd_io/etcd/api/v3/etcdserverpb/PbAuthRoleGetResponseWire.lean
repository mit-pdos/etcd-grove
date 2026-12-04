/-
**The wire format of an `etcdserverpb.AuthRoleGetResponse`** (#37 S4.3 batch H, 2026-12-04: `PbLeaseLeasesResponseWire.lean` with the elements `authpb.Permission`, itself by the S4.1 recipe:
`PbDeleteRangeResponseWire.lean` without its varint, the repeated message field's elements `Permission`s):
`header` (a `ResponseHeader`), `perm` (`repeated Permission`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated Permission perm = 2;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`perm`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `AuthRoleGetResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure AuthRoleGetRespC where
  header : Option HdrC
  perm : List PermC
  uf : List w8

/-! ### A repeated `Permission` field (`permRep*`, as `DeleteRangeResponse`'s `kvRep*`) -/

/-- A repeated `Permission` field numbered `num`: one record per element, in order. -/
def permRepF (num : Nat) (ks : List PermC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (permEnc k))

/-- One element's record size. -/
def permRecSize (k : PermC) : Nat := 1 + varintSize (permSize k) + permSize k

/-- A repeated `Permission` field's size (a small field number: a one-byte tag). -/
def permRepSize (ks : List PermC) : Nat := (ks.map permRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def permRec (num : Nat) (k : PermC) : List w8 := Wire.tag num 2 ++ (varintEnc (permSize k) ++ permEnc k)

theorem encFields_permRepF (num : Nat) (ks : List PermC) :
    Wire.encFields (permRepF num ks) = ks.flatMap (permRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [permRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      permRec, permEnc_length]

theorem permRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : PermC) : (permRec num k).length = permRecSize k := by
  simp [permRec, permRecSize, Wire.tag_length_small _ _ h, permEnc_length, varintSize]
  omega

theorem flatMap_permRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List PermC) :
    (ks.flatMap (permRec num)).length = permRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, permRec_length num h, permRepSize, List.map_cons,
      List.sum_cons]

theorem permRepSize_take_succ (ks : List PermC) (j : Nat) (k : PermC) (hk : ks[j]? = some k) :
    permRepSize (ks.take (j + 1)) = permRepSize (ks.take j) + permRecSize k := by
  unfold permRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_permRec_take_succ (num : Nat) (ks : List PermC) (j : Nat) (k : PermC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (permRec num) = (ks.take j).flatMap (permRec num) ++ permRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `AuthRoleGetResponse`.** -/
def authRoleGetRespSize (c : AuthRoleGetRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + permRepSize c.perm + c.uf.length

def authRoleGetRespRecs (c : AuthRoleGetRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ permRepF 2 c.perm

/-- **The bytes protobuf-go writes for a `AuthRoleGetResponse` holding `c`.** -/
def authRoleGetRespEnc (c : AuthRoleGetRespC) : List w8 := Wire.encode (authRoleGetRespRecs c) c.uf

theorem authRoleGetRespEnc_length (c : AuthRoleGetRespC) : (authRoleGetRespEnc c).length = authRoleGetRespSize c := by
  unfold authRoleGetRespEnc authRoleGetRespRecs authRoleGetRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_permRepF,
    flatMap_permRec_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`authRoleGetRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleGetRespEnc_unfold (c : AuthRoleGetRespC) :
    authRoleGetRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.perm.flatMap (permRec 2) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold authRoleGetRespEnc authRoleGetRespRecs Wire.encode
  rw [Wire.encFields_append, h1, encFields_permRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def authRoleGetRespApplyK (c : AuthRoleGetRespC) (p : Nat × Wire.FVal) : Option AuthRoleGetRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (permDecodeInto permEmpty bs).map fun k => { c with perm := c.perm ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleGetRespFold (oc : Option AuthRoleGetRespC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleGetRespC :=
  ks.foldl (fun oc p => oc.bind (authRoleGetRespApplyK · p)) oc

/-- **`bs` decoded into a `AuthRoleGetResponse` holding `c`** (merging), or `none` where it errs. -/
def authRoleGetRespDecodeInto (c : AuthRoleGetRespC) (bs : List w8) : Option AuthRoleGetRespC :=
  (Wire.decode authRoleGetRespSchema bs).bind fun p =>
    (authRoleGetRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleGetRespEmpty : AuthRoleGetRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `AuthRoleGetResponse`.** -/
def authRoleGetRespDecodeC (bs : List w8) : Option AuthRoleGetRespC := authRoleGetRespDecodeInto authRoleGetRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleGetRespStep (c : AuthRoleGetRespC) (num wt : Nat) (bs : List w8) : Option (AuthRoleGetRespC × List w8) :=
  if Wire.known authRoleGetRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleGetRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleGetRespFold_none (ks : List (Nat × Wire.FVal)) : authRoleGetRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleGetRespFold] using ih

theorem authRoleGetRespApplyK_uf {c c' : AuthRoleGetRespC} {p : Nat × Wire.FVal} (h : authRoleGetRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold authRoleGetRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem authRoleGetRespApplyK_setuf (c : AuthRoleGetRespC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleGetRespApplyK { c with uf := u } p = (authRoleGetRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleGetRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases permDecodeInto _ _ <;> rfl
  · rfl

theorem authRoleGetRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleGetRespC) (u : List w8),
    authRoleGetRespFold (some { c with uf := u }) ks = (authRoleGetRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleGetRespFold, List.foldl_cons, Option.bind_some]
    rw [authRoleGetRespApplyK_setuf]
    cases h : authRoleGetRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleGetRespApplyK · p)) none ks = none := authRoleGetRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleGetRespFold] at this
      exact this

theorem authRoleGetRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleGetRespC),
    authRoleGetRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [authRoleGetRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [authRoleGetRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleGetRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleGetRespFold_none ks
      simp only [authRoleGetRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, authRoleGetRespApplyK_uf h1]

theorem authRoleGetRespDecodeInto_nil (c : AuthRoleGetRespC) : authRoleGetRespDecodeInto c [] = some c := by
  simp [authRoleGetRespDecodeInto, Wire.decode_nil, authRoleGetRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleGetRespDecodeInto_step (c : AuthRoleGetRespC) (bs : List w8) (hne : bs ≠ []) :
    authRoleGetRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleGetRespStep c num wt r with
          | none => none
          | some (c', r') => authRoleGetRespDecodeInto c' r' := by
  unfold authRoleGetRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleGetRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleGetRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleGetRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleGetRespFold, List.foldl_cons, ha]
            have := authRoleGetRespFold_none p.1
            simp only [authRoleGetRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleGetRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleGetRespFold, List.foldl_cons, ha]
            have hu := authRoleGetRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleGetRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleGetRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleGetRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleGetRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleGetRespUfValid (c : AuthRoleGetRespC) : Prop :=
  ufWire authRoleGetRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.perm, ufWire permSchema k.uf)

theorem permRepSize_mem_le (ks : List PermC) (k : PermC) (hk : k ∈ ks) : permRecSize k ≤ permRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [permRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem authRoleGetRespRecs_ok (c : AuthRoleGetRespC) (hs : authRoleGetRespSize c < 2 ^ 63) :
    ∀ p ∈ authRoleGetRespRecs c, Wire.RecOk authRoleGetRespSchema p := by
  intro p hp
  rcases c with ⟨h, ks, u⟩
  simp only [authRoleGetRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, authRoleGetRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [authRoleGetRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [permRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, authRoleGetRespSchema, Wire.FVal.wt], ?_⟩
    show (permEnc k).length < 2 ^ 64
    rw [permEnc_length]
    have := permRepSize_mem_le ks k hk
    simp only [authRoleGetRespSize] at hs
    unfold permRecSize at this
    omega

theorem authRoleGetRespFold_append (oc : Option AuthRoleGetRespC) (a b : List (Nat × Wire.FVal)) :
    authRoleGetRespFold oc (a ++ b) = authRoleGetRespFold (authRoleGetRespFold oc a) b := by
  simp [authRoleGetRespFold, List.foldl_append]

theorem authRoleGetRespFold_permRep (ks : List PermC) (hk : ∀ k ∈ ks, permDecodeInto permEmpty (permEnc k) = some k) :
    ∀ c : AuthRoleGetRespC, authRoleGetRespFold (some c) (permRepF 2 ks) = some { c with perm := c.perm ++ ks } := by
  induction ks with
  | nil => intro c; simp [authRoleGetRespFold, permRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with perm := c.perm ++ [k] }
    simp only [authRoleGetRespFold, permRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      authRoleGetRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `AuthRoleGetResponse`'s encoding back to it.** -/
theorem authRoleGetRespDecodeC_enc (c : AuthRoleGetRespC) (hu : authRoleGetRespUfValid c) (hs : authRoleGetRespSize c < 2 ^ 63) :
    authRoleGetRespDecodeC (authRoleGetRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [authRoleGetRespDecodeC, authRoleGetRespDecodeInto, authRoleGetRespEnc,
    Wire.decode_encode (authRoleGetRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.perm, permDecodeInto permEmpty (permEnc k) = some k := by
    intro k hk
    have := permRepSize_mem_le c.perm k hk
    simp only [authRoleGetRespSize] at hs
    unfold permRecSize at this
    exact permDecodeC_enc k (hu2 k hk) (by have := permSize_key_le k; omega)
      (by have := permSize_rangeEnd_le k; omega)
  rcases c with ⟨h, ks, u⟩
  simp only [Option.bind_some, authRoleGetRespRecs, authRoleGetRespFold_append]
  have e1 : authRoleGetRespFold (some authRoleGetRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { authRoleGetRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [authRoleGetRespFold, authRoleGetRespApplyK, authRoleGetRespEmpty, this, Wire.optF]
  rw [e1, authRoleGetRespFold_permRep ks hks]
  simp only [Option.map_some, Option.some.injEq, authRoleGetRespEmpty, List.nil_append]

theorem authRoleGetRespStep_drop {c c' : AuthRoleGetRespC} {num wt : Nat} {bs r : List w8}
    (h : authRoleGetRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleGetRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleGetRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleGetResp (num wt : Nat) :
    Wire.known authRoleGetRespSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authRoleGetRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleGetRespStep_len (c : AuthRoleGetRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    authRoleGetRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleGetRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleGetRespStep
  have : Wire.known authRoleGetRespSchema num 2 = true := (known_authRoleGetResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleGetRespStep_unknown (c : AuthRoleGetRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authRoleGetRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleGetRespStep
  have : Wire.known authRoleGetRespSchema num wt = false := by
    cases hk : Wire.known authRoleGetRespSchema num wt
    · rfl
    · exact absurd ((known_authRoleGetResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem permRepSize_append (ks : List PermC) (k : PermC) : permRepSize (ks ++ [k]) = permRepSize ks + permRecSize k := by
  simp [permRepSize]

/-- A `Permission` decoded from `m` bytes: its record at most twice them, with its tag and length (its size
at most twice its bytes, an enum's re-encoding: `permDecodeC_size`; as `WatchResponse`'s events). -/
theorem authRoleGetResp_permRec_le (k : PermC) (m : Nat) (h : permSize k ≤ 2 * m) :
    permRecSize k ≤ 2 * (varintSize m + m) + 1 := by
  have h1 := varintSize_mono (2 * m) (permSize k) h
  have h2 := varintSize_two m
  have h3 := varintSize_pos1 m
  unfold permRecSize
  omega

theorem authRoleGetRespStep_size {c c1 : AuthRoleGetRespC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleGetRespStep c num wt r = some (c1, r1)) :
    authRoleGetRespSize c1 + 2 * r1.length ≤ authRoleGetRespSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authRoleGetRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [authRoleGetRespApplyK] at h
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
            simp only [authRoleGetRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [authRoleGetRespApplyK] at h
          cases hd : permDecodeInto permEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := permDecodeInto_size (r0.take m).length (r0.take m) permEmpty k' (Nat.le_refl _) hd
            rw [hbl, permSize_empty] at h1
            have h2 := authRoleGetResp_permRec_le k' m (by omega)
            simp only [authRoleGetRespSize, permRepSize_append, List.length_drop]
            omega
  · rw [authRoleGetRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleGetRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleGetRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleGetRespC), bs.length ≤ n →
    authRoleGetRespDecodeInto c bs = some c' → authRoleGetRespSize c' ≤ authRoleGetRespSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleGetRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleGetRespDecodeInto_nil] at h
      cases h; simp
    rw [authRoleGetRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleGetRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleGetRespStep_size hst
        have hsuf := (authRoleGetRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleGetResponse` is no bigger than twice its bytes** (an element's enum: as
`WatchResponse`'s). -/
theorem authRoleGetRespDecodeC_size {bs : List w8} {c : AuthRoleGetRespC} (h : authRoleGetRespDecodeC bs = some c) :
    authRoleGetRespSize c ≤ 2 * bs.length := by
  have := authRoleGetRespDecodeInto_size bs.length bs authRoleGetRespEmpty c (Nat.le_refl _) h
  simpa [authRoleGetRespSize, authRoleGetRespEmpty, optLenSize, permRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def authRoleGetRespSubValid (c : AuthRoleGetRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.perm, ufWire permSchema k.uf)

theorem authRoleGetRespApplyK_valid {c c1 : AuthRoleGetRespC} {p : Nat × Wire.FVal} (hc : authRoleGetRespSubValid c)
    (h : authRoleGetRespApplyK c p = some c1) : authRoleGetRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold authRoleGetRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hu2⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact permDecodeC_uf hd
  · cases h; exact ⟨hu1, hu2⟩

theorem authRoleGetRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleGetRespC), authRoleGetRespSubValid c →
    authRoleGetRespFold (some c) ks = some c' → authRoleGetRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleGetRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleGetRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleGetRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleGetRespFold_none ks
      simp only [authRoleGetRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleGetRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem authRoleGetRespDecodeC_valid {bs : List w8} {c : AuthRoleGetRespC} (h : authRoleGetRespDecodeC bs = some c) :
    authRoleGetRespUfValid c := by
  unfold authRoleGetRespDecodeC authRoleGetRespDecodeInto at h
  cases hd : Wire.decode authRoleGetRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleGetRespFold (some authRoleGetRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleGetRespFold_valid p.1 authRoleGetRespEmpty c' (by simp [authRoleGetRespSubValid, authRoleGetRespEmpty]) hf
      refine ⟨?_, hv.1, hv.2⟩
      simpa [authRoleGetRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
