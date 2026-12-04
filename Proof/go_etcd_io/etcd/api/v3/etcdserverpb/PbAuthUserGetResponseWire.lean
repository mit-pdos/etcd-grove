/-
**The wire format of an `etcdserverpb.AuthUserGetResponse`** (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe:
`PbAuthenticateResponseWire.lean`'s header, its `string` a `repeated string` as QuePaxa's `DecideRequest`'s
(`PbLeaseTimeToLiveResponseWire.lean`'s `bytesRep*`, each element checked UTF-8)): `header` (a
`ResponseHeader`), `roles` (a `repeated string`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated string roles = 2;`

A repeated `string` field is written element by element, in order, each as its own record (its tag, its
length, its bytes), an empty element included; protobuf-go checks each element is valid UTF-8 on both sides
(the encoder appends it and then fails; the decoder fails: `authUserGetRespApplyK`'s `none`), else the
decoder appends it. So a content marshals iff every element is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the
round trip
`authUserGetRespDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **A `AuthUserGetResponse`'s wire content**: the sub-message's presence and content, the
elements' bytes in order, and the unknown fields' bytes. -/
structure AuthUserGetRespC where
  header : Option HdrC
  roles : List (List w8)
  uf : List w8

/-- **protobuf's size of a `AuthUserGetResponse`.** -/
def authUserGetRespSize (c : AuthUserGetRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + bytesRepSize c.roles + c.uf.length

def authUserGetRespRecs (c : AuthUserGetRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ bytesRepF 2 c.roles

/-- **The bytes protobuf-go writes for a `AuthUserGetResponse` holding `c`** (its elements valid UTF-8). -/
def authUserGetRespEnc (c : AuthUserGetRespC) : List w8 := Wire.encode (authUserGetRespRecs c) c.uf

theorem authUserGetRespEnc_length (c : AuthUserGetRespC) : (authUserGetRespEnc c).length = authUserGetRespSize c := by
  unfold authUserGetRespEnc authUserGetRespRecs authUserGetRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`authUserGetRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserGetRespEnc_unfold (c : AuthUserGetRespC) :
    authUserGetRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.roles.flatMap (bytesRec 2) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold authUserGetRespEnc authUserGetRespRecs Wire.encode
  rw [Wire.encFields_append, h1, encFields_bytesRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; the element appended if valid
UTF-8), or `none` where the sub-message's bytes do not decode or the element is not UTF-8. -/
def authUserGetRespApplyK (c : AuthUserGetRespC) (p : Nat × Wire.FVal) : Option AuthUserGetRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => if utf8Valid bs then some { c with roles := c.roles ++ [bs] } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserGetRespFold (oc : Option AuthUserGetRespC) (ks : List (Nat × Wire.FVal)) : Option AuthUserGetRespC :=
  ks.foldl (fun oc p => oc.bind (authUserGetRespApplyK · p)) oc

/-- **`bs` decoded into a `AuthUserGetResponse` holding `c`** (merging), or `none` where it errs. -/
def authUserGetRespDecodeInto (c : AuthUserGetRespC) (bs : List w8) : Option AuthUserGetRespC :=
  (Wire.decode authUserGetRespSchema bs).bind fun p =>
    (authUserGetRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserGetRespEmpty : AuthUserGetRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `AuthUserGetResponse`.** -/
def authUserGetRespDecodeC (bs : List w8) : Option AuthUserGetRespC := authUserGetRespDecodeInto authUserGetRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserGetRespStep (c : AuthUserGetRespC) (num wt : Nat) (bs : List w8) : Option (AuthUserGetRespC × List w8) :=
  if Wire.known authUserGetRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserGetRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserGetRespFold_none (ks : List (Nat × Wire.FVal)) : authUserGetRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserGetRespFold] using ih

theorem authUserGetRespApplyK_uf {c c' : AuthUserGetRespC} {p : Nat × Wire.FVal}
    (h : authUserGetRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserGetRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authUserGetRespApplyK_setuf (c : AuthUserGetRespC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserGetRespApplyK { c with uf := u } p =
      (authUserGetRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserGetRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · split <;> rfl
  · rfl

theorem authUserGetRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserGetRespC) (u : List w8),
    authUserGetRespFold (some { c with uf := u }) ks =
      (authUserGetRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserGetRespFold, List.foldl_cons, Option.bind_some]
    rw [authUserGetRespApplyK_setuf]
    cases h : authUserGetRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserGetRespApplyK · p)) none ks = none :=
        authUserGetRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserGetRespFold] at this
      exact this

theorem authUserGetRespDecodeInto_nil (c : AuthUserGetRespC) : authUserGetRespDecodeInto c [] = some c := by
  simp [authUserGetRespDecodeInto, Wire.decode_nil, authUserGetRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserGetRespDecodeInto_step (c : AuthUserGetRespC) (bs : List w8) (hne : bs ≠ []) :
    authUserGetRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserGetRespStep c num wt r with
          | none => none
          | some (c', r') => authUserGetRespDecodeInto c' r' := by
  unfold authUserGetRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserGetRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserGetRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserGetRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserGetRespFold, List.foldl_cons, ha]
            have := authUserGetRespFold_none p.1
            simp only [authUserGetRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserGetRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserGetRespFold, List.foldl_cons, ha]
            have hu := authUserGetRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserGetRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserGetRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserGetRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserGetRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserGetRespUfValid (c : AuthUserGetRespC) : Prop :=
  ufWire authUserGetRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem authUserGetRespRecs_ok (c : AuthUserGetRespC) (hs : authUserGetRespSize c < 2 ^ 63) :
    ∀ p ∈ authUserGetRespRecs c, Wire.RecOk authUserGetRespSchema p := by
  intro p hp
  rcases c with ⟨h, e, u⟩
  simp only [authUserGetRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, authUserGetRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [authUserGetRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, authUserGetRespSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le e k hk
    simp only [authUserGetRespSize] at hs
    unfold bytesRecSize at this
    omega

theorem authUserGetRespFold_append (oc : Option AuthUserGetRespC) (a b : List (Nat × Wire.FVal)) :
    authUserGetRespFold oc (a ++ b) = authUserGetRespFold (authUserGetRespFold oc a) b := by
  simp [authUserGetRespFold, List.foldl_append]

/-- The elements' records, each valid UTF-8, appended in order. -/
theorem authUserGetRespFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : AuthUserGetRespC,
      authUserGetRespFold (some c) (bytesRepF 2 ks) = some { c with roles := c.roles ++ ks } := by
  induction ks with
  | nil => intro c; simp [authUserGetRespFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with roles := c.roles ++ [k] }
    simp only [authUserGetRespFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      authUserGetRespApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `AuthUserGetResponse`'s encoding back to it**, its elements valid UTF-8. -/
theorem authUserGetRespDecodeC_enc (c : AuthUserGetRespC) (hu : authUserGetRespUfValid c)
    (he : ∀ s ∈ c.roles, utf8Valid s = true) (hs : authUserGetRespSize c < 2 ^ 63) :
    authUserGetRespDecodeC (authUserGetRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [authUserGetRespDecodeC, authUserGetRespDecodeInto, authUserGetRespEnc,
    Wire.decode_encode (authUserGetRespRecs_ok c hs) hu0]
  rcases c with ⟨h, e, u⟩
  simp only at he
  simp only [Option.bind_some, authUserGetRespRecs, authUserGetRespFold_append]
  have e1 : authUserGetRespFold (some authUserGetRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { authUserGetRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [authUserGetRespFold, authUserGetRespApplyK, authUserGetRespEmpty, this, Wire.optF]
  rw [e1, authUserGetRespFold_bytesRep e he]
  simp [authUserGetRespEmpty]

theorem authUserGetRespStep_drop {c c' : AuthUserGetRespC} {num wt : Nat} {bs r : List w8}
    (h : authUserGetRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserGetRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserGetRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUserGetResp (num wt : Nat) :
    Wire.known authUserGetRespSchema num wt = true ↔
      (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authUserGetRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserGetRespStep_len (c : AuthUserGetRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    authUserGetRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserGetRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserGetRespStep
  have : Wire.known authUserGetRespSchema num 2 = true := (known_authUserGetResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserGetRespStep_unknown (c : AuthUserGetRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authUserGetRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserGetRespStep
  have : Wire.known authUserGetRespSchema num wt = false := by
    cases hk : Wire.known authUserGetRespSchema num wt
    · rfl
    · exact absurd ((known_authUserGetResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserGetRespStep_size {c c1 : AuthUserGetRespC} {num wt : Nat} {r r1 : List w8}
    (h : authUserGetRespStep c num wt r = some (c1, r1)) :
    authUserGetRespSize c1 + r1.length ≤ authUserGetRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authUserGetRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [authUserGetRespApplyK] at h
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
            simp only [authUserGetRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [authUserGetRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [authUserGetRespSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
            omega
          · simp at h
  · rw [authUserGetRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserGetRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserGetRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserGetRespC), bs.length ≤ n →
    authUserGetRespDecodeInto c bs = some c' → authUserGetRespSize c' ≤ authUserGetRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserGetRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserGetRespDecodeInto_nil] at h
      cases h; simp
    rw [authUserGetRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserGetRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserGetRespStep_size hst
        have hsuf := (authUserGetRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserGetResponse` is no bigger than its bytes.** -/
theorem authUserGetRespDecodeC_size {bs : List w8} {c : AuthUserGetRespC} (h : authUserGetRespDecodeC bs = some c) :
    authUserGetRespSize c ≤ bs.length := by
  have := authUserGetRespDecodeInto_size bs.length bs authUserGetRespEmpty c (Nat.le_refl _) h
  simpa [authUserGetRespSize, authUserGetRespEmpty, optLenSize, varSize, bytesRepSize] using this

/-- The sub-message's unknown fields are valid, and every element is UTF-8. -/
def authUserGetRespSubValid (c : AuthUserGetRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ ∀ s ∈ c.roles, utf8Valid s = true

theorem authUserGetRespApplyK_valid {c c1 : AuthUserGetRespC} {p : Nat × Wire.FVal}
    (hc : authUserGetRespSubValid c) (h : authUserGetRespApplyK c p = some c1) : authUserGetRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold authUserGetRespApplyK at h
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
  · split at h
    · cases h
      refine ⟨hu1, ?_⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hu2 s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact ⟨hu1, hu2⟩

theorem authUserGetRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserGetRespC),
    authUserGetRespSubValid c → authUserGetRespFold (some c) ks = some c' → authUserGetRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserGetRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserGetRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserGetRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserGetRespFold_none ks
      simp only [authUserGetRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserGetRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
elements are UTF-8. -/
theorem authUserGetRespDecodeC_valid {bs : List w8} {c : AuthUserGetRespC} (h : authUserGetRespDecodeC bs = some c) :
    authUserGetRespUfValid c ∧ ∀ s ∈ c.roles, utf8Valid s = true := by
  unfold authUserGetRespDecodeC authUserGetRespDecodeInto at h
  cases hd : Wire.decode authUserGetRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserGetRespFold (some authUserGetRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserGetRespFold_valid p.1 authUserGetRespEmpty c'
        (by simp [authUserGetRespSubValid, authUserGetRespEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [authUserGetRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
