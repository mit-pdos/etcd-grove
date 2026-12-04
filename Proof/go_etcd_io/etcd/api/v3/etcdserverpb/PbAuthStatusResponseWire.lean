/-
**The wire format of an `etcdserverpb.AuthStatusResponse`** (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe,
`PbLeaseKeepAliveResponseWire.lean` with its first `int64` a `bool` (as `RangeResponse`'s `more`) and its second a
`uint64`): `header` (a `ResponseHeader`), `enabled` (`bool`), `authRevision` (`uint64`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  bool enabled = 2;  uint64 authRevision = 3;`
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `AuthStatusResponse`'s wire content**: the sub-message's presence and content, the scalars, and
the unknown fields' bytes. -/
structure AuthStatusRespC where
  header : Option HdrC
  enabled : Bool
  authRevision : w64
  uf : List w8

/-- **protobuf's size of a `AuthStatusResponse`.** -/
def authStatusRespSize (c : AuthStatusRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + (if c.enabled then 2 else 0) + varSize c.authRevision + c.uf.length

def authStatusRespRecs (c : AuthStatusRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ boolF 2 c.enabled ++ varF 3 (uint.nat c.authRevision)

/-- **The bytes protobuf-go writes for a `AuthStatusResponse` holding `c`.** -/
def authStatusRespEnc (c : AuthStatusRespC) : List w8 := Wire.encode (authStatusRespRecs c) c.uf

theorem authStatusRespEnc_length (c : AuthStatusRespC) : (authStatusRespEnc c).length = authStatusRespSize c := by
  unfold authStatusRespEnc authStatusRespRecs authStatusRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [boolF_length 2 (by decide), varF_length 3 (by decide)]
  have hy : (uint.nat c.authRevision = 0) ↔ c.authRevision = 0 := uint_nat_eq_zero c.authRevision
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]
  unfold varSize
  by_cases he : c.authRevision = 0
  · simp [he]
  · simp only [he, show ¬ uint.nat c.authRevision = 0 from fun h => he (hy.1 h), ite_false]

/-- **`authStatusRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authStatusRespEnc_unfold (c : AuthStatusRespC) :
    authStatusRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.enabled then Wire.tag 2 0 ++ varintEnc 1 else []) ++
      (if c.authRevision = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.authRevision)) ++ c.uf := by
  have hy : (uint.nat c.authRevision = 0) ↔ c.authRevision = 0 := uint_nat_eq_zero c.authRevision
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (boolF 2 c.enabled) = (if c.enabled then Wire.tag 2 0 ++ varintEnc 1 else []) := by
    unfold boolF
    cases c.enabled <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h3 : Wire.encFields (varF 3 (uint.nat c.authRevision)) =
      (if c.authRevision = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.authRevision)) := by
    unfold varF
    by_cases hd : c.authRevision = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat c.authRevision = 0 from fun h => hd (hy.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authStatusRespEnc authStatusRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h1, h2, h3]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten), or `none` where the
sub-message's bytes do not decode. -/
def authStatusRespApplyK (c : AuthStatusRespC) (p : Nat × Wire.FVal) : Option AuthStatusRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with enabled := decide (n ≠ 0) }
  | (3, .varint n) => some { c with authRevision := BitVec.ofNat 64 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authStatusRespFold (oc : Option AuthStatusRespC) (ks : List (Nat × Wire.FVal)) : Option AuthStatusRespC :=
  ks.foldl (fun oc p => oc.bind (authStatusRespApplyK · p)) oc

/-- **`bs` decoded into a `AuthStatusResponse` holding `c`** (merging), or `none` where it errs. -/
def authStatusRespDecodeInto (c : AuthStatusRespC) (bs : List w8) : Option AuthStatusRespC :=
  (Wire.decode authStatusRespSchema bs).bind fun p =>
    (authStatusRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authStatusRespEmpty : AuthStatusRespC := ⟨none, false, 0, []⟩

/-- **`proto.Unmarshal` into a `AuthStatusResponse`.** -/
def authStatusRespDecodeC (bs : List w8) : Option AuthStatusRespC := authStatusRespDecodeInto authStatusRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authStatusRespStep (c : AuthStatusRespC) (num wt : Nat) (bs : List w8) : Option (AuthStatusRespC × List w8) :=
  if Wire.known authStatusRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authStatusRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authStatusRespFold_none (ks : List (Nat × Wire.FVal)) : authStatusRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authStatusRespFold] using ih

theorem authStatusRespApplyK_uf {c c' : AuthStatusRespC} {p : Nat × Wire.FVal}
    (h : authStatusRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold authStatusRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem authStatusRespApplyK_setuf (c : AuthStatusRespC) (u : List w8) (p : Nat × Wire.FVal) :
    authStatusRespApplyK { c with uf := u } p =
      (authStatusRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authStatusRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · rfl

theorem authStatusRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthStatusRespC) (u : List w8),
    authStatusRespFold (some { c with uf := u }) ks =
      (authStatusRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authStatusRespFold, List.foldl_cons, Option.bind_some]
    rw [authStatusRespApplyK_setuf]
    cases h : authStatusRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authStatusRespApplyK · p)) none ks = none :=
        authStatusRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authStatusRespFold] at this
      exact this

theorem authStatusRespDecodeInto_nil (c : AuthStatusRespC) : authStatusRespDecodeInto c [] = some c := by
  simp [authStatusRespDecodeInto, Wire.decode_nil, authStatusRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authStatusRespDecodeInto_step (c : AuthStatusRespC) (bs : List w8) (hne : bs ≠ []) :
    authStatusRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authStatusRespStep c num wt r with
          | none => none
          | some (c', r') => authStatusRespDecodeInto c' r' := by
  unfold authStatusRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authStatusRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authStatusRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authStatusRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authStatusRespFold, List.foldl_cons, ha]
            have := authStatusRespFold_none p.1
            simp only [authStatusRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authStatusRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authStatusRespFold, List.foldl_cons, ha]
            have hu := authStatusRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authStatusRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authStatusRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authStatusRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authStatusRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authStatusRespUfValid (c : AuthStatusRespC) : Prop :=
  ufWire authStatusRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem authStatusRespRecs_ok (c : AuthStatusRespC) (hs : authStatusRespSize c < 2 ^ 63) :
    ∀ p ∈ authStatusRespRecs c, Wire.RecOk authStatusRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, y, u⟩
  simp only [authStatusRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, authStatusRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [authStatusRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, authStatusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, authStatusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem authStatusRespFold_append (oc : Option AuthStatusRespC) (a b : List (Nat × Wire.FVal)) :
    authStatusRespFold oc (a ++ b) = authStatusRespFold (authStatusRespFold oc a) b := by
  simp [authStatusRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthStatusResponse`'s encoding back to it.** -/
theorem authStatusRespDecodeC_enc (c : AuthStatusRespC) (hu : authStatusRespUfValid c)
    (hs : authStatusRespSize c < 2 ^ 63) :
    authStatusRespDecodeC (authStatusRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [authStatusRespDecodeC, authStatusRespDecodeInto, authStatusRespEnc,
    Wire.decode_encode (authStatusRespRecs_ok c hs) hu0]
  rcases c with ⟨h, x, y, u⟩
  simp only [Option.bind_some, authStatusRespRecs, authStatusRespFold_append]
  have e1 : authStatusRespFold (some authStatusRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { authStatusRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [authStatusRespFold, authStatusRespApplyK, authStatusRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : AuthStatusRespC, authStatusRespFold (some c0) (boolF 2 x) =
      some { c0 with enabled := if x then true else c0.enabled } := by
    intro c0
    unfold boolF
    cases x <;> simp [authStatusRespFold, authStatusRespApplyK]
  have e3 : ∀ c0 : AuthStatusRespC, authStatusRespFold (some c0) (varF 3 (uint.nat y)) =
      some { c0 with authRevision := if y = 0 then c0.authRevision else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [authStatusRespFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, authStatusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authStatusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2, e3]
  by_cases hy : y = 0 <;> cases x <;>
    (try simp only [Option.map_some, Option.some.injEq, authStatusRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hy]) <;>
    (try subst hy) <;> simp

theorem authStatusRespStep_drop {c c' : AuthStatusRespC} {num wt : Nat} {bs r : List w8}
    (h : authStatusRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authStatusRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authStatusRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authStatusResp (num wt : Nat) :
    Wire.known authStatusRespSchema num wt = true ↔
      (num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0) := by
  simp only [Wire.known, authStatusRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authStatusRespStep_len (c : AuthStatusRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authStatusRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authStatusRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authStatusRespStep
  have : Wire.known authStatusRespSchema num 2 = true := (known_authStatusResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authStatusRespStep_var (c : AuthStatusRespC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    authStatusRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (authStatusRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold authStatusRespStep
  have : Wire.known authStatusRespSchema num 0 = true := (known_authStatusResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem authStatusRespStep_unknown (c : AuthStatusRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0))) :
    authStatusRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authStatusRespStep
  have : Wire.known authStatusRespSchema num wt = false := by
    cases hk : Wire.known authStatusRespSchema num wt
    · rfl
    · exact absurd ((known_authStatusResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authStatusRespStep_size {c c1 : AuthStatusRespC} {num wt : Nat} {r r1 : List w8}
    (h : authStatusRespStep c num wt r = some (c1, r1)) :
    authStatusRespSize c1 + r1.length ≤ authStatusRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [authStatusRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [authStatusRespApplyK] at h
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
          simp only [authStatusRespSize, Option.map_some, List.length_drop]
          omega
    · rw [authStatusRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl <;>
          simp only [authStatusRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [authStatusRespSize] <;> (repeat' split) <;> omega
  · rw [authStatusRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authStatusRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authStatusRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthStatusRespC), bs.length ≤ n →
    authStatusRespDecodeInto c bs = some c' → authStatusRespSize c' ≤ authStatusRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authStatusRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authStatusRespDecodeInto_nil] at h
      cases h; simp
    rw [authStatusRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authStatusRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authStatusRespStep_size hst
        have hsuf := (authStatusRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthStatusResponse` is no bigger than its bytes.** -/
theorem authStatusRespDecodeC_size {bs : List w8} {c : AuthStatusRespC} (h : authStatusRespDecodeC bs = some c) :
    authStatusRespSize c ≤ bs.length := by
  have := authStatusRespDecodeInto_size bs.length bs authStatusRespEmpty c (Nat.le_refl _) h
  simpa [authStatusRespSize, authStatusRespEmpty, optLenSize, varSize] using this

/-- The sub-message's unknown fields are valid. -/
def authStatusRespSubValid (c : AuthStatusRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem authStatusRespApplyK_valid {c c1 : AuthStatusRespC} {p : Nat × Wire.FVal}
    (hc : authStatusRespSubValid c) (h : authStatusRespApplyK c p = some c1) : authStatusRespSubValid c1 := by
  unfold authStatusRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hc h0 hh
  · cases h; exact hc
  · cases h; exact hc
  · cases h; exact hc

theorem authStatusRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthStatusRespC),
    authStatusRespSubValid c → authStatusRespFold (some c) ks = some c' → authStatusRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authStatusRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authStatusRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authStatusRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authStatusRespFold_none ks
      simp only [authStatusRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authStatusRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem authStatusRespDecodeC_valid {bs : List w8} {c : AuthStatusRespC}
    (h : authStatusRespDecodeC bs = some c) : authStatusRespUfValid c := by
  unfold authStatusRespDecodeC authStatusRespDecodeInto at h
  cases hd : Wire.decode authStatusRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authStatusRespFold (some authStatusRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authStatusRespFold_valid p.1 authStatusRespEmpty c'
        (by intro h e; simp [authStatusRespEmpty] at e) hf
      refine ⟨?_, hv⟩
      simpa [authStatusRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
