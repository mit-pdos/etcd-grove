/-
**The wire format of an `membershippb.ClusterVersionSetRequest`** (#37 IRR step 1, 2026-12-04; by the S4.1 recipe: `AuthRoleAddRequest`'s files, renamed): `ver` (a proto3 `string`).

`api/membershippb/membership.proto` (proto3):
`string ver = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`clusterVersionSetReqApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `clusterVersionSetReqDecodeC_enc`
takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **An `ClusterVersionSetRequest`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure ClusterVersionSetReqC where
  ver : List w8
  uf : List w8

/-- **protobuf's size of a `ClusterVersionSetRequest`.** -/
def clusterVersionSetReqSize (c : ClusterVersionSetReqC) : Nat :=
  EtcdPb.lenSize c.ver + c.uf.length

def clusterVersionSetReqRecs (c : ClusterVersionSetReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.ver

/-- **The bytes protobuf-go writes for a `ClusterVersionSetRequest` holding `c`** (for a valid string). -/
def clusterVersionSetReqEnc (c : ClusterVersionSetReqC) : List w8 := Wire.encode (clusterVersionSetReqRecs c) c.uf

theorem clusterVersionSetReqEnc_length (c : ClusterVersionSetReqC) : (clusterVersionSetReqEnc c).length = clusterVersionSetReqSize c := by
  unfold clusterVersionSetReqEnc clusterVersionSetReqRecs clusterVersionSetReqSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`clusterVersionSetReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem clusterVersionSetReqEnc_unfold (c : ClusterVersionSetReqC) :
    clusterVersionSetReqEnc c =
      (if c.ver = [] then [] else Wire.tag 1 2 ++ (varintEnc c.ver.length ++ c.ver)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.ver) =
      (if c.ver = [] then [] else Wire.tag 1 2 ++ (varintEnc c.ver.length ++ c.ver)) := by
    unfold lenF
    by_cases hd : c.ver = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold clusterVersionSetReqEnc clusterVersionSetReqRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def clusterVersionSetReqApplyK (c : ClusterVersionSetReqC) (p : Nat × Wire.FVal) : Option ClusterVersionSetReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with ver := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def clusterVersionSetReqFold (oc : Option ClusterVersionSetReqC) (ks : List (Nat × Wire.FVal)) : Option ClusterVersionSetReqC :=
  ks.foldl (fun oc p => oc.bind (clusterVersionSetReqApplyK · p)) oc

/-- **`bs` decoded into a `ClusterVersionSetRequest` holding `c`** (merging), or `none` where it errs. -/
def clusterVersionSetReqDecodeInto (c : ClusterVersionSetReqC) (bs : List w8) : Option ClusterVersionSetReqC :=
  (Wire.decode clusterVersionSetReqSchema bs).bind fun p =>
    (clusterVersionSetReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def clusterVersionSetReqEmpty : ClusterVersionSetReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `ClusterVersionSetRequest`.** -/
def clusterVersionSetReqDecodeC (bs : List w8) : Option ClusterVersionSetReqC := clusterVersionSetReqDecodeInto clusterVersionSetReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def clusterVersionSetReqStep (c : ClusterVersionSetReqC) (num wt : Nat) (bs : List w8) : Option (ClusterVersionSetReqC × List w8) :=
  if Wire.known clusterVersionSetReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (clusterVersionSetReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem clusterVersionSetReqFold_none (ks : List (Nat × Wire.FVal)) : clusterVersionSetReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [clusterVersionSetReqFold] using ih

theorem clusterVersionSetReqApplyK_uf {c c' : ClusterVersionSetReqC} {p : Nat × Wire.FVal}
    (h : clusterVersionSetReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold clusterVersionSetReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem clusterVersionSetReqApplyK_setuf (c : ClusterVersionSetReqC) (u : List w8) (p : Nat × Wire.FVal) :
    clusterVersionSetReqApplyK { c with uf := u } p =
      (clusterVersionSetReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold clusterVersionSetReqApplyK
  split
  · split <;> rfl
  · rfl

theorem clusterVersionSetReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : ClusterVersionSetReqC) (u : List w8),
    clusterVersionSetReqFold (some { c with uf := u }) ks =
      (clusterVersionSetReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [clusterVersionSetReqFold, List.foldl_cons, Option.bind_some]
    rw [clusterVersionSetReqApplyK_setuf]
    cases h : clusterVersionSetReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (clusterVersionSetReqApplyK · p)) none ks = none :=
        clusterVersionSetReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [clusterVersionSetReqFold] at this
      exact this

theorem clusterVersionSetReqDecodeInto_nil (c : ClusterVersionSetReqC) : clusterVersionSetReqDecodeInto c [] = some c := by
  simp [clusterVersionSetReqDecodeInto, Wire.decode_nil, clusterVersionSetReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem clusterVersionSetReqDecodeInto_step (c : ClusterVersionSetReqC) (bs : List w8) (hne : bs ≠ []) :
    clusterVersionSetReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match clusterVersionSetReqStep c num wt r with
          | none => none
          | some (c', r') => clusterVersionSetReqDecodeInto c' r' := by
  unfold clusterVersionSetReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold clusterVersionSetReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : clusterVersionSetReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode clusterVersionSetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, clusterVersionSetReqFold, List.foldl_cons, ha]
            have := clusterVersionSetReqFold_none p.1
            simp only [clusterVersionSetReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode clusterVersionSetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, clusterVersionSetReqFold, List.foldl_cons, ha]
            have hu := clusterVersionSetReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (clusterVersionSetReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode clusterVersionSetReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [clusterVersionSetReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : clusterVersionSetReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def clusterVersionSetReqUfValid (c : ClusterVersionSetReqC) : Prop :=
  ufWire clusterVersionSetReqSchema c.uf

theorem clusterVersionSetReqRecs_ok (c : ClusterVersionSetReqC) (hs : clusterVersionSetReqSize c < 2 ^ 63) :
    ∀ p ∈ clusterVersionSetReqRecs c, Wire.RecOk clusterVersionSetReqSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [clusterVersionSetReqRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [clusterVersionSetReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, clusterVersionSetReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem clusterVersionSetReqFold_append (oc : Option ClusterVersionSetReqC) (a b : List (Nat × Wire.FVal)) :
    clusterVersionSetReqFold oc (a ++ b) = clusterVersionSetReqFold (clusterVersionSetReqFold oc a) b := by
  simp [clusterVersionSetReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `ClusterVersionSetRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem clusterVersionSetReqDecodeC_enc (c : ClusterVersionSetReqC) (hu : clusterVersionSetReqUfValid c)
    (he : utf8Valid c.ver = true) (hs : clusterVersionSetReqSize c < 2 ^ 63) :
    clusterVersionSetReqDecodeC (clusterVersionSetReqEnc c) = some c := by
  have hu0 := hu
  rw [clusterVersionSetReqDecodeC, clusterVersionSetReqDecodeInto, clusterVersionSetReqEnc,
    Wire.decode_encode (clusterVersionSetReqRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, clusterVersionSetReqRecs]
  have e4 : ∀ c0 : ClusterVersionSetReqC, clusterVersionSetReqFold (some c0) (lenF 1 e) =
      some { c0 with ver := if e = [] then c0.ver else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [clusterVersionSetReqFold]
    · simp only [hd, ite_false, clusterVersionSetReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        clusterVersionSetReqApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, clusterVersionSetReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem clusterVersionSetReqStep_drop {c c' : ClusterVersionSetReqC} {num wt : Nat} {bs r : List w8}
    (h : clusterVersionSetReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold clusterVersionSetReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : clusterVersionSetReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_clusterVersionSetReq (num wt : Nat) :
    Wire.known clusterVersionSetReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, clusterVersionSetReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem clusterVersionSetReqStep_len (c : ClusterVersionSetReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    clusterVersionSetReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (clusterVersionSetReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold clusterVersionSetReqStep
  have : Wire.known clusterVersionSetReqSchema num 2 = true := (known_clusterVersionSetReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem clusterVersionSetReqStep_unknown (c : ClusterVersionSetReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    clusterVersionSetReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold clusterVersionSetReqStep
  have : Wire.known clusterVersionSetReqSchema num wt = false := by
    cases hk : Wire.known clusterVersionSetReqSchema num wt
    · rfl
    · exact absurd ((known_clusterVersionSetReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem clusterVersionSetReqStep_size {c c1 : ClusterVersionSetReqC} {num wt : Nat} {r r1 : List w8}
    (h : clusterVersionSetReqStep c num wt r = some (c1, r1)) :
    clusterVersionSetReqSize c1 + r1.length ≤ clusterVersionSetReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [clusterVersionSetReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [clusterVersionSetReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [clusterVersionSetReqSize, List.length_drop]
            omega
          · simp at h
  · rw [clusterVersionSetReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [clusterVersionSetReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem clusterVersionSetReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : ClusterVersionSetReqC), bs.length ≤ n →
    clusterVersionSetReqDecodeInto c bs = some c' → clusterVersionSetReqSize c' ≤ clusterVersionSetReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [clusterVersionSetReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [clusterVersionSetReqDecodeInto_nil] at h
      cases h; simp
    rw [clusterVersionSetReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : clusterVersionSetReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := clusterVersionSetReqStep_size hst
        have hsuf := (clusterVersionSetReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `ClusterVersionSetRequest` is no bigger than its bytes.** -/
theorem clusterVersionSetReqDecodeC_size {bs : List w8} {c : ClusterVersionSetReqC} (h : clusterVersionSetReqDecodeC bs = some c) :
    clusterVersionSetReqSize c ≤ bs.length := by
  have := clusterVersionSetReqDecodeInto_size bs.length bs clusterVersionSetReqEmpty c (Nat.le_refl _) h
  simpa [clusterVersionSetReqSize, clusterVersionSetReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def clusterVersionSetReqSubValid (c : ClusterVersionSetReqC) : Prop := utf8Valid c.ver = true

theorem clusterVersionSetReqApplyK_valid {c c1 : ClusterVersionSetReqC} {p : Nat × Wire.FVal}
    (hc : clusterVersionSetReqSubValid c) (h : clusterVersionSetReqApplyK c p = some c1) : clusterVersionSetReqSubValid c1 := by
  unfold clusterVersionSetReqApplyK at h
  split at h
  · split at h
    · cases h; unfold clusterVersionSetReqSubValid; assumption
    · cases h
  · cases h; exact hc

theorem clusterVersionSetReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : ClusterVersionSetReqC),
    clusterVersionSetReqSubValid c → clusterVersionSetReqFold (some c) ks = some c' → clusterVersionSetReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [clusterVersionSetReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [clusterVersionSetReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : clusterVersionSetReqApplyK c p with
    | none =>
      rw [h1] at h
      have := clusterVersionSetReqFold_none ks
      simp only [clusterVersionSetReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (clusterVersionSetReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem clusterVersionSetReqDecodeC_valid {bs : List w8} {c : ClusterVersionSetReqC} (h : clusterVersionSetReqDecodeC bs = some c) :
    clusterVersionSetReqUfValid c ∧ utf8Valid c.ver = true := by
  unfold clusterVersionSetReqDecodeC clusterVersionSetReqDecodeInto at h
  cases hd : Wire.decode clusterVersionSetReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : clusterVersionSetReqFold (some clusterVersionSetReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := clusterVersionSetReqFold_valid p.1 clusterVersionSetReqEmpty c'
        (by simp [clusterVersionSetReqSubValid, clusterVersionSetReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [clusterVersionSetReqEmpty, clusterVersionSetReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def clusterVersionSetReqMergeC (c src : ClusterVersionSetReqC) : ClusterVersionSetReqC :=
  ⟨if src.ver = [] then c.ver else src.ver, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `ClusterVersionSetRequest{}`) holds exactly `src`. -/
theorem clusterVersionSetReqMergeC_empty (src : ClusterVersionSetReqC) : clusterVersionSetReqMergeC clusterVersionSetReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [clusterVersionSetReqMergeC, clusterVersionSetReqEmpty, he]

end EtcdPb
end EtcdGrove
end Perennial
