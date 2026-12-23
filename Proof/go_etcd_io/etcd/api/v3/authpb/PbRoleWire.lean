/-
**The wire format of an `authpb.Role`** (#91 landing B2, 2026-12-23): `PbAuthRoleGetResponseWire.lean`'s with
its `header` replaced by the byte field `name` (its repeated `Permission` lemmas, `permRep*`, reused).
Pure (no Go type). `auth.roleEncode` is this encoder (`server/v3/auth/Buckets.lean`).

`api/authpb/auth.proto` (proto3):

    message Role { bytes name = 1; repeated Permission keyPermission = 2; }

`name` is written iff not empty, then each permission as its own record, in order, then the unknown fields
verbatim. The decoder writes each `name` record (the last wins) and appends one new `Permission`,
decoded from the record's bytes alone, per `keyPermission` record.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponseWire
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **An `authpb.Role`'s wire content**: its name's bytes, its permissions' contents in order, and the
unknown fields' bytes. -/
structure AuthRoleC where
  name : List w8
  perm : List PermC
  uf : List w8

/-- **protobuf's size of an `authpb.Role`.** -/
def authRoleSize (c : AuthRoleC) : Nat :=
  lenSize c.name + permRepSize c.perm + c.uf.length

def authRoleRecs (c : AuthRoleC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ permRepF 2 c.perm

/-- **The bytes protobuf-go writes for an `authpb.Role` holding `c`.** -/
def authRoleEnc (c : AuthRoleC) : List w8 := Wire.encode (authRoleRecs c) c.uf

theorem authRoleEnc_length (c : AuthRoleC) : (authRoleEnc c).length = authRoleSize c := by
  unfold authRoleEnc authRoleRecs authRoleSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_permRepF,
    flatMap_permRec_length 2 (by decide)]
  rw [lenF_length 1 (by decide)]

/-- **`authRoleEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleEnc_unfold (c : AuthRoleC) :
    authRoleEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      c.perm.flatMap (permRec 2) ++ c.uf := by
  unfold authRoleEnc authRoleRecs Wire.encode
  rw [Wire.encFields_append, perm_encFields_lenF, encFields_permRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def authRoleApplyK (c : AuthRoleC) (p : Nat × Wire.FVal) : Option AuthRoleC :=
  match p with
  | (1, .len bs) => some { c with name := bs }
  | (2, .len bs) => (permDecodeInto permEmpty bs).map fun k => { c with perm := c.perm ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleFold (oc : Option AuthRoleC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleC :=
  ks.foldl (fun oc p => oc.bind (authRoleApplyK · p)) oc

/-- **`bs` decoded into an `authpb.Role` holding `c`** (merging), or `none` where it errs. -/
def authRoleDecodeInto (c : AuthRoleC) (bs : List w8) : Option AuthRoleC :=
  (Wire.decode authRoleSchema bs).bind fun p =>
    (authRoleFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleEmpty : AuthRoleC := ⟨[], [], []⟩

/-- **`proto.Unmarshal` into an `authpb.Role`.** -/
def authRoleDecodeC (bs : List w8) : Option AuthRoleC := authRoleDecodeInto authRoleEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleStep (c : AuthRoleC) (num wt : Nat) (bs : List w8) : Option (AuthRoleC × List w8) :=
  if Wire.known authRoleSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleFold_none (ks : List (Nat × Wire.FVal)) : authRoleFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleFold] using ih

theorem authRoleApplyK_uf {c c' : AuthRoleC} {p : Nat × Wire.FVal} (h : authRoleApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold authRoleApplyK at h
  split at h
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem authRoleApplyK_setuf (c : AuthRoleC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleApplyK { c with uf := u } p = (authRoleApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleApplyK
  split
  · rfl
  · cases permDecodeInto _ _ <;> rfl
  · rfl

theorem authRoleFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleC) (u : List w8),
    authRoleFold (some { c with uf := u }) ks = (authRoleFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleFold, List.foldl_cons, Option.bind_some]
    rw [authRoleApplyK_setuf]
    cases h : authRoleApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleApplyK · p)) none ks = none := authRoleFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleFold] at this
      exact this

theorem authRoleFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleC),
    authRoleFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [authRoleFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [authRoleFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleFold_none ks
      simp only [authRoleFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, authRoleApplyK_uf h1]

theorem authRoleDecodeInto_nil (c : AuthRoleC) : authRoleDecodeInto c [] = some c := by
  simp [authRoleDecodeInto, Wire.decode_nil, authRoleFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleDecodeInto_step (c : AuthRoleC) (bs : List w8) (hne : bs ≠ []) :
    authRoleDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleStep c num wt r with
          | none => none
          | some (c', r') => authRoleDecodeInto c' r' := by
  unfold authRoleDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleFold, List.foldl_cons, ha]
            have := authRoleFold_none p.1
            simp only [authRoleFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleFold, List.foldl_cons, ha]
            have hu := authRoleApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleUfValid (c : AuthRoleC) : Prop :=
  ufWire authRoleSchema c.uf ∧ (∀ k ∈ c.perm, ufWire permSchema k.uf)

theorem authRoleRecs_ok (c : AuthRoleC) (hs : authRoleSize c < 2 ^ 63) :
    ∀ p ∈ authRoleRecs c, Wire.RecOk authRoleSchema p := by
  intro p hp
  rcases c with ⟨nm, ks, u⟩
  simp only [authRoleRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · refine lenF_ok' authRoleSchema 1 (by decide) (by decide) (by decide) nm ?_ p hp
    have := length_le_lenSize nm
    simp only [authRoleSize] at hs
    omega
  · simp only [permRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, authRoleSchema, Wire.FVal.wt], ?_⟩
    show (permEnc k).length < 2 ^ 64
    rw [permEnc_length]
    have := permRepSize_mem_le ks k hk
    simp only [authRoleSize] at hs
    unfold permRecSize at this
    omega

theorem authRoleFold_append (oc : Option AuthRoleC) (a b : List (Nat × Wire.FVal)) :
    authRoleFold oc (a ++ b) = authRoleFold (authRoleFold oc a) b := by
  simp [authRoleFold, List.foldl_append]

theorem authRoleFold_permRep (ks : List PermC) (hk : ∀ k ∈ ks, permDecodeInto permEmpty (permEnc k) = some k) :
    ∀ c : AuthRoleC, authRoleFold (some c) (permRepF 2 ks) = some { c with perm := c.perm ++ ks } := by
  induction ks with
  | nil => intro c; simp [authRoleFold, permRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with perm := c.perm ++ [k] }
    simp only [authRoleFold, permRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      authRoleApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes an `authpb.Role`'s encoding back to it.** -/
theorem authRoleDecodeC_enc (c : AuthRoleC) (hu : authRoleUfValid c) (hs : authRoleSize c < 2 ^ 63) :
    authRoleDecodeC (authRoleEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  rw [authRoleDecodeC, authRoleDecodeInto, authRoleEnc,
    Wire.decode_encode (authRoleRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.perm, permDecodeInto permEmpty (permEnc k) = some k := by
    intro k hk
    have := permRepSize_mem_le c.perm k hk
    simp only [authRoleSize] at hs
    unfold permRecSize at this
    exact permDecodeC_enc k (hu2 k hk) (by have := permSize_key_le k; omega)
      (by have := permSize_rangeEnd_le k; omega)
  rcases c with ⟨nm, ks, u⟩
  simp only [Option.bind_some, authRoleRecs, authRoleFold_append]
  have e1 : authRoleFold (some authRoleEmpty) (lenF 1 nm) = some { authRoleEmpty with name := nm } := by
    unfold lenF
    by_cases h : nm = []
    · subst h; rfl
    · rw [if_neg h]; rfl
  rw [e1, authRoleFold_permRep ks hks]
  simp only [Option.map_some, Option.some.injEq, authRoleEmpty, List.nil_append]

theorem authRoleStep_drop {c c' : AuthRoleC} {num wt : Nat} {bs r : List w8}
    (h : authRoleStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRole (num wt : Nat) :
    Wire.known authRoleSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authRoleSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleStep_len (c : AuthRoleC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    authRoleStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleStep
  have : Wire.known authRoleSchema num 2 = true := (known_authRole num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleStep_unknown (c : AuthRoleC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authRoleStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleStep
  have : Wire.known authRoleSchema num wt = false := by
    cases hk : Wire.known authRoleSchema num wt
    · rfl
    · exact absurd ((known_authRole num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity -/

/-- The sub-messages' unknown fields are valid. -/
def authRoleSubValid (c : AuthRoleC) : Prop :=
  (∀ k ∈ c.perm, ufWire permSchema k.uf)

theorem authRoleApplyK_valid {c c1 : AuthRoleC} {p : Nat × Wire.FVal} (hc : authRoleSubValid c)
    (h : authRoleApplyK c p = some c1) : authRoleSubValid c1 := by
  have hu2 := hc
  unfold authRoleApplyK at h
  split at h
  · cases h; exact hu2
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact permDecodeC_uf hd
  · cases h; exact hu2

theorem authRoleFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleC), authRoleSubValid c →
    authRoleFold (some c) ks = some c' → authRoleSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleFold_none ks
      simp only [authRoleFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem authRoleDecodeC_valid {bs : List w8} {c : AuthRoleC} (h : authRoleDecodeC bs = some c) :
    authRoleUfValid c := by
  unfold authRoleDecodeC authRoleDecodeInto at h
  cases hd : Wire.decode authRoleSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleFold (some authRoleEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleFold_valid p.1 authRoleEmpty c' (by simp [authRoleSubValid, authRoleEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [authRoleEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
