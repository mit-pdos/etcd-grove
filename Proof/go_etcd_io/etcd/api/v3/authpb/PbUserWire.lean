/-
**The wire format of an `authpb.User`** (#91 landing B2, 2026-12-23; the field patterns of
`PbAuthUserAddRequestWire.lean`, its nested `Options`, and of `membershippb/PbAttributesWire.lean`, its repeated
string): its wire content, the bytes protobuf-go writes for it, protobuf's size formula and what
`proto.Unmarshal` makes of bytes, as transparent Lean functions over `Wire.lean`, with the round trip.
Pure (no Go type); the message type over them is `PbUser.lean`. `auth.userEncode` is this encoder
(`server/v3/auth/Buckets.lean`).

`api/authpb/auth.proto` (proto3):

    message User {
      bytes name = 1; bytes password = 2; repeated string roles = 3; UserAddOptions options = 4;
    }

A byte field is written iff not empty, every role (an empty one too), `options` iff present, in number order,
then the unknown fields verbatim. The decoder merges: the last `name` and `password` win, roles are appended,
an `options` record is decoded into the one held; a role that is not UTF-8 makes it fail.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-! ## The content and its encoding -/

/-- **An `authpb.User`'s wire content**: the byte fields' bytes, the roles' bytes in order, the
sub-message's presence and content, and the unknown fields' bytes. -/
structure AuthUserC where
  name : List w8
  password : List w8
  roles : List (List w8)
  options : Option UserAddOptsC
  uf : List w8

/-- The roles are UTF-8 (what a content needs to marshal: `name` and `password` are `bytes` fields). -/
def authUserStrOk (c : AuthUserC) : Prop :=
  ∀ s ∈ c.roles, utf8Valid s = true

/-- **protobuf's size of an `authpb.User`.** -/
def authUserSize (c : AuthUserC) : Nat :=
  EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + bytesRepSize c.roles +
    optLenSize (c.options.map userAddOptsSize) + c.uf.length

def authUserRecs (c : AuthUserC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ lenF 2 c.password ++ bytesRepF 3 c.roles ++
    Wire.optF 4 (fun o => .len (userAddOptsEnc o)) c.options

/-- **The bytes protobuf-go writes for an `authpb.User` holding `c`** (for valid roles). -/
def authUserEnc (c : AuthUserC) : List w8 := Wire.encode (authUserRecs c) c.uf

theorem authUser_optF_length (o : Option UserAddOptsC) :
    (Wire.encFields (Wire.optF 4 (fun o => .len (userAddOptsEnc o)) o)).length =
      optLenSize (o.map userAddOptsSize) := by
  cases o <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, userAddOptsEnc_length, varintSize] <;> omega

theorem authUserEnc_length (c : AuthUserC) : (authUserEnc c).length = authUserSize c := by
  unfold authUserEnc authUserRecs authUserSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 3 (by decide)]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), authUser_optF_length]

/-- **`authUserEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserEnc_unfold (c : AuthUserC) :
    authUserEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++
      c.roles.flatMap (bytesRec 3) ++
      (match c.options with
        | none => [] | some o => Wire.tag 4 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o)) ++ c.uf := by
  have h3 : Wire.encFields (Wire.optF 4 (fun o => .len (userAddOptsEnc o)) c.options) =
      (match c.options with
        | none => [] | some o => Wire.tag 4 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o)) := by
    cases c.options <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, userAddOptsEnc_length]
  unfold authUserEnc authUserRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, encFields_lenF_ite,
    encFields_lenF_ite, encFields_bytesRepF, h3]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: `name` and `password`
overwritten; a role appended if valid UTF-8; the sub-message's bytes decoded into it, allocated empty if nil), or `none` where a role is not
UTF-8 or the sub-message's bytes do not decode. -/
def authUserApplyK (c : AuthUserC) (p : Nat × Wire.FVal) : Option AuthUserC :=
  match p with
  | (1, .len bs) => some { c with name := bs }
  | (2, .len bs) => some { c with password := bs }
  | (3, .len bs) => if utf8Valid bs then some { c with roles := c.roles ++ [bs] } else none
  | (4, .len bs) =>
    (userAddOptsDecodeInto (c.options.getD userAddOptsEmpty) bs).map fun o => { c with options := some o }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserFold (oc : Option AuthUserC) (ks : List (Nat × Wire.FVal)) : Option AuthUserC :=
  ks.foldl (fun oc p => oc.bind (authUserApplyK · p)) oc

/-- **`bs` decoded into an `authpb.User` holding `c`** (merging), or `none` where it errs. -/
def authUserDecodeInto (c : AuthUserC) (bs : List w8) : Option AuthUserC :=
  (Wire.decode authUserSchema bs).bind fun p =>
    (authUserFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserEmpty : AuthUserC := ⟨[], [], [], none, []⟩

/-- **`proto.Unmarshal` into an `authpb.User`.** -/
def authUserDecodeC (bs : List w8) : Option AuthUserC := authUserDecodeInto authUserEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserStep (c : AuthUserC) (num wt : Nat) (bs : List w8) : Option (AuthUserC × List w8) :=
  if Wire.known authUserSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserFold_none (ks : List (Nat × Wire.FVal)) : authUserFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserFold] using ih

theorem authUserApplyK_uf {c c' : AuthUserC} {p : Nat × Wire.FVal}
    (h : authUserApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserApplyK at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem authUserApplyK_setuf (c : AuthUserC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserApplyK { c with uf := u } p =
      (authUserApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserApplyK
  split
  · rfl
  · rfl
  · split <;> rfl
  · cases userAddOptsDecodeInto _ _ <;> rfl
  · rfl

theorem authUserFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserC) (u : List w8),
    authUserFold (some { c with uf := u }) ks =
      (authUserFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserFold, List.foldl_cons, Option.bind_some]
    rw [authUserApplyK_setuf]
    cases h : authUserApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserApplyK · p)) none ks = none :=
        authUserFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserFold] at this
      exact this

theorem authUserDecodeInto_nil (c : AuthUserC) : authUserDecodeInto c [] = some c := by
  simp [authUserDecodeInto, Wire.decode_nil, authUserFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserDecodeInto_step (c : AuthUserC) (bs : List w8) (hne : bs ≠ []) :
    authUserDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserStep c num wt r with
          | none => none
          | some (c', r') => authUserDecodeInto c' r' := by
  unfold authUserDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserFold, List.foldl_cons, ha]
            have := authUserFold_none p.1
            simp only [authUserFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserFold, List.foldl_cons, ha]
            have hu := authUserApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserUfValid (c : AuthUserC) : Prop :=
  ufWire authUserSchema c.uf ∧ (∀ o, c.options = some o → ufWire userAddOptsSchema o.uf)

theorem authUser_lenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29)
    (hk : Wire.known authUserSchema num 2) (e : List w8) (hb : e.length < 2 ^ 64) :
    ∀ p ∈ lenF num e, Wire.RecOk authUserSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, by simpa [Wire.FVal.wt] using hk, by simp [Wire.FVal.Fits]; omega⟩

theorem authUserRecs_ok (c : AuthUserC) (hs : authUserSize c < 2 ^ 63) :
    ∀ p ∈ authUserRecs c, Wire.RecOk authUserSchema p := by
  intro p hp
  rcases c with ⟨n, w, ks, o, u⟩
  have hn := length_le_lenSize n
  have hw := length_le_lenSize w
  simp only [authUserSize] at hs
  simp only [authUserRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · exact authUser_lenF_ok 1 (by decide) (by decide) (by decide) n (by omega) p hp
  · exact authUser_lenF_ok 2 (by decide) (by decide) (by decide) w (by omega) p hp
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, authUserSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    unfold bytesRecSize at this
    omega
  · cases o with
    | none => simp at hp
    | some o =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, authUserSchema, Wire.FVal.wt], ?_⟩
      show (userAddOptsEnc o).length < 2 ^ 64
      rw [userAddOptsEnc_length]
      simp only [Option.map_some, optLenSize] at hs
      omega

theorem authUserFold_append (oc : Option AuthUserC) (a b : List (Nat × Wire.FVal)) :
    authUserFold oc (a ++ b) = authUserFold (authUserFold oc a) b := by
  simp [authUserFold, List.foldl_append]

/-- The roles' records, each valid UTF-8, appended in order. -/
theorem authUserFold_roles (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : AuthUserC, authUserFold (some c) (bytesRepF 3 ks) = some { c with roles := c.roles ++ ks } := by
  induction ks with
  | nil => intro c; simp [authUserFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with roles := c.roles ++ [k] }
    simp only [authUserFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      authUserApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes an `authpb.User`'s encoding back to it**, its roles valid UTF-8. -/
theorem authUserDecodeC_enc (c : AuthUserC) (hu : authUserUfValid c)
    (hm : authUserStrOk c) (hs : authUserSize c < 2 ^ 63) :
    authUserDecodeC (authUserEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [authUserDecodeC, authUserDecodeInto, authUserEnc,
    Wire.decode_encode (authUserRecs_ok c hs) hu0]
  rcases c with ⟨n, w, ks, o, u⟩
  simp only [authUserStrOk] at hm hu1
  simp only [Option.bind_some, authUserRecs, authUserFold_append]
  have e1 : ∀ c0 : AuthUserC, authUserFold (some c0) (lenF 1 n) =
      some { c0 with name := if n = [] then c0.name else n } := by
    intro c0
    unfold lenF
    by_cases hd : n = []
    · subst hd; simp [authUserFold]
    · simp only [hd, ite_false, authUserFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserApplyK]
  have e2 : ∀ c0 : AuthUserC, authUserFold (some c0) (lenF 2 w) =
      some { c0 with password := if w = [] then c0.password else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authUserFold]
    · simp only [hd, ite_false, authUserFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserApplyK]
  have e4 : ∀ c0 : AuthUserC, c0.options = none →
      authUserFold (some c0) (Wire.optF 4 (fun o => .len (userAddOptsEnc o)) o) =
      some { c0 with options := o } := by
    intro c0 h0
    cases o with
    | none => cases c0; simp_all [authUserFold, Wire.optF]
    | some o =>
      have := userAddOptsDecodeInto_enc o (hu1 o rfl)
      simp [authUserFold, authUserApplyK, h0, this, Wire.optF]
  rw [e1, e2, authUserFold_roles ks hm, e4 _ rfl]
  simp only [authUserEmpty, ite_nil_self, Option.map_some, List.nil_append]

theorem authUserStep_drop {c c' : AuthUserC} {num wt : Nat} {bs r : List w8}
    (h : authUserStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUser (num wt : Nat) :
    Wire.known authUserSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2 := by
  simp only [Wire.known, authUserSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserStep_len (c : AuthUserC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4)
    (bs : List w8) :
    authUserStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserStep
  have : Wire.known authUserSchema num 2 = true := (known_authUser num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserStep_unknown (c : AuthUserC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2)) :
    authUserStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserStep
  have : Wire.known authUserSchema num wt = false := by
    cases hk : Wire.known authUserSchema num wt
    · rfl
    · exact absurd ((known_authUser num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserStep_size {c c1 : AuthUserC} {num wt : Nat} {r r1 : List w8}
    (h : authUserStep c num wt r = some (c1, r1)) :
    authUserSize c1 + r1.length ≤ authUserSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [authUserStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      have hb := lenSize_le (r0.take m)
      rw [hbl] at hb
      rcases hn with rfl | rfl | rfl | rfl
      · simp only [authUserApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [authUserSize, List.length_drop]
        omega
      · simp only [authUserApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [authUserSize, List.length_drop]
        omega
      · simp only [authUserApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [authUserSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
          omega
        · simp at h
      · simp only [authUserApplyK] at h
        cases hd : userAddOptsDecodeInto (c.options.getD userAddOptsEmpty) (r0.take m) with
        | none => simp [hd] at h
        | some o' =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := userAddOptsDecodeInto_size' hd
          rw [hbl] at h1
          have hE : userAddOptsSize userAddOptsEmpty = 0 := by
            simp [userAddOptsSize, userAddOptsEmpty]
          have h1' : userAddOptsSize o' ≤ (c.options.map userAddOptsSize).getD 0 + m := by
            cases hh : c.options with
            | none =>
              rw [hh] at h1; simp only [Option.getD_none, hE] at h1
              simp only [Option.map_none, Option.getD_none]; omega
            | some h0 =>
              rw [hh] at h1; simp only [Option.getD_some] at h1
              simp only [Option.map_some, Option.getD_some]; omega
          have h2 := optLenSize_le _ _ m h1'
          simp only [authUserSize, Option.map_some, List.length_drop]
          omega
  · rw [authUserStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserC), bs.length ≤ n →
    authUserDecodeInto c bs = some c' → authUserSize c' ≤ authUserSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserDecodeInto_nil] at h
      cases h; simp
    rw [authUserDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserStep_size hst
        have hsuf := (authUserStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `authpb.User` is no bigger than its bytes.** -/
theorem authUserDecodeC_size {bs : List w8} {c : AuthUserC} (h : authUserDecodeC bs = some c) :
    authUserSize c ≤ bs.length := by
  have := authUserDecodeInto_size bs.length bs authUserEmpty c (Nat.le_refl _) h
  simpa [authUserSize, authUserEmpty, optLenSize, bytesRepSize, EtcdPb.lenSize] using this

/-- The sub-message's unknown fields are valid, and the roles are UTF-8. -/
def authUserSubValid (c : AuthUserC) : Prop :=
  (∀ o, c.options = some o → ufWire userAddOptsSchema o.uf) ∧ authUserStrOk c

theorem authUserApplyK_valid {c c1 : AuthUserC} {p : Nat × Wire.FVal}
    (hc : authUserSubValid c) (h : authUserApplyK c p = some c1) : authUserSubValid c1 := by
  obtain ⟨hu1, hr⟩ := hc
  unfold authUserApplyK at h
  split at h
  · cases h; exact ⟨hu1, hr⟩
  · cases h; exact ⟨hu1, hr⟩
  · split at h
    · cases h
      refine ⟨hu1, ?_⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hr s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · simp at h
    obtain ⟨o', hd, rfl⟩ := h
    refine ⟨?_, hr⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine userAddOptsDecodeInto_uf ?_ hd
    cases hh : c.options with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · cases h; exact ⟨hu1, hr⟩

theorem authUserFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserC),
    authUserSubValid c → authUserFold (some c) ks = some c' → authUserSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserFold_none ks
      simp only [authUserFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
roles are UTF-8. -/
theorem authUserDecodeC_valid {bs : List w8} {c : AuthUserC} (h : authUserDecodeC bs = some c) :
    authUserUfValid c ∧ authUserStrOk c := by
  unfold authUserDecodeC authUserDecodeInto at h
  cases hd : Wire.decode authUserSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserFold (some authUserEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserFold_valid p.1 authUserEmpty c'
        (by simp [authUserSubValid, authUserStrOk, authUserEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [authUserEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-empty byte field overwrites, `src`'s roles appended,
`src`'s `Options` merged into `c`'s (allocated empty if nil), `src`'s unknown fields appended. -/
def authUserMergeC (c src : AuthUserC) : AuthUserC :=
  ⟨if src.name = [] then c.name else src.name,
   if src.password = [] then c.password else src.password,
   c.roles ++ src.roles,
   match src.options with
    | none => c.options | some so => some (userAddOptsMergeC (c.options.getD userAddOptsEmpty) so),
   c.uf ++ src.uf⟩

theorem authUserMergeC_empty (src : AuthUserC) : authUserMergeC authUserEmpty src = src := by
  rcases src with ⟨n, w, ks, _ | o, u⟩ <;>
    simp only [authUserMergeC, authUserEmpty, userAddOptsMergeC_empty, ite_nil_self,
      List.nil_append, Option.getD_none]

end EtcdPb
end EtcdGrove
end Perennial
