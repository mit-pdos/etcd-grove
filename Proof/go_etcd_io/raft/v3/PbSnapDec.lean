/-
**Decoding into a `raftpb.SnapshotMetadata` and a `raftpb.Snapshot`, as the generated
`PbModelDecode`/`PbModelUnmarshal` do** (#37 stage S3d): the vocabulary of their specs, as
`raftpb.ConfChangeV2`'s (`PbConfChangeDec.lean`), over the wire contents `SnapMetaC`, `SnapC`
(`PbContent.lean`).

- `smDecodeInto cd c bs`: `Wire.lean`'s decoder (`Wire.decode metaSchema`) merged into a metadata
  holding `c`: each `conf_state` record (1) decoded into the conf state it holds (a fresh empty one
  if none: `if m.ConfState == nil { m.ConfState = &ConfState{} }`) by `csDecodeInto`, at depth `cd`
  (`none` at 0: `ConfState.PbModelDecode(v, depth-1)`), `index` 2 and `term` 3 the last varint; the
  unknown fields appended as the decoder leaves them; `smDecodeC bs` from the empty metadata
  (`proto.Unmarshal`: the recursion limit 10000, its conf state at 9999).
- `snapDecodeInto cd c bs`: the same for a `Snapshot` (`data` 1 the last record's bytes, copied;
  `metadata` 2 merged into the metadata it holds by `smDecodeInto`, the metadata at depth `cd`, its
  conf state at `cd - 1`); `snapDecodeC bs` from the empty snapshot.
- `smDecStep`, `snapDecStep`: one record's value (`PbModelDecodeField`), after its tag;
  `…DecodeInto_step` the decoder's loop body over it.
- `smLen c`, `snapLen c`: the nested conf state's `csLen` (0 if none): `ConfState`'s decoder needs
  its lists and its input together below `2^63` (`csLen`), so the specs carry `smLen c + bs.length <
  2^63`; a record adds at most as many values as it has bytes (`smDecStep_len`, `snapDecStep_len`,
  through `csDecodeInto_len`).
- `smDecSt l c`, `snapDecSt l c`: a `*raftpb.SnapshotMetadata`/`*raftpb.Snapshot` at `l` holding `c`
  while it is decoded, owned whole (cells, `Data`, the unknown fields with their capacity; the nested
  message, if any, at its own decoding state, `csDecSt`, `smDecSt`).
- `smDecodeRaw_eq`, `snapDecodeRaw_eq`: read through the getters, they are S1's `metaDecodeD`,
  `snapDecodeD` (`PbWireRaft.lean`) on one occurrence (`csDecodeD_eq` for the conf state).
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfStateDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 PbDec

/-! ## The conf state's length bound over a whole input -/

theorem csLen_getD (o : Option CSC) : csLen (o.getD csEmpty) = (o.map csLen).getD 0 := by
  cases o <;> rfl

/-- **`csDecodeInto` adds at most as many values as it has bytes.** -/
theorem csDecodeInto_len : ∀ (n : Nat) (c c' : CSC) (bs : List w8), bs.length ≤ n →
    csDecodeInto c bs = some c' → csLen c' ≤ csLen c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro c c' bs hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [csDecodeInto_nil] at h
    cases h; omega
  | succ n ih =>
    intro c c' bs hn h
    by_cases hne : bs = []
    · subst hne
      rw [csDecodeInto_nil] at h
      cases h; omega
    rw [csDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some t =>
      obtain ⟨num, wt, r⟩ := t
      rw [ht] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · cases hs : csDecStep c num wt r with
        | none => rw [hs] at h; exact absurd h (by simp)
        | some q =>
          obtain ⟨c1, r1⟩ := q
          rw [hs] at h
          simp only at h
          have h1 := csDecStep_len hs
          have h1' := (csDecStep_drop hs).2
          have h2 := Wire.readTag_suffix ht
          have h3 := ih c1 c' r1 (by omega) h
          omega

/-- A length-delimited known value's body is shorter than what it took. -/
theorem readKnown_len_body {wt : Nat} {bs r0 body : List w8}
    (hk : Wire.readKnown wt bs = some (.len body, r0)) : body.length < bs.length - r0.length := by
  have h2 : Wire.readLen bs = some (body, r0) := by
    unfold Wire.readKnown at hk
    split at hk <;> simp at hk
    simpa using hk
  obtain ⟨m, rr, hrv, hm, hb, hr⟩ := Wire.readLen_some h2
  have := Wire.readVarint_suffix hrv
  subst hb hr
  simp only [List.length_take, List.length_drop]; omega

/-- A length-delimited value's body and what follows it are shorter than the input. -/
theorem readLen_body_len {bs body r : List w8} (h : Wire.readLen bs = some (body, r)) :
    body.length + r.length < bs.length := by
  obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some h
  have := Wire.readVarint_suffix hv
  simp only [List.length_take, List.length_drop]; omega

/-! ## Unknown fields through merges -/

theorem ufWire_append {s : FieldSchema} {a b : List w8} (ha : ufWire s a) (hb : ufWire s b) :
    ufWire s (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons num wt tag v rest ht hv hr _ ih =>
    simpa [List.append_assoc] using ufWire.cons num wt tag v (rest ++ b) ht hv hr ih

/-- A property every step of a fold keeps holds of its result. -/
theorem foldlM_keep {α β : Type} (f : α → β → Option α) (P : α → Prop)
    (h : ∀ a b a', f a b = some a' → P a → P a') :
    ∀ (ks : List β) (a a' : α), ks.foldlM f a = some a' → P a → P a' := by
  intro ks
  induction ks with
  | nil => intro a a' e hp; cases e; exact hp
  | cons k ks ih =>
    intro a a' e hp
    rw [List.foldlM_cons] at e
    cases hf : f a k with
    | none => rw [hf] at e; exact absurd e (by simp [optBind_none])
    | some a1 => rw [hf, optBind_some] at e; exact ih a1 a' e (h a k a1 hf hp)

/-- **A conf state decoded into keeps its unknown fields `ufWire`.** -/
theorem csDecodeInto_uf {c c' : CSC} {bs : List w8} (h : csDecodeInto c bs = some c')
    (hc : ufWire csSchema c.uf) : ufWire csSchema c'.uf := by
  unfold csDecodeInto at h
  cases hd : Wire.decode csSchema bs with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some q =>
    rw [hd, Option.bind_some] at h
    cases hf : q.1.foldlM csApplyK c with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ufWire_append hc (Wire.decode_ufWire (ks := q.1) (by rw [hd]))

/-! ## `SnapshotMetadata` -/

section pure
variable [GooseExts]

/-- A known record's value written into the metadata, its conf state decoded at depth `cd`
(`PbModelDecodeField`'s known cases): `none` where the conf state does not decode. -/
def smApplyK (cd : Nat) (c : SnapMetaC) (pr : Nat × Wire.FVal) : Option SnapMetaC :=
  if pr.1 = 1 then
    match pr.2 with
    | .len bs =>
      if cd = 0 then none
      else (csDecodeInto (c.confState.getD csEmpty) bs).map fun cs => { c with confState := some cs }
    | _ => some c
  else
    some { c with
      index := ((Wire.lastVarint [pr] 2).map (BitVec.ofNat 64)).or c.index
      term := ((Wire.lastVarint [pr] 3).map (BitVec.ofNat 64)).or c.term }

/-- **`bs` decoded into a `SnapshotMetadata` holding `c`**, its conf state at depth `cd` (merging),
or `none` where it errs. -/
def smDecodeInto (cd : Nat) (c : SnapMetaC) (bs : List w8) : Option SnapMetaC :=
  (Wire.decode metaSchema bs).bind fun pr =>
    (pr.1.foldlM (smApplyK cd) c).map fun c' => { c' with uf := c.uf ++ pr.2 }

/-- The empty `SnapshotMetadata`. -/
def smEmpty : SnapMetaC := ⟨none, none, none, []⟩

/-- **`proto.Unmarshal` into a `SnapshotMetadata`** (its conf state at 9999): what it then holds
exactly, or `none` where it returns an error. -/
def smDecodeC (bs : List w8) : Option SnapMetaC := smDecodeInto 9999 smEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`, the
conf state at depth `cd`). -/
def smDecStep (cd : Nat) (c : SnapMetaC) (num wt : Nat) (bs : List w8) :
    Option (SnapMetaC × List w8) :=
  if Wire.known metaSchema num wt then
    (Wire.readKnown wt bs).bind fun q => (smApplyK cd c (num, q.1)).map fun c' => (c', q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- The nested conf state's lists' lengths (0 if none). -/
def smLen (c : SnapMetaC) : Nat := (c.confState.map csLen).getD 0

theorem smApplyK_uf {cd : Nat} {c c' : SnapMetaC} {pr : Nat × Wire.FVal}
    (h : smApplyK cd c pr = some c') : c'.uf = c.uf := by
  unfold smApplyK at h
  split at h
  · split at h
    · split at h
      · simp at h
      · simp at h
        obtain ⟨a, -, rfl⟩ := h; rfl
    · simp at h; subst h; rfl
  · simp at h; subst h; rfl

theorem smApplyK_withUf (cd : Nat) (c : SnapMetaC) (u : List w8) (pr : Nat × Wire.FVal) :
    smApplyK cd { c with uf := u } pr = (smApplyK cd c pr).map fun c' => { c' with uf := u } := by
  unfold smApplyK
  split
  · split
    · split
      · rfl
      · cases csDecodeInto _ _ <;> rfl
    · rfl
  · rfl

theorem foldlM_smApplyK_uf (cd : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : SnapMetaC) (u : List w8),
    ks.foldlM (smApplyK cd) { c with uf := u } =
      (ks.foldlM (smApplyK cd) c).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    rw [List.foldlM_cons, List.foldlM_cons, smApplyK_withUf]
    cases h : smApplyK cd c q with
    | none => rfl
    | some c1 => simp only [Option.map_some, optBind_some]; exact ih c1 u

theorem smDecodeInto_nil (cd : Nat) (c : SnapMetaC) : smDecodeInto cd c [] = some c := by
  simp [smDecodeInto, Wire.decode_nil]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem smDecodeInto_step (cd : Nat) (c : SnapMetaC) (bs : List w8) (hne : bs ≠ []) :
    smDecodeInto cd c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match smDecStep cd c num wt r with
          | none => none
          | some (c', r') => smDecodeInto cd c' r' := by
  unfold smDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold smDecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.bind_some]
        cases ha : smApplyK cd c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode metaSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_none,
              Option.map_none]
        | some c1 =>
          have hu := smApplyK_uf ha
          simp only [Option.map_some]
          cases hd : Wire.decode metaSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_some, hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode metaSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [foldlM_smApplyK_uf cd p.1 c (c.uf ++ Wire.tag num wt ++ List.take (r.length - r'.length) r),
            Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

theorem known_sm (num wt : Nat) :
    Wire.known metaSchema num wt = true ↔ (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) := by
  simp only [Wire.known, metaSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem smDecStep_confState (cd : Nat) (c : SnapMetaC) (bs : List w8) :
    smDecStep cd c 1 2 bs =
      (Wire.readLen bs).bind fun q =>
        if cd = 0 then none
        else (csDecodeInto (c.confState.getD csEmpty) q.1).map fun cs =>
          ({ c with confState := some cs }, q.2) := by
  unfold smDecStep
  simp only [show Wire.known metaSchema 1 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some, smApplyK, ite_true]
    split
    · rfl
    · cases csDecodeInto _ q.1 <;> rfl

theorem smDecStep_index (cd : Nat) (c : SnapMetaC) (bs : List w8) :
    smDecStep cd c 2 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with index := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold smDecStep
  simp only [show Wire.known metaSchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [smApplyK, Wire.lastVarint]

theorem smDecStep_term (cd : Nat) (c : SnapMetaC) (bs : List w8) :
    smDecStep cd c 3 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with term := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold smDecStep
  simp only [show Wire.known metaSchema 3 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [smApplyK, Wire.lastVarint]

theorem smDecStep_unknown (cd : Nat) (c : SnapMetaC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0))) :
    smDecStep cd c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold smDecStep
  have : Wire.known metaSchema num wt = false := by
    cases hk : Wire.known metaSchema num wt
    · rfl
    · exact absurd ((known_sm num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `smDecStep` leaves is a suffix of its input. -/
theorem smDecStep_drop {cd : Nat} {c c' : SnapMetaC} {num wt : Nat} {bs r : List w8}
    (h : smDecStep cd c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold smDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      cases ha : smApplyK cd c (num, q.1) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨Wire.readKnown_drop (v := q.1) (by rw [hk]),
          Nat.le_of_lt (Wire.readKnown_suffix (v := q.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

/-- **A record adds at most as many conf-state values as it has bytes.** -/
theorem smDecStep_len {cd : Nat} {c c' : SnapMetaC} {num wt : Nat} {bs r : List w8}
    (h : smDecStep cd c num wt bs = some (c', r)) : smLen c' + r.length ≤ smLen c + bs.length := by
  unfold smDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      obtain ⟨v, r0⟩ := q
      have hs := Wire.readKnown_suffix hk
      cases ha : smApplyK cd c (num, v) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold smApplyK at ha
        by_cases h1 : num = 1
        · simp only [h1, ite_true] at ha
          cases v with
          | len body =>
            simp only at ha
            by_cases hcd : cd = 0
            · simp [hcd] at ha
            · simp only [hcd, ite_false, Option.map_eq_some_iff] at ha
              obtain ⟨cs, hcs, rfl⟩ := ha
              have hl := csDecodeInto_len _ _ _ _ (Nat.le_refl _) hcs
              have hb := readKnown_len_body hk
              rw [csLen_getD] at hl
              unfold smLen
              simp only [Option.map_some, Option.getD_some]
              omega
          | _ => simp only [Option.some.injEq] at ha; subst ha; omega
        · simp only [h1, ite_false, Option.some.injEq] at ha
          subst ha; unfold smLen; simp only; omega
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hk
      unfold smLen; simp only; omega

/-- **`smDecodeInto` adds at most as many conf-state values as it has bytes.** -/
theorem smDecodeInto_len (cd : Nat) : ∀ (n : Nat) (c c' : SnapMetaC) (bs : List w8), bs.length ≤ n →
    smDecodeInto cd c bs = some c' → smLen c' ≤ smLen c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro c c' bs hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [smDecodeInto_nil] at h
    cases h; omega
  | succ n ih =>
    intro c c' bs hn h
    by_cases hne : bs = []
    · subst hne
      rw [smDecodeInto_nil] at h
      cases h; omega
    rw [smDecodeInto_step cd c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some t =>
      obtain ⟨num, wt, r⟩ := t
      rw [ht] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · cases hs : smDecStep cd c num wt r with
        | none => rw [hs] at h; exact absurd h (by simp)
        | some q =>
          obtain ⟨c1, r1⟩ := q
          rw [hs] at h
          simp only at h
          have h1 := smDecStep_len hs
          have h1' := (smDecStep_drop hs).2
          have h2 := Wire.readTag_suffix ht
          have h3 := ih c1 c' r1 (by omega) h
          omega

/-- The decoded metadata's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem smDecodeC_uf {bs : List w8} {c : SnapMetaC} (h : smDecodeC bs = some c) :
    ufWire metaSchema c.uf := by
  unfold smDecodeC smDecodeInto at h
  cases hd : Wire.decode metaSchema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (smApplyK 9999) smEmpty with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      simpa [smEmpty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

/-- The nested conf state's unknown fields are `ufWire`. -/
def smUfOk (c : SnapMetaC) : Prop := ∀ cs ∈ c.confState, ufWire csSchema cs.uf

theorem smApplyK_ufOk {cd : Nat} {c c' : SnapMetaC} {pr : Nat × Wire.FVal}
    (h : smApplyK cd c pr = some c') (hc : smUfOk c) : smUfOk c' := by
  unfold smApplyK at h
  split at h
  · split at h
    · split at h
      · exact absurd h (by simp)
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨cs, hcs, rfl⟩ := h
        intro cs' hm
        simp only [Option.mem_def, Option.some.injEq] at hm
        subst hm
        refine csDecodeInto_uf hcs ?_
        cases ho : c.confState with
        | none => exact ufWire_nil _
        | some c0 => exact hc c0 ho
    · simp only [Option.some.injEq] at h; subst h; exact hc
  · simp only [Option.some.injEq] at h; subst h; exact hc

/-- **A metadata decoded into keeps its conf state's unknown fields `ufWire`.** -/
theorem smDecodeInto_ufOk {cd : Nat} {c c' : SnapMetaC} {bs : List w8} (h : smDecodeInto cd c bs = some c')
    (hc : smUfOk c) : smUfOk c' := by
  unfold smDecodeInto at h
  cases hd : Wire.decode metaSchema bs with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some q =>
    rw [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (smApplyK cd) c with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := foldlM_keep (smApplyK cd) smUfOk (fun _ _ _ e hp => smApplyK_ufOk e hp) _ c c1 hf hc
      exact h1

/-! ## `Snapshot` -/

/-- A known record's value written into the snapshot, its metadata decoded at depth `cd` (its conf
state at `cd - 1`; `PbModelDecodeField`'s known cases): `none` where the metadata does not decode. -/
def snapApplyK (cd : Nat) (c : SnapC) (pr : Nat × Wire.FVal) : Option SnapC :=
  if pr.1 = 2 then
    match pr.2 with
    | .len bs =>
      if cd = 0 then none
      else (smDecodeInto (cd - 1) (c.metadata.getD smEmpty) bs).map fun m => { c with metadata := some m }
    | _ => some c
  else
    some { c with data := (Wire.lastLen [pr] 1).or c.data }

/-- **`bs` decoded into a `Snapshot` holding `c`**, its metadata at depth `cd` (merging), or `none`
where it errs. -/
def snapDecodeInto (cd : Nat) (c : SnapC) (bs : List w8) : Option SnapC :=
  (Wire.decode snapSchema bs).bind fun pr =>
    (pr.1.foldlM (snapApplyK cd) c).map fun c' => { c' with uf := c.uf ++ pr.2 }

/-- The empty `Snapshot`. -/
def snapEmpty : SnapC := ⟨none, none, []⟩

/-- **`proto.Unmarshal` into a `Snapshot`** (its metadata at 9999): what it then holds exactly, or
`none` where it returns an error. -/
def snapDecodeC (bs : List w8) : Option SnapC := snapDecodeInto 9999 snapEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`, the
metadata at depth `cd`). -/
def snapDecStep (cd : Nat) (c : SnapC) (num wt : Nat) (bs : List w8) : Option (SnapC × List w8) :=
  if Wire.known snapSchema num wt then
    (Wire.readKnown wt bs).bind fun q => (snapApplyK cd c (num, q.1)).map fun c' => (c', q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- The nested conf state's lists' lengths (0 if none). -/
def snapLen (c : SnapC) : Nat := (c.metadata.map smLen).getD 0

theorem smLen_getD (o : Option SnapMetaC) : smLen (o.getD smEmpty) = (o.map smLen).getD 0 := by
  cases o <;> rfl

theorem snapApplyK_uf {cd : Nat} {c c' : SnapC} {pr : Nat × Wire.FVal}
    (h : snapApplyK cd c pr = some c') : c'.uf = c.uf := by
  unfold snapApplyK at h
  split at h
  · split at h
    · split at h
      · simp at h
      · simp at h
        obtain ⟨a, -, rfl⟩ := h; rfl
    · simp at h; subst h; rfl
  · simp at h; subst h; rfl

theorem snapApplyK_withUf (cd : Nat) (c : SnapC) (u : List w8) (pr : Nat × Wire.FVal) :
    snapApplyK cd { c with uf := u } pr = (snapApplyK cd c pr).map fun c' => { c' with uf := u } := by
  unfold snapApplyK
  split
  · split
    · split
      · rfl
      · cases smDecodeInto _ _ _ <;> rfl
    · rfl
  · rfl

theorem foldlM_snapApplyK_uf (cd : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : SnapC) (u : List w8),
    ks.foldlM (snapApplyK cd) { c with uf := u } =
      (ks.foldlM (snapApplyK cd) c).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    rw [List.foldlM_cons, List.foldlM_cons, snapApplyK_withUf]
    cases h : snapApplyK cd c q with
    | none => rfl
    | some c1 => simp only [Option.map_some, optBind_some]; exact ih c1 u

theorem snapDecodeInto_nil (cd : Nat) (c : SnapC) : snapDecodeInto cd c [] = some c := by
  simp [snapDecodeInto, Wire.decode_nil]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem snapDecodeInto_step (cd : Nat) (c : SnapC) (bs : List w8) (hne : bs ≠ []) :
    snapDecodeInto cd c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match snapDecStep cd c num wt r with
          | none => none
          | some (c', r') => snapDecodeInto cd c' r' := by
  unfold snapDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold snapDecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.bind_some]
        cases ha : snapApplyK cd c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode snapSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_none,
              Option.map_none]
        | some c1 =>
          have hu := snapApplyK_uf ha
          simp only [Option.map_some]
          cases hd : Wire.decode snapSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_some, hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode snapSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [foldlM_snapApplyK_uf cd p.1 c (c.uf ++ Wire.tag num wt ++ List.take (r.length - r'.length) r),
            Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

theorem known_snap (num wt : Nat) :
    Wire.known snapSchema num wt = true ↔ (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 2) := by
  simp only [Wire.known, snapSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem snapDecStep_data (cd : Nat) (c : SnapC) (bs : List w8) :
    snapDecStep cd c 1 2 bs = (Wire.readLen bs).map fun q => ({ c with data := some q.1 }, q.2) := by
  unfold snapDecStep
  simp only [show Wire.known snapSchema 1 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> simp [snapApplyK, Wire.lastLen]

theorem snapDecStep_metadata (cd : Nat) (c : SnapC) (bs : List w8) :
    snapDecStep cd c 2 2 bs =
      (Wire.readLen bs).bind fun q =>
        if cd = 0 then none
        else (smDecodeInto (cd - 1) (c.metadata.getD smEmpty) q.1).map fun m =>
          ({ c with metadata := some m }, q.2) := by
  unfold snapDecStep
  simp only [show Wire.known snapSchema 2 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some, snapApplyK, ite_true]
    split
    · rfl
    · cases smDecodeInto _ _ q.1 <;> rfl

theorem snapDecStep_unknown (cd : Nat) (c : SnapC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 2))) :
    snapDecStep cd c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold snapDecStep
  have : Wire.known snapSchema num wt = false := by
    cases hk : Wire.known snapSchema num wt
    · rfl
    · exact absurd ((known_snap num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `snapDecStep` leaves is a suffix of its input. -/
theorem snapDecStep_drop {cd : Nat} {c c' : SnapC} {num wt : Nat} {bs r : List w8}
    (h : snapDecStep cd c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold snapDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      cases ha : snapApplyK cd c (num, q.1) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨Wire.readKnown_drop (v := q.1) (by rw [hk]),
          Nat.le_of_lt (Wire.readKnown_suffix (v := q.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

/-- **A record adds at most as many conf-state values as it has bytes.** -/
theorem snapDecStep_len {cd : Nat} {c c' : SnapC} {num wt : Nat} {bs r : List w8}
    (h : snapDecStep cd c num wt bs = some (c', r)) : snapLen c' + r.length ≤ snapLen c + bs.length := by
  unfold snapDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      obtain ⟨v, r0⟩ := q
      have hs := Wire.readKnown_suffix hk
      cases ha : snapApplyK cd c (num, v) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold snapApplyK at ha
        by_cases h1 : num = 2
        · simp only [h1, ite_true] at ha
          cases v with
          | len body =>
            simp only at ha
            by_cases hcd : cd = 0
            · simp [hcd] at ha
            · simp only [hcd, ite_false, Option.map_eq_some_iff] at ha
              obtain ⟨m, hm, rfl⟩ := ha
              have hl := smDecodeInto_len _ _ _ _ _ (Nat.le_refl _) hm
              have hb := readKnown_len_body hk
              rw [smLen_getD] at hl
              unfold snapLen
              simp only [Option.map_some, Option.getD_some]
              omega
          | _ => simp only [Option.some.injEq] at ha; subst ha; omega
        · simp only [h1, ite_false, Option.some.injEq] at ha
          subst ha; unfold snapLen; simp only; omega
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hk
      unfold snapLen; simp only; omega

/-- **`snapDecodeInto` adds at most as many conf-state values as it has bytes.** -/
theorem snapDecodeInto_len (cd : Nat) : ∀ (n : Nat) (c c' : SnapC) (bs : List w8), bs.length ≤ n →
    snapDecodeInto cd c bs = some c' → snapLen c' ≤ snapLen c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro c c' bs hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [snapDecodeInto_nil] at h
    cases h; omega
  | succ n ih =>
    intro c c' bs hn h
    by_cases hne : bs = []
    · subst hne
      rw [snapDecodeInto_nil] at h
      cases h; omega
    rw [snapDecodeInto_step cd c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some t =>
      obtain ⟨num, wt, r⟩ := t
      rw [ht] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · cases hs : snapDecStep cd c num wt r with
        | none => rw [hs] at h; exact absurd h (by simp)
        | some q =>
          obtain ⟨c1, r1⟩ := q
          rw [hs] at h
          simp only at h
          have h1 := snapDecStep_len hs
          have h1' := (snapDecStep_drop hs).2
          have h2 := Wire.readTag_suffix ht
          have h3 := ih c1 c' r1 (by omega) h
          omega

/-- The decoded snapshot's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem snapDecodeC_uf {bs : List w8} {c : SnapC} (h : snapDecodeC bs = some c) :
    ufWire snapSchema c.uf := by
  unfold snapDecodeC snapDecodeInto at h
  cases hd : Wire.decode snapSchema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (snapApplyK 9999) snapEmpty with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      simpa [snapEmpty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

end pure

/-! ## The messages while they are decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A conf state being decoded is not nil. -/
theorem csDecSt_ne (l : Loc) (c : CSC) : csDecSt (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ csDecSt l c := by
  unfold csDecSt
  iintro ⟨%v, Hl, H⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  isplitr
  · ipureintro; exact Hnn
  iexists v
  iframe

/-- A conf state pointer while it is decoded: nil, or a `*raftpb.ConfState` at its decoding state. -/
def csDecOpt (p : Loc) : Option CSC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => csDecSt p c

/-- **A `*raftpb.SnapshotMetadata` at `l` holding `c` while it is decoded**, owned whole: its conf
state (if any) at its decoding state, its cells, the unknown fields with their capacity; also what
`PbModelUnmarshal` leaves. -/
def smDecSt (l : Loc) (c : SnapMetaC) : IProp GF :=
  iprop(∃ v : raftpb.SnapshotMetadata,
    l ↦ v ∗ csDecOpt v.ConfState' c.confState ∗
    PbDec.cellOwn v.Index' c.index ∗ PbDec.cellOwn v.Term' c.term ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty `SnapshotMetadata`, from a zero struct. -/
theorem smDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.SnapshotMetadata) : IProp GF) ⊢ smDecSt l smEmpty := by
  iintro Hl
  unfold smDecSt
  iexists _
  iframe Hl
  simp only [smEmpty, PbDec.cellOwn, csDecOpt]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-- A metadata being decoded is not nil. -/
theorem smDecSt_ne (l : Loc) (c : SnapMetaC) : smDecSt (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ smDecSt l c := by
  unfold smDecSt
  iintro ⟨%v, Hl, H⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  isplitr
  · ipureintro; exact Hnn
  iexists v
  iframe

/-- A metadata pointer while it is decoded: nil, or a `*raftpb.SnapshotMetadata` at its decoding
state. -/
def smDecOpt (p : Loc) : Option SnapMetaC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => smDecSt p c

/-- **A `*raftpb.Snapshot` at `l` holding `c` while it is decoded**, owned whole: `Data`, its
metadata (if any) at its decoding state, the unknown fields with their capacity; also what
`PbModelUnmarshal` leaves. -/
def snapDecSt (l : Loc) (c : SnapC) : IProp GF :=
  iprop(∃ v : raftpb.Snapshot,
    l ↦ v ∗ PbDec.bytesOwn v.Data' c.data ∗ smDecOpt v.Metadata' c.metadata ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty `Snapshot`, from a zero struct. -/
theorem snapDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.Snapshot) : IProp GF) ⊢ snapDecSt l snapEmpty := by
  iintro Hl
  unfold snapDecSt
  iexists _
  iframe Hl
  simp only [snapEmpty, PbDec.bytesOwn, smDecOpt]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

end defs

end EtcdGrove
end Perennial
