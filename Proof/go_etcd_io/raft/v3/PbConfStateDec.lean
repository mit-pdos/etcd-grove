/-
**Decoding into a `raftpb.ConfState`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (#37
stage S3d): the vocabulary of their specs, as `raftpb.Entry`'s (`PbEntryDec.lean`), over the wire
content `CSC` (`PbContent.lean`).

- `csDecodeInto c bs`: `Wire.lean`'s decoder (`Wire.decode csSchema`) merged into a conf state holding
  `c`: each record of `voters` 1, `learners` 2, `voters_outgoing` 3, `learners_next` 4 (repeated
  `uint64`, proto2 so written unpacked, but the decoder takes both forms) appends its value (a varint)
  or its packed varints (a length-delimited record: `packedVarints`, `none` if one does not parse),
  `auto_leave` 5 the last one's `v ≠ 0`; the unknown fields appended as the decoder leaves them;
  `csDecodeC bs` from the empty conf state (`proto.Unmarshal`).
- `csDecStep c num wt bs`: one record's value (`PbModelDecodeField`), after its tag;
  `csDecodeInto_step` is the decoder's loop body over it.
- `csDecSt l c`: a `*raftpb.ConfState` at `l` holding `c` while it is decoded, owned whole (each list
  with its capacity, so that it can be appended to).
- `csLen c`: the four lists' lengths: the decoder's `make(len, len+count)` needs a list's length and
  the input's together below `2^63` (an `int`), which the specs carry (`csLen c + bs.length < 2^63`);
  a record adds at most as many values as it has bytes (`csDecStep_len`).
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryDec
public import Proof.go_etcd_io.raft.v3.PbConfChangeDec
public import Proof.go_etcd_io.raft.v3.PbContent

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 PbDec

/-! ## The pure decoder -/

section pure

/-- A repeated `uint64` record's values appended to `xs`: a varint its value, a length-delimited
record its packed varints (`none` if one does not parse). -/
def csRep (xs : List w64) : Wire.FVal → Option (List w64)
  | .varint n => some (xs ++ [BitVec.ofNat 64 n])
  | .len bs => (packedVarints (bs.length + 1) bs).map fun ns => xs ++ ns.map (BitVec.ofNat 64)
  | _ => some xs

/-- A known record's value written into the conf state (`PbModelDecodeField`'s known cases):
`none` where a packed record does not parse. -/
def csApplyK (c : CSC) (pr : Nat × Wire.FVal) : Option CSC :=
  if pr.1 = 1 then (csRep c.voters pr.2).map fun xs => { c with voters := xs }
  else if pr.1 = 2 then (csRep c.learners pr.2).map fun xs => { c with learners := xs }
  else if pr.1 = 3 then (csRep c.votersOutgoing pr.2).map fun xs => { c with votersOutgoing := xs }
  else if pr.1 = 4 then (csRep c.learnersNext pr.2).map fun xs => { c with learnersNext := xs }
  else some { c with autoLeave := ((Wire.lastVarint [pr] 5).map (· != 0)).or c.autoLeave }

/-- **`bs` decoded into a `ConfState` holding `c`**, or `none` where it errs. -/
def csDecodeInto (c : CSC) (bs : List w8) : Option CSC :=
  (Wire.decode csSchema bs).bind fun pr =>
    (pr.1.foldlM csApplyK c).map fun c' => { c' with uf := c.uf ++ pr.2 }

/-- The empty `ConfState`. -/
def csEmpty : CSC := ⟨[], [], [], [], none, []⟩

/-- **`proto.Unmarshal` into a `ConfState`**: what it then holds exactly, or `none` where it returns
an error. -/
def csDecodeC (bs : List w8) : Option CSC := csDecodeInto csEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def csDecStep (c : CSC) (num wt : Nat) (bs : List w8) : Option (CSC × List w8) :=
  if Wire.known csSchema num wt then
    (Wire.readKnown wt bs).bind fun q => (csApplyK c (num, q.1)).map fun c' => (c', q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- The four lists' lengths. -/
def csLen (c : CSC) : Nat :=
  c.voters.length + c.learners.length + c.votersOutgoing.length + c.learnersNext.length

theorem csApplyK_uf {c c' : CSC} {pr : Nat × Wire.FVal} (h : csApplyK c pr = some c') :
    c'.uf = c.uf := by
  unfold csApplyK at h
  repeat' split at h
  all_goals first
    | (simp only [Option.map_eq_some_iff] at h; obtain ⟨a, -, rfl⟩ := h; rfl)
    | (simp only [Option.some.injEq] at h; subst h; rfl)

theorem csApplyK_withUf (c : CSC) (u : List w8) (pr : Nat × Wire.FVal) :
    csApplyK { c with uf := u } pr = (csApplyK c pr).map fun c' => { c' with uf := u } := by
  unfold csApplyK
  repeat' split
  all_goals first
    | rfl
    | (simp only [Option.map_map]; rfl)

theorem foldlM_csApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : CSC) (u : List w8),
    ks.foldlM csApplyK { c with uf := u } =
      (ks.foldlM csApplyK c).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    rw [List.foldlM_cons, List.foldlM_cons, csApplyK_withUf]
    cases h : csApplyK c q with
    | none => rfl
    | some c1 => simp only [Option.map_some, optBind_some]; exact ih c1 u

theorem csDecodeInto_nil (c : CSC) : csDecodeInto c [] = some c := by
  simp [csDecodeInto, Wire.decode_nil]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem csDecodeInto_step (c : CSC) (bs : List w8) (hne : bs ≠ []) :
    csDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match csDecStep c num wt r with
          | none => none
          | some (c', r') => csDecodeInto c' r' := by
  unfold csDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold csDecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.bind_some]
        cases ha : csApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode csSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_none,
              Option.map_none]
        | some c1 =>
          have hu := csApplyK_uf ha
          simp only [Option.map_some]
          cases hd : Wire.decode csSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_some, hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode csSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [foldlM_csApplyK_uf p.1 c (c.uf ++ Wire.tag num wt ++ List.take (r.length - r'.length) r),
            Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

theorem known_cs (num wt : Nat) :
    Wire.known csSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) ∨
      (num = 3 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2) ∨ (num = 4 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2) ∨
      (num = 5 ∧ wt = 0) := by
  simp only [Wire.known, csSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem csDecStep_unknown (c : CSC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) ∨
      (num = 3 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2) ∨ (num = 4 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2) ∨
      (num = 5 ∧ wt = 0))) :
    csDecStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold csDecStep
  have : Wire.known csSchema num wt = false := by
    cases hk : Wire.known csSchema num wt
    · rfl
    · exact absurd ((known_cs num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `csDecStep` leaves is a suffix of its input. -/
theorem csDecStep_drop {c c' : CSC} {num wt : Nat} {bs r : List w8}
    (h : csDecStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold csDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      cases ha : csApplyK c (num, q.1) with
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

/-- The decoded conf state's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem csDecodeC_uf {bs : List w8} {c : CSC} (h : csDecodeC bs = some c) :
    ufWire csSchema c.uf := by
  unfold csDecodeC csDecodeInto at h
  cases hd : Wire.decode csSchema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.bind_some] at h
    cases hf : q.1.foldlM csApplyK csEmpty with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      simpa [csEmpty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

/-! ### Packed varints -/

/-- The count loop's step (`PbModelDecodeField`'s packed case): `x + 1` below a bound does not
overflow. -/
theorem sint_add_one_lt (x y : w64) (h0 : 0 ≤ sint.Z x) (h : sint.Z x < sint.Z y) :
    sint.Z (x + W64 1) = sint.Z x + 1 := by
  word

theorem packedVarints_fuel : ∀ (f1 f2 : Nat) (bs : List w8), bs.length < f1 → bs.length < f2 →
    packedVarints f1 bs = packedVarints f2 bs
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold packedVarints
    split
    · rfl
    · cases hv : Wire.readVarint bs with
      | none => rfl
      | some p =>
        obtain ⟨v, r⟩ := p
        have := Wire.readVarint_suffix hv
        simp only
        rw [packedVarints_fuel f1 f2 r (by omega) (by omega)]

/-- **The packed loop's body** (`PbModelDecodeField`'s loop of `ConsumeVarint`), on a non-empty input. -/
theorem packedVarints_step (bs : List w8) (hne : bs ≠ []) :
    packedVarints (bs.length + 1) bs =
      match Wire.readVarint bs with
      | none => none
      | some (v, r) => (packedVarints (r.length + 1) r).map (v :: ·) := by
  conv => lhs; unfold packedVarints
  simp only [hne, ite_false]
  cases hv : Wire.readVarint bs with
  | none => rfl
  | some p =>
    obtain ⟨v, r⟩ := p
    have := Wire.readVarint_suffix hv
    simp only
    rw [packedVarints_fuel bs.length (r.length + 1) r (by omega) (by omega)]

theorem packedVarints_length : ∀ (f : Nat) (bs : List w8) (ns : List Nat),
    packedVarints f bs = some ns → ns.length ≤ bs.length
  | 0, _, _, h => by simp [packedVarints] at h
  | f + 1, bs, ns, h => by
    unfold packedVarints at h
    split at h
    · simp at h; subst h; simp
    · cases hv : Wire.readVarint bs with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨v, r⟩ := p
        simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨ns', h', rfl⟩ := h
        have := packedVarints_length f r ns' h'
        have := Wire.readVarint_suffix hv
        simp; omega

/-! ### `csDecStep` field by field (`PbModelDecodeField`'s cases) -/

theorem csDecStep_known (c : CSC) (num wt : Nat) (bs : List w8) (h : Wire.known csSchema num wt = true) :
    csDecStep c num wt bs =
      (Wire.readKnown wt bs).bind fun q => (csApplyK c (num, q.1)).map fun c' => (c', q.2) := by
  unfold csDecStep; simp only [h, ite_true]

theorem csDecStep_voters0 (c : CSC) (bs : List w8) :
    csDecStep c 1 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with voters := c.voters ++ [BitVec.ofNat 64 q.1] }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readVarint bs <;> simp [csApplyK, csRep]

theorem csDecStep_learners0 (c : CSC) (bs : List w8) :
    csDecStep c 2 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with learners := c.learners ++ [BitVec.ofNat 64 q.1] }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readVarint bs <;> simp [csApplyK, csRep]

theorem csDecStep_votersOutgoing0 (c : CSC) (bs : List w8) :
    csDecStep c 3 0 bs =
      (Wire.readVarint bs).map fun q =>
        ({ c with votersOutgoing := c.votersOutgoing ++ [BitVec.ofNat 64 q.1] }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readVarint bs <;> simp [csApplyK, csRep]

theorem csDecStep_learnersNext0 (c : CSC) (bs : List w8) :
    csDecStep c 4 0 bs =
      (Wire.readVarint bs).map fun q =>
        ({ c with learnersNext := c.learnersNext ++ [BitVec.ofNat 64 q.1] }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readVarint bs <;> simp [csApplyK, csRep]

theorem csDecStep_voters2 (c : CSC) (bs : List w8) :
    csDecStep c 1 2 bs =
      (Wire.readLen bs).bind fun q => (packedVarints (q.1.length + 1) q.1).map fun ns =>
        ({ c with voters := c.voters ++ ns.map (BitVec.ofNat 64) }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readLen bs with
  | none => rfl
  | some q => simp [csApplyK, csRep, Option.map_map, Function.comp_def]

theorem csDecStep_learners2 (c : CSC) (bs : List w8) :
    csDecStep c 2 2 bs =
      (Wire.readLen bs).bind fun q => (packedVarints (q.1.length + 1) q.1).map fun ns =>
        ({ c with learners := c.learners ++ ns.map (BitVec.ofNat 64) }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readLen bs with
  | none => rfl
  | some q => simp [csApplyK, csRep, Option.map_map, Function.comp_def]

theorem csDecStep_votersOutgoing2 (c : CSC) (bs : List w8) :
    csDecStep c 3 2 bs =
      (Wire.readLen bs).bind fun q => (packedVarints (q.1.length + 1) q.1).map fun ns =>
        ({ c with votersOutgoing := c.votersOutgoing ++ ns.map (BitVec.ofNat 64) }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readLen bs with
  | none => rfl
  | some q => simp [csApplyK, csRep, Option.map_map, Function.comp_def]

theorem csDecStep_learnersNext2 (c : CSC) (bs : List w8) :
    csDecStep c 4 2 bs =
      (Wire.readLen bs).bind fun q => (packedVarints (q.1.length + 1) q.1).map fun ns =>
        ({ c with learnersNext := c.learnersNext ++ ns.map (BitVec.ofNat 64) }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readLen bs with
  | none => rfl
  | some q => simp [csApplyK, csRep, Option.map_map, Function.comp_def]

theorem csDecStep_autoLeave (c : CSC) (bs : List w8) :
    csDecStep c 5 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with autoLeave := some (q.1 != 0) }, q.2) := by
  rw [csDecStep_known _ _ _ _ (by decide)]
  simp only [Wire.readKnown]
  cases h : Wire.readVarint bs <;> simp [csApplyK, Wire.lastVarint]

/-- **A record adds at most as many values as it has bytes.** -/
theorem csDecStep_len {c c' : CSC} {num wt : Nat} {bs r : List w8}
    (h : csDecStep c num wt bs = some (c', r)) : csLen c' + r.length ≤ csLen c + bs.length := by
  unfold csDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      obtain ⟨v, r0⟩ := q
      have hs := Wire.readKnown_suffix hk
      cases ha : csApplyK c (num, v) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv : ∀ bs', v = .len bs' → bs'.length < bs.length - r0.length := by
          intro bs' hv; subst hv
          have h2 : Wire.readLen bs = some (bs', r0) := by
            unfold Wire.readKnown at hk
            split at hk <;> simp at hk <;> simpa using hk
          obtain ⟨m, rr, hrv, hm, hb, hr⟩ := Wire.readLen_some h2
          have := Wire.readVarint_suffix hrv
          subst hb hr
          simp only [List.length_take, List.length_drop]; omega
        have hrep : ∀ xs ys, csRep xs v = some ys → ys.length ≤ xs.length + (bs.length - r0.length) := by
          intro xs ys hr
          cases v with
          | varint n => simp [csRep] at hr; subst hr; simp; omega
          | len bs' =>
            simp only [csRep, Option.map_eq_some_iff] at hr
            obtain ⟨ns, hns, rfl⟩ := hr
            have := packedVarints_length _ _ _ hns
            have := hv bs' rfl
            simp; omega
          | _ => simp [csRep] at hr; subst hr; omega
        unfold csApplyK at ha
        unfold csLen
        repeat' split at ha
        all_goals first
          | (simp only [Option.map_eq_some_iff] at ha
             obtain ⟨xs, hxs, rfl⟩ := ha
             have := hrep _ _ hxs
             simp only; omega)
          | (simp only [Option.some.injEq] at ha; subst ha; simp only; omega)
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hk
      unfold csLen; simp only; omega

end pure

/-! ## The conf state while it is decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*raftpb.ConfState` at `l` holding `c` while it is decoded**, owned whole: each list with
its capacity, `AutoLeave`'s cell, the unknown fields with their capacity; also what
`PbModelUnmarshal` leaves. -/
def csDecSt (l : Loc) (c : CSC) : IProp GF :=
  iprop(∃ v : raftpb.ConfState,
    l ↦ v ∗
    v.Voters' ↦* c.voters ∗ ownSliceCap w64 v.Voters' (DFrac.own 1) ∗
    v.Learners' ↦* c.learners ∗ ownSliceCap w64 v.Learners' (DFrac.own 1) ∗
    v.VotersOutgoing' ↦* c.votersOutgoing ∗ ownSliceCap w64 v.VotersOutgoing' (DFrac.own 1) ∗
    v.LearnersNext' ↦* c.learnersNext ∗ ownSliceCap w64 v.LearnersNext' (DFrac.own 1) ∗
    PbDec.cellOwn v.AutoLeave' c.autoLeave ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty `ConfState`, from a zero struct. -/
theorem csDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.ConfState) : IProp GF) ⊢ csDecSt l csEmpty := by
  iintro Hl
  unfold csDecSt
  iexists _
  iframe Hl
  simp only [csEmpty, PbDec.cellOwn]
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

end defs

end EtcdGrove
end Perennial
