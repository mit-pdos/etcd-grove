/-
**Decoding into a `walpb.Snapshot`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (#37
stage S3d): the vocabulary of their specs, in the WAL's (`WalEnc.WalSnapC`, `snapOwnC`), as raft's
`SnapshotMetadata`'s (`Proof/go_etcd_io/raft/v3/PbSnapDec.lean`), whose fields it has under other
numbers.

- `wsnapDecodeInto cd c bs`: `Wire.lean`'s decoder (`Wire.decode walSnapSchema`) merged into a snapshot
  holding `c`: `index` 1 and `term` 2 the last varint, each `conf_state` record (3) decoded into the
  conf state it holds (a fresh empty one if nil) by raft's `csDecodeInto` (the content as raft's `CSC`,
  `WalCsC.toCSC`/`ofCSC`), at depth `cd` (`none` at 0); the unknown fields appended as the decoder
  leaves them; `wsnapDecodeC bs` from the empty snapshot (`proto.Unmarshal`, the conf state at 9999).
  (As `raftpb.HardState`'s, the registered instance's decoder `snapDecode` is still opaque, its round
  trip the axiom `snapEncC_ok`: `wsnapDecodeC` is not related to it here.)
- `wsnapDecStep cd c num wt bs`: one record's value (`PbModelDecodeField`), after its tag;
  `wsnapDecodeInto_step` the decoder's loop body over it.
- `wsnapLen c`: the conf state's `csLen` (0 if none), the bound `ConfState.PbModelDecode` needs.
- `wsnapDecSt l c`: a `*walpb.Snapshot` at `l` holding `c` while it is decoded, owned whole (its cells,
  the conf state at raft's decoding state `csDecSt`, the unknown fields with their capacity);
  `wsnapDecSt_freeze` makes it the decoded object of the registered instance (`pbSnapC`'s `decC`,
  `snapOwnC`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDec
public import Proof.go_etcd_io.raft.v3.PbSnapDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.wal go_etcd_io.raft.v3 PbDec WalEnc

section pure

/-- A raft `CSC` as the WAL's conf state content. -/
def WalEnc.WalCsC.ofCSC (c : CSC) : WalCsC :=
  ⟨c.voters, c.learners, c.votersOutgoing, c.learnersNext, c.autoLeave, c.uf⟩

/-- The WAL's conf state content as raft's `CSC`. -/
def WalEnc.WalCsC.toCSC (c : WalCsC) : CSC :=
  ⟨c.voters, c.learners, c.votersOutgoing, c.learnersNext, c.autoLeave, c.uf⟩

@[simp] theorem WalEnc.WalCsC.toCSC_ofCSC (c : CSC) : (WalCsC.ofCSC c).toCSC = c := rfl

/-- The snapshot's conf state as raft's `CSC`. -/
def WalEnc.WalSnapC.csC (c : WalSnapC) : Option CSC := c.confState.map WalCsC.toCSC

/-- A known record's value written into the metadata, its conf state decoded at depth `cd`
(`PbModelDecodeField`'s known cases): `none` where the conf state does not decode. -/
def wsnapApplyK (cd : Nat) (c : WalSnapC) (pr : Nat × Wire.FVal) : Option WalSnapC :=
  if pr.1 = 3 then
    match pr.2 with
    | .len bs =>
      if cd = 0 then none
      else (csDecodeInto (c.csC.getD csEmpty) bs).map fun cs => { c with confState := some (WalCsC.ofCSC cs) }
    | _ => some c
  else
    some { c with
      index := ((Wire.lastVarint [pr] 1).map (BitVec.ofNat 64)).or c.index
      term := ((Wire.lastVarint [pr] 2).map (BitVec.ofNat 64)).or c.term }

/-- **`bs` decoded into a `walpb.Snapshot` holding `c`**, its conf state at depth `cd` (merging),
or `none` where it errs. -/
def wsnapDecodeInto (cd : Nat) (c : WalSnapC) (bs : List w8) : Option WalSnapC :=
  (Wire.decode walSnapSchema bs).bind fun pr =>
    (pr.1.foldlM (wsnapApplyK cd) c).map fun c' => { c' with uf := c.uf ++ pr.2 }

/-- The empty `walpb.Snapshot`. -/
def wsnapEmpty : WalSnapC := ⟨none, none, none, []⟩

/-- **`proto.Unmarshal` into a `walpb.Snapshot`** (its conf state at 9999): what it then holds
exactly, or `none` where it returns an error. -/
def wsnapDecodeC (bs : List w8) : Option WalSnapC := wsnapDecodeInto 9999 wsnapEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`, the
conf state at depth `cd`). -/
def wsnapDecStep (cd : Nat) (c : WalSnapC) (num wt : Nat) (bs : List w8) :
    Option (WalSnapC × List w8) :=
  if Wire.known walSnapSchema num wt then
    (Wire.readKnown wt bs).bind fun q => (wsnapApplyK cd c (num, q.1)).map fun c' => (c', q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- The nested conf state's lists' lengths (0 if none). -/
def wsnapLen (c : WalSnapC) : Nat := csLen (c.csC.getD csEmpty)

theorem wsnapApplyK_uf {cd : Nat} {c c' : WalSnapC} {pr : Nat × Wire.FVal}
    (h : wsnapApplyK cd c pr = some c') : c'.uf = c.uf := by
  unfold wsnapApplyK at h
  split at h
  · split at h
    · split at h
      · simp at h
      · simp at h
        obtain ⟨a, -, rfl⟩ := h; rfl
    · simp at h; subst h; rfl
  · simp at h; subst h; rfl

theorem wsnapApplyK_withUf (cd : Nat) (c : WalSnapC) (u : List w8) (pr : Nat × Wire.FVal) :
    wsnapApplyK cd { c with uf := u } pr = (wsnapApplyK cd c pr).map fun c' => { c' with uf := u } := by
  unfold wsnapApplyK
  simp only [WalSnapC.csC]
  split
  · split
    · split
      · rfl
      · cases csDecodeInto _ _ <;> rfl
    · rfl
  · rfl

theorem foldlM_wsnapApplyK_uf (cd : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : WalSnapC) (u : List w8),
    ks.foldlM (wsnapApplyK cd) { c with uf := u } =
      (ks.foldlM (wsnapApplyK cd) c).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    rw [List.foldlM_cons, List.foldlM_cons, wsnapApplyK_withUf]
    cases h : wsnapApplyK cd c q with
    | none => rfl
    | some c1 => simp only [Option.map_some, optBind_some]; exact ih c1 u

theorem wsnapDecodeInto_nil (cd : Nat) (c : WalSnapC) : wsnapDecodeInto cd c [] = some c := by
  simp [wsnapDecodeInto, Wire.decode_nil]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem wsnapDecodeInto_step (cd : Nat) (c : WalSnapC) (bs : List w8) (hne : bs ≠ []) :
    wsnapDecodeInto cd c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match wsnapDecStep cd c num wt r with
          | none => none
          | some (c', r') => wsnapDecodeInto cd c' r' := by
  unfold wsnapDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold wsnapDecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.bind_some]
        cases ha : wsnapApplyK cd c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode walSnapSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_none,
              Option.map_none]
        | some c1 =>
          have hu := wsnapApplyK_uf ha
          simp only [Option.map_some]
          cases hd : Wire.decode walSnapSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, List.foldlM_cons, ha, optBind_some, hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode walSnapSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [foldlM_wsnapApplyK_uf cd p.1 c (c.uf ++ Wire.tag num wt ++ List.take (r.length - r'.length) r),
            Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

theorem known_wsnap (num wt : Nat) :
    Wire.known walSnapSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2) := by
  simp only [Wire.known, walSnapSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem wsnapDecStep_confState (cd : Nat) (c : WalSnapC) (bs : List w8) :
    wsnapDecStep cd c 3 2 bs =
      (Wire.readLen bs).bind fun q =>
        if cd = 0 then none
        else (csDecodeInto (c.csC.getD csEmpty) q.1).map fun cs =>
          ({ c with confState := some (WalCsC.ofCSC cs) }, q.2) := by
  unfold wsnapDecStep
  simp only [show Wire.known walSnapSchema 3 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some, wsnapApplyK, ite_true]
    split
    · rfl
    · cases csDecodeInto _ q.1 <;> rfl

theorem wsnapDecStep_index (cd : Nat) (c : WalSnapC) (bs : List w8) :
    wsnapDecStep cd c 1 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with index := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold wsnapDecStep
  simp only [show Wire.known walSnapSchema 1 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [wsnapApplyK, Wire.lastVarint]

theorem wsnapDecStep_term (cd : Nat) (c : WalSnapC) (bs : List w8) :
    wsnapDecStep cd c 2 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with term := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold wsnapDecStep
  simp only [show Wire.known walSnapSchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [wsnapApplyK, Wire.lastVarint]

theorem wsnapDecStep_unknown (cd : Nat) (c : WalSnapC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2))) :
    wsnapDecStep cd c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold wsnapDecStep
  have : Wire.known walSnapSchema num wt = false := by
    cases hk : Wire.known walSnapSchema num wt
    · rfl
    · exact absurd ((known_wsnap num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `wsnapDecStep` leaves is a suffix of its input. -/
theorem wsnapDecStep_drop {cd : Nat} {c c' : WalSnapC} {num wt : Nat} {bs r : List w8}
    (h : wsnapDecStep cd c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold wsnapDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      cases ha : wsnapApplyK cd c (num, q.1) with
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
theorem wsnapDecStep_len {cd : Nat} {c c' : WalSnapC} {num wt : Nat} {bs r : List w8}
    (h : wsnapDecStep cd c num wt bs = some (c', r)) : wsnapLen c' + r.length ≤ wsnapLen c + bs.length := by
  unfold wsnapDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      obtain ⟨v, r0⟩ := q
      have hs := Wire.readKnown_suffix hk
      cases ha : wsnapApplyK cd c (num, v) with
      | none => simp [hk, ha] at h
      | some c1 =>
        simp only [hk, ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold wsnapApplyK at ha
        by_cases h1 : num = 3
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
              unfold wsnapLen
              simp only [WalSnapC.csC, Option.map_some, Option.getD_some, WalCsC.toCSC_ofCSC] at hl ⊢
              omega
          | _ => simp only [Option.some.injEq] at ha; subst ha; omega
        · simp only [h1, ite_false, Option.some.injEq] at ha
          subst ha; unfold wsnapLen; simp only [WalSnapC.csC]; omega
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hk
      unfold wsnapLen; simp only [WalSnapC.csC]; omega

/-- **`wsnapDecodeInto` adds at most as many conf-state values as it has bytes.** -/
theorem wsnapDecodeInto_len (cd : Nat) : ∀ (n : Nat) (c c' : WalSnapC) (bs : List w8), bs.length ≤ n →
    wsnapDecodeInto cd c bs = some c' → wsnapLen c' ≤ wsnapLen c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro c c' bs hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [wsnapDecodeInto_nil] at h
    cases h; omega
  | succ n ih =>
    intro c c' bs hn h
    by_cases hne : bs = []
    · subst hne
      rw [wsnapDecodeInto_nil] at h
      cases h; omega
    rw [wsnapDecodeInto_step cd c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some t =>
      obtain ⟨num, wt, r⟩ := t
      rw [ht] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · cases hs : wsnapDecStep cd c num wt r with
        | none => rw [hs] at h; exact absurd h (by simp)
        | some q =>
          obtain ⟨c1, r1⟩ := q
          rw [hs] at h
          simp only at h
          have h1 := wsnapDecStep_len hs
          have h1' := (wsnapDecStep_drop hs).2
          have h2 := Wire.readTag_suffix ht
          have h3 := ih c1 c' r1 (by omega) h
          omega

/-- The decoded metadata's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem wsnapDecodeC_uf {bs : List w8} {c : WalSnapC} (h : wsnapDecodeC bs = some c) :
    ufWire walSnapSchema c.uf := by
  unfold wsnapDecodeC wsnapDecodeInto at h
  cases hd : Wire.decode walSnapSchema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (wsnapApplyK 9999) wsnapEmpty with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      simpa [wsnapEmpty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

/-- The nested conf state's unknown fields are `ufWire`. -/
def wsnapUfOk (c : WalSnapC) : Prop := ∀ cs ∈ c.confState, ufWire csSchema cs.uf

theorem wsnapApplyK_ufOk {cd : Nat} {c c' : WalSnapC} {pr : Nat × Wire.FVal}
    (h : wsnapApplyK cd c pr = some c') (hc : wsnapUfOk c) : wsnapUfOk c' := by
  unfold wsnapApplyK at h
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
        unfold WalSnapC.csC
        cases ho : c.confState with
        | none => exact ufWire_nil _
        | some c0 => exact hc c0 ho
    · simp only [Option.some.injEq] at h; subst h; exact hc
  · simp only [Option.some.injEq] at h; subst h; exact hc

/-- **A metadata decoded into keeps its conf state's unknown fields `ufWire`.** -/
theorem wsnapDecodeInto_ufOk {cd : Nat} {c c' : WalSnapC} {bs : List w8} (h : wsnapDecodeInto cd c bs = some c')
    (hc : wsnapUfOk c) : wsnapUfOk c' := by
  unfold wsnapDecodeInto at h
  cases hd : Wire.decode walSnapSchema bs with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some q =>
    rw [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (wsnapApplyK cd) c with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := foldlM_keep (wsnapApplyK cd) wsnapUfOk (fun _ _ _ e hp => wsnapApplyK_ufOk e hp) _ c c1 hf hc
      exact h1

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*walpb.Snapshot` at `l` holding `c` while it is decoded**, owned whole: its cells, its conf
state (if any) at raft's decoding state, the unknown fields with their capacity. -/
def wsnapDecSt (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(∃ v : walpb.Snapshot,
    l ↦ v ∗ recCellOwn v.Index' c.index ∗ recCellOwn v.Term' c.term ∗ csDecOpt v.ConfState' c.csC ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty snapshot, from a zero struct. -/
theorem wsnapDecSt_zero (l : Loc) :
    (l ↦ (zero_val walpb.Snapshot) : IProp GF) ⊢ wsnapDecSt l wsnapEmpty := by
  iintro Hl
  unfold wsnapDecSt
  iexists _
  iframe Hl
  simp only [wsnapEmpty, recCellOwn, csDecOpt, WalSnapC.csC, Option.map_none]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem cellOwn_eq_recCellOwn {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : PbDec.cellOwn (GF := GF) p o = recCellOwn p o := by
  cases o <;> rfl

/-- A decoded conf state, frozen into the WAL's (`walCsOwnC`): `AutoLeave`'s cell persisted, the
capacities dropped. -/
theorem csDecSt_walCsOwnC (p : Loc) (c : CSC) (hu : ufWire csSchema c.uf) :
    csDecSt (GF := GF) p c ⊢ |==> walCsOwnC p (some (WalCsC.ofCSC c)) := by
  unfold csDecSt walCsOwnC
  iintro ⟨%v, Hl, Hv, -, Hle, -, Hvo, -, Hln, -, Ha, Hu, -⟩
  rw [cellOwn_eq_recCellOwn]
  imod recCellOwn_freeze _ _ $$ Ha with Ha
  imodintro
  iexists v
  simp only [WalCsC.ofCSC]
  iframe
  ipureintro; exact hu

/-- A decoded conf state pointer, frozen into the WAL's. -/
theorem csDecOpt_walCsOwnC (p : Loc) (o : Option WalCsC) (h : ∀ w ∈ o, ufWire csSchema w.uf) :
    csDecOpt (GF := GF) p (o.map WalCsC.toCSC) ⊢ |==> walCsOwnC p o := by
  cases o with
  | none =>
    simp only [Option.map_none, csDecOpt, walCsOwnC]
    iintro %H; imodintro; ipureintro; exact H
  | some w =>
    simp only [Option.map_some, csDecOpt]
    exact csDecSt_walCsOwnC p w.toCSC (h w rfl)

/-- **The decoded snapshot, frozen into the decoded object** (`pbSnapC`'s `decC`, `snapOwnC`). -/
theorem wsnapDecSt_freeze (l : Loc) (c : WalSnapC) (hu : ufWire walSnapSchema c.uf)
    (hcu : wsnapUfOk c) : wsnapDecSt (GF := GF) l c ⊢ |==> snapOwnC l c := by
  unfold wsnapDecSt snapOwnC WalSnapC.csC
  iintro ⟨%v, Hl, Hi, Ht, Hc, Hu, -⟩
  imod recCellOwn_freeze _ _ $$ Hi with Hi
  imod recCellOwn_freeze _ _ $$ Ht with Ht
  imod csDecOpt_walCsOwnC _ _ hcu $$ Hc with Hc
  imodintro
  iexists v
  iframe
  ipureintro; exact hu

end defs

end EtcdGrove
end Perennial
