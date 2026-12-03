/-
**The S3d decoders against S1's** (#37): what the content-level decoders of `ConfState`,
`SnapshotMetadata`, `Snapshot` and `Message` (`PbConfStateDec.lean`, `PbSnapDec.lean`, `PbMsgDec.lean`)
leave, read through the getters, is S1's `csDecodeD`, `metaDecodeD`, `snapDecodeD`, `msgDecodeD`
(`PbWireRaft.lean`; `csDecodeD_eq`, `metaDecodeD_eq`, `snapDecodeD_eq`, `msgDecodeD_eq`, and
`msgDecodeRaw_eq` for `proto.Unmarshal`): each level's fold of records is S1's reading of its fields
(`foldlM_csApplyK_eq`: `repW64`'s lists; `foldlM_smApplyK_eq`, `foldlM_snapApplyK_eq`: a merged
sub-message's occurrences, `subFold`; `foldlM_msgApplyKW_eq`: the fresh entries' and responses'
occurrences, `allLen`'s `mapM`; `foldl_msgScal`: the scalars' last records), and decoding a merged
field's occurrences one after the other is decoding them merged (`foldlM_csDecodeInto`, ...,
`Wire.decodeMerged`); the responses by induction on the depth. So a message `PbModelUnmarshal` decodes
has `msgDecode`'s wire content (`msgDecOk_of_decodeC`: `pbMessageM`'s `wire`).
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgDec
public import Proof.go_etcd_io.raft.v3.PbWireRaft
public import Proof.go_etcd_io.raft.v3.PbMessage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 PbDec

/-- What a conf state's getters read. -/
def CSC.dec (c : CSC) : CSDec :=
  ⟨c.voters, c.learners, c.votersOutgoing, c.learnersNext, c.autoLeave.getD false⟩

/-- A repeated `uint64` record's values, as numbers (`repVarint`'s per record). -/
def repG : Wire.FVal → Option (List Nat)
  | .varint n => some [n]
  | .len bs => packedVarints (bs.length + 1) bs
  | _ => some []

theorem repVarint_eq (ks : List (Nat × Wire.FVal)) (num : Nat) :
    repVarint ks num =
      ((ks.filterMap fun (p : Nat × Wire.FVal) => if p.1 = num then some p.2 else none).mapM repG).map
        List.flatten := by
  unfold repVarint
  rfl

/-- A repeated `uint64` record's values. -/
def repVal (v : Wire.FVal) : Option (List w64) := (repG v).map (List.map (BitVec.ofNat 64))

theorem csRep_eq (xs : List w64) (v : Wire.FVal) : csRep xs v = (repVal v).map (xs ++ ·) := by
  cases v with
  | len bs =>
    simp only [csRep, repVal, repG, Option.map_map]
    rfl
  | _ => simp [csRep, repVal, repG]

theorem repW64_nil (n : Nat) : repW64 [] n = some [] := rfl

theorem repW64_cons (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat) :
    repW64 (p :: ks) n =
      if p.1 = n then (repVal p.2).bind fun a => (repW64 ks n).map (a ++ ·) else repW64 ks n := by
  obtain ⟨m, v⟩ := p
  unfold repW64
  rw [repVarint_eq, repVarint_eq]
  by_cases h : m = n
  · subst h
    simp only [List.filterMap_cons, ite_true, List.mapM_cons, repVal]
    cases repG v with
    | none => rfl
    | some a =>
      simp only [optBind_some, Option.map_some, Option.bind_some]
      cases (List.filterMap (fun (p : Nat × Wire.FVal) => if p.1 = m then some p.2 else none) ks).mapM
          repG with
      | none => rfl
      | some b => simp [List.flatten_cons, List.map_append]
  · simp [h]

theorem lastVarint_cons_ne (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat)
    (h : p.1 ≠ n) : Wire.lastVarint (p :: ks) n = Wire.lastVarint ks n := by
  rw [lastVarint_cons]
  have : Wire.lastVarint [p] n = none := by simp [Wire.lastVarint, h]
  rw [this]
  cases Wire.lastVarint ks n <;> rfl

/-- **The fold of `csApplyK`**: the four lists' records appended (`repW64`), `auto_leave`'s last
varint; `none` iff a packed record does not parse. -/
theorem foldlM_csApplyK_eq (ks : List (Nat × Wire.FVal)) : ∀ (c : CSC),
    ks.foldlM csApplyK c =
      (repW64 ks 1).bind fun v => (repW64 ks 2).bind fun l => (repW64 ks 3).bind fun vo =>
        (repW64 ks 4).map fun ln =>
          { c with voters := c.voters ++ v, learners := c.learners ++ l,
                   votersOutgoing := c.votersOutgoing ++ vo, learnersNext := c.learnersNext ++ ln,
                   autoLeave := ((Wire.lastVarint ks 5).map (· != 0)).or c.autoLeave } := by
  induction ks with
  | nil => intro c; simp [repW64_nil, Wire.lastVarint]
  | cons p ks ih =>
    intro c
    obtain ⟨m, v⟩ := p
    rw [List.foldlM_cons, repW64_cons, repW64_cons, repW64_cons, repW64_cons]
    by_cases h1 : m = 1
    · subst h1
      simp only [csApplyK, ite_true, csRep_eq, show (1 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide, ite_false]
      rw [lastVarint_cons_ne _ _ _ (by simp)]
      cases repVal v with
      | none => rfl
      | some a =>
        simp only [Option.map_some, optBind_some, Option.bind_some, ih]
        cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> cases repW64 ks 4 <;>
          simp [List.append_assoc]
    by_cases h2 : m = 2
    · subst h2
      simp only [csApplyK, h1, show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide,
        ite_true, ite_false, csRep_eq]
      rw [lastVarint_cons_ne _ _ _ (by simp)]
      cases repVal v with
      | none => cases repW64 ks 1 <;> rfl
      | some a =>
        simp only [Option.map_some, optBind_some, Option.bind_some, ih]
        cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> cases repW64 ks 4 <;>
          simp [List.append_assoc]
    by_cases h3 : m = 3
    · subst h3
      simp only [csApplyK, h1, h2, show (3 : Nat) ≠ 4 by decide, ite_true, ite_false, csRep_eq]
      rw [lastVarint_cons_ne _ _ _ (by simp)]
      cases repVal v with
      | none => cases repW64 ks 1 <;> cases repW64 ks 2 <;> rfl
      | some a =>
        simp only [Option.map_some, optBind_some, Option.bind_some, ih]
        cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> cases repW64 ks 4 <;>
          simp [List.append_assoc]
    by_cases h4 : m = 4
    · subst h4
      simp only [csApplyK, h1, h2, h3, ite_true, ite_false, csRep_eq]
      rw [lastVarint_cons_ne _ _ _ (by simp)]
      cases repVal v with
      | none => cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> rfl
      | some a =>
        simp only [Option.map_some, optBind_some, Option.bind_some, ih]
        cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> cases repW64 ks 4 <;>
          simp [List.append_assoc]
    · rw [lastVarint_cons (m, v) ks 5]
      simp only [csApplyK, h1, h2, h3, h4, ite_false, optBind_some, ih]
      cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> cases repW64 ks 4 <;>
        simp [map_or_or]

theorem decodeMerged_nil (s : FieldSchema) : Wire.decodeMerged s [] = some ([], []) := rfl

theorem decodeMerged_cons (s : FieldSchema) (a : List w8) (rest : List (List w8)) :
    Wire.decodeMerged s (a :: rest) =
      (Wire.decode s a).bind fun pa =>
        (Wire.decodeMerged s rest).map fun q => (pa.1 ++ q.1, pa.2 ++ q.2) := by
  unfold Wire.decodeMerged
  rw [List.mapM_cons]
  cases Wire.decode s a with
  | none => rfl
  | some pa =>
    simp only [optBind_some, Option.bind_some]
    cases rest.mapM (Wire.decode s) with
    | none => rfl
    | some ps => simp

/-- **Decoding a field's occurrences one after the other is decoding them merged.** -/
theorem foldlM_csDecodeInto (parts : List (List w8)) : ∀ (c : CSC),
    parts.foldlM csDecodeInto c =
      (Wire.decodeMerged csSchema parts).bind fun p =>
        (p.1.foldlM csApplyK c).map fun c' => { c' with uf := c.uf ++ p.2 } := by
  induction parts with
  | nil => intro c; simp [decodeMerged_nil]
  | cons a rest ih =>
    intro c
    rw [List.foldlM_cons, decodeMerged_cons]
    have e : csDecodeInto c a = (Wire.decode csSchema a).bind fun pr =>
        (pr.1.foldlM (csApplyK) c).map fun c' => { c' with uf := c.uf ++ pr.2 } := rfl
    rw [e]
    cases Wire.decode csSchema a with
    | none => rfl
    | some pa =>
      simp only [Option.bind_some]
      cases hf : pa.1.foldlM csApplyK c with
      | none =>
        simp only [Option.map_none, optBind_none]
        cases Wire.decodeMerged csSchema rest with
        | none => rfl
        | some q => simp [List.foldlM_append, hf]
      | some c1 =>
        simp only [Option.map_some, optBind_some]
        rw [ih]
        cases Wire.decodeMerged csSchema rest with
        | none => rfl
        | some q =>
          simp only [Option.bind_some, Option.map_some, List.foldlM_append, hf, optBind_some]
          rw [foldlM_csApplyK_uf, Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

/-- **`ConfState`'s decoder, read through the getters, is S1's `csDecodeD`** on a non-empty list of
occurrences at a non-zero depth. -/
theorem csDecodeD_eq (d : Nat) (parts : List (List w8)) (hp : parts ≠ []) (hd : d ≠ 0) :
    csDecodeD d parts = (parts.foldlM csDecodeInto csEmpty).map CSC.dec := by
  unfold csDecodeD
  simp only [hp, hd, ite_false]
  rw [foldlM_csDecodeInto]
  cases Wire.decodeMerged csSchema parts with
  | none => rfl
  | some q =>
    obtain ⟨ks, uf⟩ := q
    simp only [Option.bind_some]
    rw [foldlM_csApplyK_eq]
    cases repW64 ks 1 <;> cases repW64 ks 2 <;> cases repW64 ks 3 <;> cases repW64 ks 4 <;>
      simp only [Option.bind_some, Option.bind_none, Option.map_some,
        Option.map_none]
    simp only [CSC.dec, csEmpty, List.nil_append, lastBool, Option.some.injEq]
    cases Wire.lastVarint ks 5 <;> rfl

/-! ## `SnapshotMetadata` and `Snapshot` -/

section snap
variable [GooseExts]

/-- What a metadata's getters read (a nil conf state as the zero one). -/
def SnapMetaC.dec (m : SnapMetaC) : MetaDec :=
  ⟨(m.confState.map CSC.dec).getD csDecZero, m.index.getD 0, m.term.getD 0⟩

/-- What a snapshot's getters read (a nil metadata as the zero one). -/
def SnapC.dec (s : SnapC) : SnapDec :=
  ⟨s.data.getD [], (s.metadata.map SnapMetaC.dec).getD metaDecZero⟩

/-- A merged sub-message field's occurrences decoded into what the field holds, at depth `cd`
(`none` at 0 if there is any). -/
def subFold {α : Type} (dec : α → List w8 → Option α) (empty : α) (cd : Nat) (parts : List (List w8))
    (o : Option α) : Option (Option α) :=
  if parts = [] then some o else if cd = 0 then none else (parts.foldlM dec (o.getD empty)).map some

theorem subFold_cons {α : Type} (dec : α → List w8 → Option α) (empty : α) (cd : Nat) (bs : List w8)
    (rest : List (List w8)) (o : Option α) (hcd : cd ≠ 0) :
    subFold dec empty cd (bs :: rest) o =
      (dec (o.getD empty) bs).bind fun a => subFold dec empty cd rest (some a) := by
  unfold subFold
  simp only [List.cons_ne_nil, ite_false, hcd, List.foldlM_cons, Option.getD_some]
  cases dec (o.getD empty) bs with
  | none => rfl
  | some a =>
    simp only [optBind_some, Option.bind_some]
    by_cases hr : rest = []
    · subst hr; simp
    · simp [hr]

theorem allLen_cons_ne (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat) (h : p.1 ≠ n) :
    Wire.allLen (p :: ks) n = Wire.allLen ks n := by
  simp [Wire.allLen, h]

theorem allLen_cons_len (bs : List w8) (ks : List (Nat × Wire.FVal)) (n : Nat) :
    Wire.allLen ((n, .len bs) :: ks) n = bs :: Wire.allLen ks n := by
  simp [Wire.allLen]

theorem allLen_cons_notlen (v : Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat)
    (h : ∀ bs, v ≠ .len bs) : Wire.allLen ((n, v) :: ks) n = Wire.allLen ks n := by
  cases v <;> simp_all [Wire.allLen]

theorem lastLen_cons_ne (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat)
    (h : p.1 ≠ n) : Wire.lastLen (p :: ks) n = Wire.lastLen ks n := by
  rw [lastLen_cons]
  have : Wire.lastLen [p] n = none := by simp [Wire.lastLen, h]
  rw [this]
  cases Wire.lastLen ks n <;> rfl

/-- **The fold of `smApplyK`**: the conf state's occurrences merged (`subFold`), `index`'s and
`term`'s last varints. -/
theorem foldlM_smApplyK_eq (cd : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : SnapMetaC),
    ks.foldlM (smApplyK cd) c =
      (subFold csDecodeInto csEmpty cd (Wire.allLen ks 1) c.confState).map fun cso =>
        { c with confState := cso,
                 index := ((Wire.lastVarint ks 2).map (BitVec.ofNat 64)).or c.index,
                 term := ((Wire.lastVarint ks 3).map (BitVec.ofNat 64)).or c.term } := by
  induction ks with
  | nil => intro c; simp [subFold, Wire.allLen, Wire.lastVarint]
  | cons p ks ih =>
    intro c
    obtain ⟨m, v⟩ := p
    rw [List.foldlM_cons]
    by_cases h1 : m = 1
    · subst h1
      rw [lastVarint_cons_ne _ _ _ (by simp), lastVarint_cons_ne _ _ _ (by simp)]
      by_cases hv : ∃ bs, v = .len bs
      · obtain ⟨bs, rfl⟩ := hv
        rw [allLen_cons_len]
        by_cases hcd : cd = 0
        · simp [smApplyK, hcd, subFold]
        · rw [subFold_cons _ _ _ _ _ _ hcd]
          simp only [smApplyK, ite_true, hcd, ite_false]
          cases csDecodeInto (c.confState.getD csEmpty) bs with
          | none => rfl
          | some cs =>
            simp only [Option.map_some, optBind_some, Option.bind_some, ih]
      · have hv' : ∀ bs, v ≠ .len bs := fun bs h => hv ⟨bs, h⟩
        rw [allLen_cons_notlen _ _ _ hv']
        have : smApplyK cd c (1, v) = some c := by
          cases v with
          | len bs => exact absurd rfl (hv' bs)
          | _ => simp [smApplyK]
        rw [this, optBind_some, ih]
    · rw [allLen_cons_ne _ _ _ h1, lastVarint_cons (m, v) ks 2, lastVarint_cons (m, v) ks 3]
      simp only [smApplyK, h1, ite_false, optBind_some, ih]
      cases subFold csDecodeInto csEmpty cd (Wire.allLen ks 1) c.confState with
      | none => rfl
      | some cso => simp [map_or_or]

theorem foldlM_smDecodeInto (cd : Nat) (parts : List (List w8)) : ∀ (c : SnapMetaC),
    parts.foldlM (smDecodeInto cd) c =
      (Wire.decodeMerged metaSchema parts).bind fun p =>
        (p.1.foldlM (smApplyK cd) c).map fun c' => { c' with uf := c.uf ++ p.2 } := by
  induction parts with
  | nil => intro c; simp [decodeMerged_nil]
  | cons a rest ih =>
    intro c
    rw [List.foldlM_cons, decodeMerged_cons]
    have e : smDecodeInto cd c a = (Wire.decode metaSchema a).bind fun pr =>
        (pr.1.foldlM (smApplyK cd) c).map fun c' => { c' with uf := c.uf ++ pr.2 } := rfl
    rw [e]
    cases Wire.decode metaSchema a with
    | none => rfl
    | some pa =>
      simp only [Option.bind_some]
      cases hf : pa.1.foldlM (smApplyK cd) c with
      | none =>
        simp only [Option.map_none, optBind_none]
        cases Wire.decodeMerged metaSchema rest with
        | none => rfl
        | some q => simp [List.foldlM_append, hf]
      | some c1 =>
        simp only [Option.map_some, optBind_some]
        rw [ih]
        cases Wire.decodeMerged metaSchema rest with
        | none => rfl
        | some q =>
          simp only [Option.bind_some, Option.map_some, List.foldlM_append, hf, optBind_some]
          rw [foldlM_smApplyK_uf, Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

/-- **`SnapshotMetadata`'s decoder, read through the getters, is S1's `metaDecodeD`** on a non-empty
list of occurrences at a non-zero depth (its conf state at `d - 1`). -/
theorem metaDecodeD_eq (d : Nat) (parts : List (List w8)) (hp : parts ≠ []) (hd : d ≠ 0) :
    metaDecodeD d parts = (parts.foldlM (smDecodeInto (d - 1)) smEmpty).map SnapMetaC.dec := by
  unfold metaDecodeD
  simp only [hp, hd, ite_false]
  rw [foldlM_smDecodeInto]
  cases Wire.decodeMerged metaSchema parts with
  | none => rfl
  | some q =>
    obtain ⟨ks, uf⟩ := q
    simp only [Option.bind_some]
    rw [foldlM_smApplyK_eq]
    unfold subFold
    have e0 : (smEmpty : SnapMetaC).confState.getD csEmpty = csEmpty := rfl
    by_cases ha : Wire.allLen ks 1 = []
    · rw [ha]
      simp only [csDecodeD, ite_true, Option.map_some, SnapMetaC.dec, smEmpty, Option.some.injEq]
      cases Wire.lastVarint ks 2 <;> cases Wire.lastVarint ks 3 <;> rfl
    · by_cases hd1 : d - 1 = 0
      · simp [csDecodeD, ha, hd1]
      · simp only [ha, hd1, ite_false, Option.map_map, e0]
        rw [csDecodeD_eq _ _ ha hd1]
        cases (Wire.allLen ks 1).foldlM csDecodeInto csEmpty with
        | none => rfl
        | some cs =>
          simp only [Option.map_some, Function.comp, SnapMetaC.dec, smEmpty, Option.some.injEq]
          cases Wire.lastVarint ks 2 <;> cases Wire.lastVarint ks 3 <;> rfl

/-- **The fold of `snapApplyK`**: the metadata's occurrences merged (`subFold`), `data`'s last
record. -/
theorem foldlM_snapApplyK_eq (cd : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : SnapC),
    ks.foldlM (snapApplyK cd) c =
      (subFold (smDecodeInto (cd - 1)) smEmpty cd (Wire.allLen ks 2) c.metadata).map fun mo =>
        { c with metadata := mo, data := (Wire.lastLen ks 1).or c.data } := by
  induction ks with
  | nil => intro c; simp [subFold, Wire.allLen, Wire.lastLen]
  | cons p ks ih =>
    intro c
    obtain ⟨m, v⟩ := p
    rw [List.foldlM_cons]
    by_cases h2 : m = 2
    · subst h2
      rw [lastLen_cons_ne _ _ _ (by simp)]
      by_cases hv : ∃ bs, v = .len bs
      · obtain ⟨bs, rfl⟩ := hv
        rw [allLen_cons_len]
        by_cases hcd : cd = 0
        · simp [snapApplyK, hcd, subFold]
        · rw [subFold_cons _ _ _ _ _ _ hcd]
          simp only [snapApplyK, ite_true, hcd, ite_false]
          cases smDecodeInto (cd - 1) (c.metadata.getD smEmpty) bs with
          | none => rfl
          | some m =>
            simp only [Option.map_some, optBind_some, Option.bind_some, ih]
      · have hv' : ∀ bs, v ≠ .len bs := fun bs h => hv ⟨bs, h⟩
        rw [allLen_cons_notlen _ _ _ hv']
        have : snapApplyK cd c (2, v) = some c := by
          cases v with
          | len bs => exact absurd rfl (hv' bs)
          | _ => simp [snapApplyK]
        rw [this, optBind_some, ih]
    · rw [allLen_cons_ne _ _ _ h2, lastLen_cons (m, v) ks 1]
      simp only [snapApplyK, h2, ite_false, optBind_some, ih]
      cases subFold (smDecodeInto (cd - 1)) smEmpty cd (Wire.allLen ks 2) c.metadata with
      | none => rfl
      | some mo => simp [or_or]

theorem foldlM_snapDecodeInto (cd : Nat) (parts : List (List w8)) : ∀ (c : SnapC),
    parts.foldlM (snapDecodeInto cd) c =
      (Wire.decodeMerged snapSchema parts).bind fun p =>
        (p.1.foldlM (snapApplyK cd) c).map fun c' => { c' with uf := c.uf ++ p.2 } := by
  induction parts with
  | nil => intro c; simp [decodeMerged_nil]
  | cons a rest ih =>
    intro c
    rw [List.foldlM_cons, decodeMerged_cons]
    have e : snapDecodeInto cd c a = (Wire.decode snapSchema a).bind fun pr =>
        (pr.1.foldlM (snapApplyK cd) c).map fun c' => { c' with uf := c.uf ++ pr.2 } := rfl
    rw [e]
    cases Wire.decode snapSchema a with
    | none => rfl
    | some pa =>
      simp only [Option.bind_some]
      cases hf : pa.1.foldlM (snapApplyK cd) c with
      | none =>
        simp only [Option.map_none, optBind_none]
        cases Wire.decodeMerged snapSchema rest with
        | none => rfl
        | some q => simp [List.foldlM_append, hf]
      | some c1 =>
        simp only [Option.map_some, optBind_some]
        rw [ih]
        cases Wire.decodeMerged snapSchema rest with
        | none => rfl
        | some q =>
          simp only [Option.bind_some, Option.map_some, List.foldlM_append, hf, optBind_some]
          rw [foldlM_snapApplyK_uf, Option.map_map]
          congr 1
          funext c'
          simp [List.append_assoc]

/-- **`Snapshot`'s decoder, read through the getters, is S1's `snapDecodeD`** on a non-empty list of
occurrences at a non-zero depth (its metadata at `d - 1`). -/
theorem snapDecodeD_eq (d : Nat) (parts : List (List w8)) (hp : parts ≠ []) (hd : d ≠ 0) :
    snapDecodeD d parts = (parts.foldlM (snapDecodeInto (d - 1)) snapEmpty).map fun s => some s.dec := by
  unfold snapDecodeD
  simp only [hp, hd, ite_false]
  rw [foldlM_snapDecodeInto]
  cases Wire.decodeMerged snapSchema parts with
  | none => rfl
  | some q =>
    obtain ⟨ks, uf⟩ := q
    simp only [Option.bind_some]
    rw [foldlM_snapApplyK_eq]
    unfold subFold
    have e0 : (snapEmpty : SnapC).metadata.getD smEmpty = smEmpty := rfl
    by_cases ha : Wire.allLen ks 2 = []
    · rw [ha]
      simp only [metaDecodeD, ite_true, Option.map_some, SnapC.dec, snapEmpty, Option.some.injEq]
      cases Wire.lastLen ks 1 <;> rfl
    · by_cases hd1 : d - 1 = 0
      · simp [metaDecodeD, ha, hd1]
      · simp only [ha, hd1, ite_false, Option.map_map, e0]
        rw [metaDecodeD_eq _ _ ha hd1]
        cases (Wire.allLen ks 2).foldlM (smDecodeInto (d - 1 - 1)) smEmpty with
        | none => rfl
        | some m =>
          simp only [Option.map_some, Function.comp, SnapC.dec, snapEmpty, Option.some.injEq]
          cases Wire.lastLen ks 1 <;> rfl

end snap

/-! ## `Message` -/

section msg
variable [GooseExts]

/-- What an entry's getters read (`entDecodeRaw`'s tuple). -/
def EntryC.dec4 (e : EntryC) : w64 × w64 × w32 × List w8 :=
  (e.term.getD 0, e.index.getD 0, e.type.getD 0, e.data.getD [])

/-- **What a decoded message's getters read**, and how many responses it has. -/
def MsgT.dec (t : MsgT) : MsgDec :=
  ⟨t.f.type.getD 0, t.f.to.getD 0, t.f.frm.getD 0, t.f.term.getD 0, t.f.logTerm.getD 0,
    t.f.index.getD 0, t.f.entries.map EntryC.dec4, t.f.commit.getD 0, t.f.snapshot.map SnapC.dec,
    t.f.reject.getD false, t.f.rejectHint.getD 0, t.f.context.getD [], t.f.vote.getD 0,
    t.resps.length⟩

theorem mapM_map_eq {α β γ : Type} (g : α → Option β) (h : β → γ) : ∀ xs : List α,
    xs.mapM (fun b => (g b).map h) = (xs.mapM g).map (List.map h)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons, mapM_map_eq g h xs]
    cases g x with
    | none => rfl
    | some y =>
      simp only [Option.map_some, optBind_some]
      cases xs.mapM g <;> rfl

/-- The scalar fields' fold, field by field: a scalar's last varint record (if any), else what it
was; `Context`'s last record; nothing else changed. -/
theorem foldl_msgScal (ks : List (Nat × Wire.FVal)) : ∀ (f : MsgFC),
    (ks.foldl msgScal f).type = ((Wire.lastVarint ks 1).map (BitVec.ofNat 32)).or f.type ∧
    (ks.foldl msgScal f).to = ((Wire.lastVarint ks 2).map (BitVec.ofNat 64)).or f.to ∧
    (ks.foldl msgScal f).frm = ((Wire.lastVarint ks 3).map (BitVec.ofNat 64)).or f.frm ∧
    (ks.foldl msgScal f).term = ((Wire.lastVarint ks 4).map (BitVec.ofNat 64)).or f.term ∧
    (ks.foldl msgScal f).logTerm = ((Wire.lastVarint ks 5).map (BitVec.ofNat 64)).or f.logTerm ∧
    (ks.foldl msgScal f).index = ((Wire.lastVarint ks 6).map (BitVec.ofNat 64)).or f.index ∧
    (ks.foldl msgScal f).commit = ((Wire.lastVarint ks 8).map (BitVec.ofNat 64)).or f.commit ∧
    (ks.foldl msgScal f).reject = ((Wire.lastVarint ks 10).map (· != 0)).or f.reject ∧
    (ks.foldl msgScal f).rejectHint = ((Wire.lastVarint ks 11).map (BitVec.ofNat 64)).or f.rejectHint ∧
    (ks.foldl msgScal f).context = (Wire.lastLen ks 12).or f.context ∧
    (ks.foldl msgScal f).vote = ((Wire.lastVarint ks 13).map (BitVec.ofNat 64)).or f.vote ∧
    (ks.foldl msgScal f).entries = f.entries ∧ (ks.foldl msgScal f).snapshot = f.snapshot := by
  induction ks with
  | nil => intro f; simp [Wire.lastVarint, Wire.lastLen]
  | cons p ks ih =>
    intro f
    obtain ⟨h1, h2, h3, h4, h5, h6, h8, h10, h11, h12, h13, he, hs⟩ := ih (msgScal f p)
    rw [List.foldl_cons, h1, h2, h3, h4, h5, h6, h8, h10, h11, h12, h13, he, hs]
    simp only [msgScal, lastVarint_cons p ks, lastLen_cons p ks, map_or_or, or_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem foldl_msgScal_entries (ks : List (Nat × Wire.FVal)) (x : List EntryC) : ∀ (f : MsgFC),
    ks.foldl msgScal { f with entries := x } = { ks.foldl msgScal f with entries := x } := by
  induction ks with
  | nil => intro f; rfl
  | cons p ks ih => intro f; exact ih (msgScal f p)

theorem foldl_msgScal_snapshot (ks : List (Nat × Wire.FVal)) (x : Option SnapC) : ∀ (f : MsgFC),
    ks.foldl msgScal { f with snapshot := x } = { ks.foldl msgScal f with snapshot := x } := by
  induction ks with
  | nil => intro f; rfl
  | cons p ks ih => intro f; exact ih (msgScal f p)

/-- A record of no scalar field changes nothing. -/
theorem msgScal_id (f : MsgFC) (p : Nat × Wire.FVal) (h7 : p.1 = 7 ∨ p.1 = 9 ∨ p.1 = 14) :
    msgScal f p = f := by
  obtain ⟨m, v⟩ := p
  simp only at h7
  rcases h7 with rfl | rfl | rfl <;> simp [msgScal, Wire.lastVarint, Wire.lastLen]

/-- The entries' occurrences, each a fresh entry at depth `cd`. -/
def entsFold (cd : Nat) (parts : List (List w8)) : Option (List EntryC) :=
  parts.mapM fun b => if cd = 0 then none else entDecodeC b

/-- The responses' occurrences, each decoded by `rd` at depth `cd`. -/
def respsFold (rd : List w8 → Option MsgT) (cd : Nat) (parts : List (List w8)) : Option (List MsgT) :=
  parts.mapM fun b => if cd = 0 then none else rd b

theorem entsFold_cons (cd : Nat) (b : List w8) (bs : List (List w8)) :
    entsFold cd (b :: bs) =
      (if cd = 0 then none else entDecodeC b).bind fun e => (entsFold cd bs).map (e :: ·) := by
  unfold entsFold
  rw [List.mapM_cons]
  cases (if cd = 0 then none else entDecodeC b) with
  | none => rfl
  | some e =>
    simp only [optBind_some, Option.bind_some]
    cases bs.mapM (fun b => if cd = 0 then none else entDecodeC b) <;> rfl

theorem respsFold_cons (rd : List w8 → Option MsgT) (cd : Nat) (b : List w8) (bs : List (List w8)) :
    respsFold rd cd (b :: bs) =
      (if cd = 0 then none else rd b).bind fun r => (respsFold rd cd bs).map (r :: ·) := by
  unfold respsFold
  rw [List.mapM_cons]
  cases (if cd = 0 then none else rd b) with
  | none => rfl
  | some r =>
    simp only [optBind_some, Option.bind_some]
    cases bs.mapM (fun b => if cd = 0 then none else rd b) <;> rfl

/-- **The fold of `msgApplyKW`**: the entries' and responses' occurrences decoded and appended, the
snapshot's merged (`subFold`), the scalars' and `Context`'s last records. -/
theorem foldlM_msgApplyKW_eq (rd : List w8 → Option MsgT) (cd : Nat) (ks : List (Nat × Wire.FVal)) :
    ∀ (c : MsgT),
    ks.foldlM (msgApplyKW rd cd) c =
      (entsFold cd (Wire.allLen ks 7)).bind fun es =>
        (subFold (snapDecodeInto (cd - 1)) snapEmpty cd (Wire.allLen ks 9) c.f.snapshot).bind fun so =>
          (respsFold rd cd (Wire.allLen ks 14)).map fun rs =>
            .mk { ks.foldl msgScal c.f with entries := c.f.entries ++ es, snapshot := so }
              (c.resps ++ rs) := by
  induction ks with
  | nil =>
    intro c
    obtain ⟨f, rs⟩ := c
    simp [entsFold, respsFold, subFold, Wire.allLen]
  | cons p ks ih =>
    intro c
    obtain ⟨m, v⟩ := p
    rw [List.foldlM_cons, List.foldl_cons]
    by_cases h7 : m = 7
    · subst h7
      rw [msgScal_id _ _ (by simp), allLen_cons_ne _ _ 9 (by simp), allLen_cons_ne _ _ 14 (by simp)]
      by_cases hv : ∃ bs, v = .len bs
      · obtain ⟨bs, rfl⟩ := hv
        rw [allLen_cons_len, entsFold_cons]
        by_cases hcd : cd = 0
        · simp [msgApplyKW, hcd]
        · simp only [msgApplyKW, ite_true, hcd, ite_false]
          cases entDecodeC bs with
          | none => rfl
          | some e =>
            simp only [Option.map_some, optBind_some, Option.bind_some, ih, MsgT.f_mk, MsgT.resps_mk]
            rw [foldl_msgScal_entries]
            cases entsFold cd (Wire.allLen ks 7) with
            | none => rfl
            | some es =>
              simp only [Option.bind_some, Option.map_some]
              cases subFold (snapDecodeInto (cd - 1)) snapEmpty cd (Wire.allLen ks 9) c.f.snapshot with
              | none => rfl
              | some so =>
                simp only [Option.bind_some]
                cases respsFold rd cd (Wire.allLen ks 14) with
                | none => rfl
                | some rs => simp [List.append_assoc]
      · have hv' : ∀ bs, v ≠ .len bs := fun bs h => hv ⟨bs, h⟩
        rw [allLen_cons_notlen _ _ _ hv']
        have : msgApplyKW rd cd c (7, v) = some c := by
          cases v with
          | len bs => exact absurd rfl (hv' bs)
          | _ => simp [msgApplyKW]
        rw [this, optBind_some, ih]
    by_cases h9 : m = 9
    · subst h9
      rw [msgScal_id _ _ (by simp), allLen_cons_ne _ _ 7 (by simp), allLen_cons_ne _ _ 14 (by simp)]
      by_cases hv : ∃ bs, v = .len bs
      · obtain ⟨bs, rfl⟩ := hv
        rw [allLen_cons_len]
        by_cases hcd : cd = 0
        · simp only [msgApplyKW, show (9 : Nat) ≠ 7 by decide, ite_true, ite_false, hcd, optBind_none]
          simp only [subFold, List.cons_ne_nil, ite_false, ite_true]
          cases entsFold 0 (Wire.allLen ks 7) <;> rfl
        · rw [subFold_cons _ _ _ _ _ _ hcd]
          simp only [msgApplyKW, show (9 : Nat) ≠ 7 by decide, ite_true, ite_false, hcd]
          cases snapDecodeInto (cd - 1) (c.f.snapshot.getD snapEmpty) bs with
          | none =>
            simp only [Option.map_none, optBind_none, Option.bind_none]
            cases entsFold cd (Wire.allLen ks 7) <;> rfl
          | some s =>
            simp only [Option.map_some, optBind_some, Option.bind_some, ih, MsgT.f_mk, MsgT.resps_mk]
            rw [foldl_msgScal_snapshot]
      · have hv' : ∀ bs, v ≠ .len bs := fun bs h => hv ⟨bs, h⟩
        rw [allLen_cons_notlen _ _ _ hv']
        have : msgApplyKW rd cd c (9, v) = some c := by
          cases v with
          | len bs => exact absurd rfl (hv' bs)
          | _ => simp [msgApplyKW]
        rw [this, optBind_some, ih]
    by_cases h14 : m = 14
    · subst h14
      rw [msgScal_id _ _ (by simp), allLen_cons_ne _ _ 7 (by simp), allLen_cons_ne _ _ 9 (by simp)]
      by_cases hv : ∃ bs, v = .len bs
      · obtain ⟨bs, rfl⟩ := hv
        rw [allLen_cons_len, respsFold_cons]
        by_cases hcd : cd = 0
        · simp only [msgApplyKW, show (14 : Nat) ≠ 7 by decide, show (14 : Nat) ≠ 9 by decide,
            ite_true, ite_false, hcd, optBind_none, Option.bind_none, Option.map_none]
          cases entsFold 0 (Wire.allLen ks 7) with
          | none => rfl
          | some es =>
            simp only [Option.bind_some]
            cases subFold (snapDecodeInto (0 - 1)) snapEmpty 0 (Wire.allLen ks 9) c.f.snapshot <;> rfl
        · simp only [msgApplyKW, show (14 : Nat) ≠ 7 by decide, show (14 : Nat) ≠ 9 by decide,
            ite_true, ite_false, hcd]
          cases rd bs with
          | none =>
            simp only [Option.map_none, optBind_none, Option.bind_none]
            cases entsFold cd (Wire.allLen ks 7) with
            | none => rfl
            | some es =>
              simp only [Option.bind_some]
              cases subFold (snapDecodeInto (cd - 1)) snapEmpty cd (Wire.allLen ks 9) c.f.snapshot <;> rfl
          | some r =>
            simp only [Option.map_some, optBind_some, Option.bind_some, ih, MsgT.f_mk, MsgT.resps_mk]
            cases entsFold cd (Wire.allLen ks 7) with
            | none => rfl
            | some es =>
              simp only [Option.bind_some]
              cases subFold (snapDecodeInto (cd - 1)) snapEmpty cd (Wire.allLen ks 9) c.f.snapshot with
              | none => rfl
              | some so =>
                simp only [Option.bind_some]
                cases respsFold rd cd (Wire.allLen ks 14) with
                | none => rfl
                | some rs => simp [List.append_assoc]
      · have hv' : ∀ bs, v ≠ .len bs := fun bs h => hv ⟨bs, h⟩
        rw [allLen_cons_notlen _ _ _ hv']
        have : msgApplyKW rd cd c (14, v) = some c := by
          cases v with
          | len bs => exact absurd rfl (hv' bs)
          | _ => simp [msgApplyKW]
        rw [this, optBind_some, ih]
    · rw [allLen_cons_ne _ _ 7 h7, allLen_cons_ne _ _ 9 h9, allLen_cons_ne _ _ 14 h14]
      simp only [msgApplyKW, h7, h9, h14, ite_false, optBind_some, ih, MsgT.f_mk, MsgT.resps_mk]
      rfl

/-- An entry occurrence read through the getters (`entDecodeD`). -/
theorem entDecodeD_eq (d : Nat) (b : List w8) :
    entDecodeD d b = (if d = 0 then none else entDecodeC b).map EntryC.dec4 := by
  unfold entDecodeD
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ite_false, entDecodeRaw_eq]
    rfl

/-- **`Message`'s decoder, read through the getters, is S1's `msgDecodeD`** (its sub-messages at `d`). -/
theorem msgDecodeD_step (d : Nat)
    (hresp : ∀ b, msgDecodeD d b = (if d = 0 then none else msgRec d b).map MsgT.dec) (bs : List w8) :
    msgDecodeD (d + 1) bs = (msgDecodeInto d msgEmpty bs).map MsgT.dec := by
  unfold msgDecodeD
  rw [msgDecodeInto_eq]
  unfold msgDecodeWith
  cases hdec : Wire.decode msgSchema bs with
  | none => rfl
  | some q =>
    obtain ⟨ks, uf⟩ := q
    simp only [Option.bind_some]
    rw [foldlM_msgApplyKW_eq]
    have he : (Wire.allLen ks 7).mapM (entDecodeD d) =
        (entsFold d (Wire.allLen ks 7)).map (List.map EntryC.dec4) := by
      have hf : entDecodeD d = fun b => (if d = 0 then none else entDecodeC b).map EntryC.dec4 :=
        funext (entDecodeD_eq d)
      rw [hf]
      exact mapM_map_eq _ _ _
    have hr : (Wire.allLen ks 14).mapM (msgDecodeD d) =
        (respsFold (msgRec d) d (Wire.allLen ks 14)).map (List.map MsgT.dec) := by
      have hf : msgDecodeD d = fun b => (if d = 0 then none else msgRec d b).map MsgT.dec :=
        funext hresp
      rw [hf]
      exact mapM_map_eq _ _ _
    have hs : snapDecodeD d (Wire.allLen ks 9) =
        (subFold (snapDecodeInto (d - 1)) snapEmpty d (Wire.allLen ks 9) (msgEmpty.f.snapshot)).map
          (Option.map SnapC.dec) := by
      unfold subFold
      by_cases ha : Wire.allLen ks 9 = []
      · rw [ha]; simp [snapDecodeD, msgEmpty, msgFEmpty]
      · by_cases hd0 : d = 0
        · simp [snapDecodeD, ha, hd0]
        · simp only [ha, hd0, ite_false, Option.map_map]
          rw [snapDecodeD_eq _ _ ha hd0]
          simp [msgEmpty, msgFEmpty, Function.comp_def]
    rw [he, hr, hs]
    cases entsFold d (Wire.allLen ks 7) with
    | none => rfl
    | some es =>
      cases subFold (snapDecodeInto (d - 1)) snapEmpty d (Wire.allLen ks 9) (msgEmpty.f.snapshot) with
      | none => rfl
      | some so =>
        cases respsFold (msgRec d) d (Wire.allLen ks 14) with
        | none => rfl
        | some rs =>
          simp only [Option.map_some, Option.bind_some, Option.some.injEq]
          obtain ⟨h1, h2, h3, h4, h5, h6, h8, h10, h11, h12, h13, -, -⟩ := foldl_msgScal ks msgFEmpty
          simp only [MsgT.dec, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk, msgEmpty, h1, h2, h3, h4, h5, h6,
            h8, h10, h11, h12, h13, lastBool, List.nil_append, List.length_map]
          simp only [msgFEmpty, Option.or_none]
          refine MsgDec.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr ?_
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl⟩
          all_goals first
            | (cases Wire.lastVarint ks 1 <;> rfl)
            | (cases Wire.lastVarint ks 2 <;> rfl)
            | (cases Wire.lastVarint ks 3 <;> rfl)
            | (cases Wire.lastVarint ks 4 <;> rfl)
            | (cases Wire.lastVarint ks 5 <;> rfl)
            | (cases Wire.lastVarint ks 6 <;> rfl)
            | (cases Wire.lastVarint ks 8 <;> rfl)
            | (cases Wire.lastVarint ks 10 <;> rfl)
            | (cases Wire.lastVarint ks 11 <;> rfl)
            | (cases Wire.lastLen ks 12 <;> rfl)
            | (cases Wire.lastVarint ks 13 <;> rfl)

theorem msgDecodeD_eq : ∀ (d : Nat) (bs : List w8),
    msgDecodeD (d + 1) bs = (msgDecodeInto d msgEmpty bs).map MsgT.dec := by
  intro d
  induction d with
  | zero => exact msgDecodeD_step 0 (fun _ => rfl)
  | succ n ih =>
    refine msgDecodeD_step (n + 1) (fun b => ?_)
    simp only [Nat.succ_ne_zero, ite_false, msgRec]
    exact ih b

/-- **`proto.Unmarshal`'s `Message`, read through the getters, is `msgDecodeRaw`'s**
(`PbWireRaft.lean`), so its wire content is `msgDecode`'s. -/
theorem msgDecodeRaw_eq (bs : List w8) : msgDecodeRaw bs = (msgDecodeC bs).map MsgT.dec := by
  unfold msgDecodeRaw msgDecodeC
  exact msgDecodeD_eq 9999 bs

end msg

/-! ## The decoded message's wire content -/

section wire
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem SnapC.dec_model (s : SnapC) : s.dec.model = s.model := by
  obtain ⟨data, md, uf⟩ := s
  cases md with
  | none => rfl
  | some m =>
    obtain ⟨cs, i, t, u⟩ := m
    cases cs <;> rfl

/-- **A message decoded by `PbModelUnmarshal` is `msgDecode`'s** (`pbMessageM`'s `wire`, `MsgDecOk`):
any content whose own fields are the decoder's (`Message.PbModelUnmarshal`'s post) has the wire content
`msgDecode bs` gives. -/
theorem msgDecOk_of_decodeC {bs : List w8} {t : MsgT} (h : msgDecodeC bs = some t) (c : MsgC)
    (hc : c.f = t.f) : MsgDecOk c.model bs := by
  unfold MsgDecOk msgDecode
  rw [msgDecodeRaw_eq, h]
  simp only [Option.map_some, Option.some.injEq]
  unfold wireOf MsgC.model MsgDec.wire MsgT.dec MsgFC.msgM
  rw [hc]
  simp only [List.map_map, Option.map_map]
  congr 1
  congr 1
  funext s
  exact SnapC.dec_model s

end wire

end EtcdGrove
end Perennial
