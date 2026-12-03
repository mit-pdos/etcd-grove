/-
**Decoding a `walpb.Snapshot`, the pure decoder, and its round trip** (#37 stage S3d; split from
`PbSnapshotDec.lean` on 2026-12-03 so that `PbSnapshot.lean` defines the registered decoder `snapDecode` over
it, as `raftpb.HardState`'s `hsDecode` over `hsDecodeC`).

- `wsnapDecodeInto cd c bs`, `wsnapDecodeC bs`: `Wire.lean`'s decoder merged into a snapshot (see
  `PbSnapshotDec.lean`'s header), the conf state by raft's `csDecodeInto` over `WalCsC.toCSC`/`ofCSC`.
- `csEnc_toCSC`: the WAL's conf state encoding `csEnc` is raft's `csEncC` of the same content.
- `csDecodeInto_csEnc`: a conf state's encoding decodes back to exactly it (`Wire.decode_encode`), when its
  unknown fields are valid at `csSchema`; `wsnapDecodeC_snapEnc`: so does a snapshot's, its conf state's
  encoding below `2^64` bytes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalPbSnapWire
public import Proof.go_etcd_io.raft.v3.PbConfStateDec
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec WalEnc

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
theorem WalEnc.WalCsC.ofCSC_toCSC (c : WalCsC) : WalCsC.ofCSC c.toCSC = c := rfl

theorem WalEnc.repVarintField_eq (k : Nat) (vs : List w64) :
    repVarintField k vs = repW64Enc k vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [repVarintField, List.flatMap_cons, repW64Enc, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]
    simp [Wire.tag, uint.nat]

/-- **The WAL's conf state encoding is raft's** (`csEncC`, what `ConfState.PbModelAppend` writes). -/
theorem WalEnc.csEnc_toCSC [GooseExts] (c : WalCsC) : csEnc c = csEncC c.toCSC := by
  rw [csEncC_unfold]
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  simp only [csEnc, WalCsC.toCSC, repVarintField_eq, List.append_assoc]
  cases al with
  | none => simp [optVarintField]
  | some b => cases b <;> simp [optVarintField, Wire.tag, boolVarint]

/-! ### The round trip -/

theorem foldlM_csApplyK_voters (vs : List w64) : ∀ c : CSC,
    (vs.map fun v => (1, Wire.FVal.varint v.toNat)).foldlM csApplyK c =
      some { c with voters := c.voters ++ vs } := by
  induction vs with
  | nil => intro c; simp
  | cons v vs ih =>
    intro c
    rw [List.map_cons, List.foldlM_cons]
    simp only [csApplyK, csRep, Option.map_some]
    simp (config := { decide := true }) only [ite_true, ite_false]
    simp only [optBind_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ih]
    simp

theorem foldlM_csApplyK_learners (vs : List w64) : ∀ c : CSC,
    (vs.map fun v => (2, Wire.FVal.varint v.toNat)).foldlM csApplyK c =
      some { c with learners := c.learners ++ vs } := by
  induction vs with
  | nil => intro c; simp
  | cons v vs ih =>
    intro c
    rw [List.map_cons, List.foldlM_cons]
    simp only [csApplyK, csRep, Option.map_some]
    simp (config := { decide := true }) only [ite_true, ite_false]
    simp only [optBind_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ih]
    simp

theorem foldlM_csApplyK_votersOutgoing (vs : List w64) : ∀ c : CSC,
    (vs.map fun v => (3, Wire.FVal.varint v.toNat)).foldlM csApplyK c =
      some { c with votersOutgoing := c.votersOutgoing ++ vs } := by
  induction vs with
  | nil => intro c; simp
  | cons v vs ih =>
    intro c
    rw [List.map_cons, List.foldlM_cons]
    simp only [csApplyK, csRep, Option.map_some]
    simp (config := { decide := true }) only [ite_true, ite_false]
    simp only [optBind_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ih]
    simp

theorem foldlM_csApplyK_learnersNext (vs : List w64) : ∀ c : CSC,
    (vs.map fun v => (4, Wire.FVal.varint v.toNat)).foldlM csApplyK c =
      some { c with learnersNext := c.learnersNext ++ vs } := by
  induction vs with
  | nil => intro c; simp
  | cons v vs ih =>
    intro c
    rw [List.map_cons, List.foldlM_cons]
    simp only [csApplyK, csRep, Option.map_some]
    simp (config := { decide := true }) only [ite_true, ite_false]
    simp only [optBind_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ih]
    simp

theorem foldlM_csApplyK_csRecs (c : CSC) :
    (csRecs c.voters c.learners c.votersOutgoing c.learnersNext c.autoLeave).foldlM csApplyK csEmpty =
      some { c with uf := [] } := by
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  simp only [csRecs, List.foldlM_append, foldlM_csApplyK_voters, foldlM_csApplyK_learners,
    foldlM_csApplyK_votersOutgoing, foldlM_csApplyK_learnersNext, optBind_some, csEmpty, List.nil_append]
  cases al with
  | none => simp [Wire.optF]
  | some b => cases b <;> simp [Wire.optF, csApplyK, Wire.lastVarint, boolVarint]

theorem encFields_repVarintField (k : Nat) (vs : List w64) :
    Wire.encFields (vs.map fun v => (k, Wire.FVal.varint v.toNat)) = repVarintField k vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, Wire.encFields, ih, repVarintField, List.flatMap_cons]
    simp [Wire.record, Wire.tag, Wire.FVal.wt, Wire.FVal.payload, uint.nat]

/-- **The WAL's conf state encoding as `Wire.lean`'s** (raft's `csRecs`). -/
theorem csEnc_wire (c : WalCsC) :
    csEnc c = Wire.encode (csRecs c.voters c.learners c.votersOutgoing c.learnersNext c.autoLeave) c.uf := by
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  simp only [csEnc, Wire.encode, csRecs, Wire.encFields_append, encFields_repVarintField,
    List.append_assoc]
  cases al with
  | none => simp [optVarintField, Wire.optF, Wire.encFields]
  | some b =>
    cases b <;> simp [optVarintField, Wire.optF, Wire.encFields, Wire.record, Wire.tag, Wire.FVal.wt,
      Wire.FVal.payload, boolVarint]

/-- **A conf state's encoding decodes back to exactly it** (`Wire.decode_encode`), when its unknown fields
are valid at `csSchema`. -/
theorem csDecodeInto_csEnc (w : WalCsC) (hu : ufWire csSchema w.uf) :
    csDecodeInto csEmpty (csEnc w) = some w.toCSC := by
  have hok : ∀ p ∈ csRecs w.voters w.learners w.votersOutgoing w.learnersNext w.autoLeave,
      Wire.RecOk csSchema p := by
    intro p hp
    simp only [csRecs, List.mem_append, List.mem_map] at hp
    rcases hp with ((((⟨v, -, rfl⟩ | ⟨v, -, rfl⟩) | ⟨v, -, rfl⟩) | ⟨v, -, rfl⟩) | hp)
    · exact ⟨by simp, by simp, rfl, by simp [Wire.FVal.Fits]; omega⟩
    · exact ⟨by simp, by simp, rfl, by simp [Wire.FVal.Fits]; omega⟩
    · exact ⟨by simp, by simp, rfl, by simp [Wire.FVal.Fits]; omega⟩
    · exact ⟨by simp, by simp, rfl, by simp [Wire.FVal.Fits]; omega⟩
    · cases ha : w.autoLeave <;> simp [ha, Wire.optF] at hp
      subst hp
      refine ⟨by simp, by simp, rfl, ?_⟩
      simp only [Wire.FVal.Fits, boolVarint]; split <;> decide
  have := foldlM_csApplyK_csRecs w.toCSC
  simp only [WalCsC.toCSC] at this
  rw [csDecodeInto, csEnc_wire, Wire.decode_encode hok hu]
  simp only [Option.bind_some]
  rw [this]
  simp [WalCsC.toCSC, csEmpty]

/-- A snapshot's records (`snapEnc`'s, as `Wire.lean`'s). -/
def wsnapRecs (c : WalSnapC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun x : w64 => .varint (uint.nat x)) c.index ++
  Wire.optF 2 (fun x : w64 => .varint (uint.nat x)) c.term ++
  Wire.optF 3 (fun w : WalCsC => .len (csEnc w)) c.confState

theorem snapEnc_wire (c : WalSnapC) : snapEnc c = Wire.encode (wsnapRecs c) c.uf := by
  rcases c with ⟨ix, tm, cs, uf⟩
  cases ix <;> cases tm <;> cases cs <;>
    simp [snapEnc, Wire.encode, wsnapRecs, optVarintField, optBytesField, Wire.optF, Wire.encFields,
      Wire.record, Wire.tag, Wire.FVal.wt, Wire.FVal.payload]

/-- **A snapshot's encoding decodes back to exactly it** (`Wire.decode_encode`; the conf state by
`csDecodeInto_csEnc`), when both levels' unknown fields are valid and the conf state's encoding fits. -/
theorem wsnapDecodeC_snapEnc (c : WalSnapC) (hu : ∀ p ∈ c.levels, ufWire p.1 p.2)
    (hl : ∀ w ∈ c.confState, (csEnc w).length < 2 ^ 64) : wsnapDecodeC (snapEnc c) = some c := by
  have hf : ∀ x : w64, uint.nat x < 2 ^ 64 := fun x => by word
  have hu0 : ufWire walSnapSchema c.uf := hu (walSnapSchema, c.uf) (by simp [WalSnapC.levels])
  have hok : ∀ p ∈ wsnapRecs c, Wire.RecOk walSnapSchema p := by
    intro p hp
    simp only [wsnapRecs, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · cases ht : c.index <;> simp [ht, Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
    · cases ht : c.term <;> simp [ht, Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
    · cases ht : c.confState <;> simp [ht, Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hl _ ht⟩
  rw [wsnapDecodeC, wsnapDecodeInto, snapEnc_wire, Wire.decode_encode hok hu0]
  rcases c with ⟨ix, tm, cs, uf⟩
  cases cs with
  | none =>
    cases ix <;> cases tm <;>
      simp [wsnapRecs, Wire.optF, wsnapApplyK, wsnapEmpty, uint.nat, Wire.lastVarint]
  | some w =>
    have hw : ufWire csSchema w.uf := hu (csSchema, w.uf) (by simp [WalSnapC.levels])
    have hd : csDecodeInto csEmpty (csEnc w) = some w.toCSC := csDecodeInto_csEnc w hw
    cases ix <;> cases tm <;>
      simp [wsnapRecs, Wire.optF, wsnapApplyK, wsnapEmpty, uint.nat, Wire.lastVarint, WalSnapC.csC, hd,
        WalCsC.ofCSC_toCSC]

end pure

end EtcdGrove
end Perennial
