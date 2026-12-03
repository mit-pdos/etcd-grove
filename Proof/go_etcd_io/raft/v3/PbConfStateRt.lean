/-
**A `ConfState`'s encoding decodes back to exactly it** (#37 S5, 2026-12-03): `csDecodeInto_csEncC`, when its
unknown fields are valid at `csSchema` (`Wire.decode_encode`), and the folds of its records
(`foldlM_csApplyK_voters`, ..., `foldlM_csApplyK_csRecs`), moved from walpb's `PbSnapshotDecCore.lean`, names
unchanged (the WAL's `csDecodeInto_csEnc` is this one through `csEnc_toCSC`). The first level of raft's
`Message` round trip (`PbMsgDecRt.lean`). Pure.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfStateDec
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec

section pure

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

/-- **A conf state's encoding decodes back to exactly it**, when its unknown fields are valid at
`csSchema`. -/
theorem csDecodeInto_csEncC (c : CSC) (hu : ufWire csSchema c.uf) :
    csDecodeInto csEmpty (csEncC c) = some c := by
  rw [csDecodeInto, csEncC, csEncRaw, Wire.decode_encode (csRecs_ok _ _ _ _ _) hu]
  simp only [Option.bind_some]
  rw [foldlM_csApplyK_csRecs]
  simp [csEmpty]

end pure

end EtcdGrove
end Perennial
