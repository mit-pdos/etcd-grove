/-
What `Proof/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean` and `UnmarshalWalRecordE.lean` share
(moved out of the former 2026-12-03, as both proofs need them): the decoded record owned whole is an
`ownRec` (`recOwnC_ownRec`); a failed decode is the codec's `decRec = none`
(`recDecodeC_none_decRec`); the protobuf model's `*pbcodec.Error` is a leaf pointer error without an `Is`
method (`pbcodecError_leaf`, from goose's method set of `*pbcodec.Error`), so it has the error trees
`errors.Is` needs (`Proof/errors/ErrTree.lean`'s `errTreeNot_leaf`, `errTreeTerm_leaf`). Lean-first.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelUnmarshalRecord
public import Spec.google_golang_org.protobuf.proto.UnmarshalWalRecord
public import Perennial.Proof.errors.Base
public import Perennial.Golang.Theory.TypeSet
public import Net.GeneratedProof.models_lab.pbcodec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem recCell_optPtsTo {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : recCell (GF := GF) p o ⊢ optPtsTo p (o.getD (zero_val V)) := by
  cases o <;> simp only [recCell, optPtsTo, Option.getD]
  · iintro %h; ileft; ipureintro; exact ⟨h, trivial⟩
  · iintro #H; iright; iexact H

theorem recBytesOwn_own (ds : GoSlice) (o : Option (List w8)) :
    recBytesOwn (GF := GF) ds o ⊢ ds ↦* (o.getD []) := by
  cases o <;> simp only [recBytesOwn, Option.getD]
  · iintro %h; subst h; iapply ownSlice_nil
  · iintro ⟨-, H⟩; iexact H

/-- The decoded record, owned whole, is an `ownRec` of its model. -/
theorem recOwnC_ownRec (l : Loc) (c : RecC) : recOwnC (GF := GF) l c ⊢ ownRec l c.model := by
  unfold recOwnC ownRec
  iintro ⟨%v, Hl, Ht, Hc, Hd, -, -⟩
  iexists v
  iframe Hl
  have e1 : c.model.typ = c.typ.getD (zero_val w64) := rfl
  have e2 : c.model.crc = c.crc.getD (zero_val w32) := rfl
  have e3 : c.model.data = c.data.getD [] := rfl
  rw [e1, e2, e3]
  isplitl [Ht]
  · iapply recCell_optPtsTo v.Type' c.typ; iexact Ht
  isplitl [Hc]
  · iapply recCell_optPtsTo v.Crc' c.crc; iexact Hc
  iapply recBytesOwn_own v.Data' c.data; iexact Hd

end lemmas

section failed
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- A failed decode is the codec's: `walCodec.decRec bs = none` (herr F16 step 1, 2026-12-11: the error arm
of `proto.UnmarshalWalRecord(E)` is deterministic, as Go's `Unmarshal` is). -/
theorem recDecodeC_none_decRec (bs : List w8) (h : recDecodeC bs = none) : walCodec.decRec bs = none := by
  show recDecode bs = none
  unfold recDecode; rw [recDecodeRaw_eq, h]; rfl

end failed

section pberr
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
variable [models_lab.pbcodec.Assumptions]

/-- **The protobuf model's `*pbcodec.Error` is a leaf pointer error without an `Is` method**: goose's
method set of `*pbcodec.Error` is `Error` only. -/
theorem pbcodecError_leaf (e : Loc) :
    _root_.Perennial.errors.IsPointerError
        ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #e⟩ ∧
      _root_.Perennial.errors.isLeafError
        ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #e⟩ ∧
      methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"Is" ≠
        some (go.Signature [go.error] false [go.bool]) := by
  have h := fun m =>
    go.method_set_is (t := go.GoType.PointerType models_lab.pbcodec.Error.ty) m
  have hAs := h go!"As"; have hU := h go!"Unwrap"; have hIs := h go!"Is"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU hIs
  exact ⟨⟨_, _, rfl, rfl⟩, by simp [_root_.Perennial.errors.isLeafError, hAs, hU], by simp [hIs]⟩

/-- A `*pbcodec.Error` is not an `*errors.errorString` (`io.EOF`): their types differ. -/
theorem pbcodecError_ne_errorString (e x : Loc) :
    interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e ≠
      interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x := by
  intro h
  unfold interface.mkOk at h
  injection h with h
  injection h with h
  unfold models_lab.pbcodec.Error.ty _root_.Perennial.errors.errorString.ty at h
  simp at h

end pberr

end EtcdGrove
end Perennial
