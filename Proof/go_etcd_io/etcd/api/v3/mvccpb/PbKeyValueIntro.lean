/-
**A `KeyValue` struct literal, owned and frozen** (#37 for grpc's #81 K-a S6, 7422887989; 2026-12-04,
pb37-h-frz; as `etcdserverpb/PbRespHeaderIntro.lean`). `mvccpb.KeyValue` has no `PbOwned` instance (nor
`PbModelC`): its owned predicate is the decoder's `kvDecSt` (the struct, its key and value bytes and its unknown
fields owned at `1`), frozen by `kvDecSt_freeze` to `kvRoC`, the predicate the replies hold their `KeyValue`s at.
`kvDecSt_intro`: from the struct's points-to, its key and value at `1` and its unknown fields nil. `kvRoC_intro`:
frozen at once, the key and value at any fraction (a handler's key may be shared). In a module of its own, so
that `PbKeyValue.lean`'s importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section intro
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The content a `KeyValue` struct holds, its key `k`, its value `vl`, its unknown fields none. -/
def kvOfStruct (v : mvccpb.KeyValue) (k vl : List w8) : KvC :=
  ⟨k, v.CreateRevision', v.ModRevision', v.Version', vl, v.Lease', []⟩

open Iris.ProofMode in
/-- **A `KeyValue` literal is owned** (`kvDecSt`) at the content of its fields, its key and value owned, its
unknown fields nil (its size cache anything). -/
theorem kvDecSt_intro (l : Loc) (v : mvccpb.KeyValue) (k vl : List w8) (hu : v.unknownFields' = slice.nil) :
    l ↦ v ∗ v.Key' ↦* k ∗ v.Value' ↦* vl ∗ ownSliceCap w8 v.Key' (DFrac.own 1) ⊢ kvDecSt (GF := GF) l (kvOfStruct v k vl) := by
  unfold kvDecSt kvOfStruct
  iintro ⟨Hl, Hk, Hv, Hc⟩
  iexists v
  iframe Hl Hk Hv
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, fun _ => hu⟩
  rw [hu]
  isplitr
  · iapply (ownSlice_nil (V := w8) (DFrac.own 1))
  isplitr
  · iapply (ownSliceCap_nil (V := w8))
  · iexact Hc

open Iris.ProofMode in
/-- **A `KeyValue` literal, frozen**, its key and value at any fraction, its unknown fields nil. -/
theorem kvRoC_intro (l : Loc) (v : mvccpb.KeyValue) (k vl : List w8) (dk dv : DFrac)
    (hu : v.unknownFields' = slice.nil) (E : CoPset) :
    l ↦ v ∗ v.Key' ↦*{dk} k ∗ v.Value' ↦*{dv} vl ⊢ |={E}=> kvRoC (GF := GF) l (kvOfStruct v k vl) := by
  unfold kvRoC kvCells kvFields kvOfStruct
  iintro ⟨Hl, Hk, Hv⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  simp only at hu ⊢
  subst hu
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CreateRevision with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ModRevision with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Version with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #H5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Lease with #H6
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod pbMsg_alloc mvccpb.KeyValue l st sc slice.nil [] E (ufWire.nil) $$ [state sizeCache unknownFields]
    with #Hpb
  · iframe
    iapply (ownSlice_nil (V := w8) (DFrac.own 1))
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ks, vs
    iframe H1 H2 H3 H4 H5 H6 Hk Hv
  iframe Hpb
  ipureintro; exact ufWire.nil

open Iris.ProofMode in
/-- **A frozen `KeyValue`'s fields** (#37 E4, for grpc's Watch S-B, #81 7432493365): not nil, its six visible
fields read-only at `c`'s, its key's and value's bytes read-only. A reader of a frozen key-value uses this law, not
`kvRoC`'s definition (`kvRoC_cells` gives only the carrier's `pbCells` form). -/
theorem kvRoC_fields (l : Loc) (c : KvC) :
    kvRoC (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ ks vs : GoSlice, kvFields l DFrac.discard ks vs c ∗
      ks ↦*□ c.key ∗ vs ↦*□ c.value := by
  unfold kvRoC kvCells
  iintro ⟨%Hl, Hc, -, -⟩
  isplitr
  · ipureintro; exact Hl
  iexact Hc

end intro

end EtcdPb
end EtcdGrove
end Perennial
