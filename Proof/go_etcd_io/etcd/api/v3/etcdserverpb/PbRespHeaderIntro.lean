/-
**A `ResponseHeader` struct literal, owned and frozen** (#37 for grpc's #81 K-a S6, 7422887989; 2026-12-04,
pb37-h-frz). `ResponseHeader` has no `PbOwned` instance (nor `PbModelC`): its owned predicate is the decoder's
`hdrDecSt` (the struct owned whole, its unknown fields at `1` with their capacity), frozen by `hdrDecSt_freeze` to
`hdrRoC`, the predicate the replies' `ownC`/`roC` hold their header at (`optHdr`). A handler that builds a header
(`&etcdserverpb.ResponseHeader{…}`, its unknown fields nil) gets `hdrDecSt` from the struct's points-to
(`hdrDecSt_intro`), or `hdrRoC` at once (`hdrRoC_intro`). In a module of its own, so that `PbRespHeader.lean`'s
importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader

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

/-- The content a `ResponseHeader` struct holds, its unknown fields none. -/
def hdrOfStruct (v : etcdserverpb.ResponseHeader) : HdrC :=
  ⟨v.ClusterId', v.MemberId', v.Revision', v.RaftTerm', v.LeaderId', []⟩

open Iris.ProofMode in
/-- **A `ResponseHeader` literal is owned** (`hdrDecSt`) at the content of its fields, its unknown fields nil
(its size cache anything). -/
theorem hdrDecSt_intro (l : Loc) (v : etcdserverpb.ResponseHeader) (hu : v.unknownFields' = slice.nil) :
    l ↦ v ⊢ hdrDecSt (GF := GF) l (hdrOfStruct v) := by
  unfold hdrDecSt hdrOfStruct
  iintro Hl
  iexists v
  iframe Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hu]
  isplitr
  · iapply (ownSlice_nil (V := w8) (DFrac.own 1))
  · iapply (ownSliceCap_nil (V := w8))

open Iris.ProofMode in
/-- **A `ResponseHeader` literal, frozen** (`hdrDecSt_intro`, then `hdrDecSt_freeze`: no unknown fields is valid). -/
theorem hdrRoC_intro (l : Loc) (v : etcdserverpb.ResponseHeader) (hu : v.unknownFields' = slice.nil)
    (E : CoPset) : l ↦ v ⊢ |={E}=> hdrRoC (GF := GF) l (hdrOfStruct v) := by
  iintro Hl
  iapply (hdrDecSt_freeze l (hdrOfStruct v) ufWire.nil E)
  iapply (hdrDecSt_intro l v hu)
  iexact Hl

open Iris.ProofMode in
/-- **A frozen `ResponseHeader`'s fields** (#37 E1, for grpc's Watch S-B, #81 7432493365): not nil, its five
visible fields read-only at `c`'s. A client reads a frozen header through this law, not by unfolding `hdrRoC`. -/
theorem hdrRoC_fields (l : Loc) (c : HdrC) :
    hdrRoC (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ hdrFields l DFrac.discard c := by
  unfold hdrRoC hdrCells
  iintro ⟨%Hl, Hc, -, -⟩
  isplitr
  · ipureintro; exact Hl
  iexact Hc

open Iris.ProofMode in
/-- **A `ResponseHeader` frozen piece by piece** (#37 E7): its fields read-only and its hidden state already in
`pbMsg` with no unknown fields is the frozen header (`hdrRoC`). For a header whose fields are frozen after it is
allocated (filled in place), where `hdrRoC_intro`'s whole literal is not available. -/
theorem hdrRoC_of_frozen (l : Loc) (c : HdrC) (hu : c.uf = []) :
    ⌜l ≠ null⌝ ∗ hdrFields (GF := GF) l DFrac.discard c ∗ pbMsg etcdserverpb.ResponseHeader l [] ⊢
      hdrRoC l c := by
  unfold hdrRoC hdrCells
  rw [hu]
  iintro ⟨%Hl, Hc, Hpb⟩
  isplitr
  · ipureintro; exact Hl
  isplitl [Hc]
  · iexact Hc
  isplitl [Hpb]
  · iexact Hpb
  ipureintro; exact ufWire.nil

open Iris.ProofMode in
/-- **A decoded `ResponseHeader`'s fields, owned** (#37 E9, for grpc's Watch S-B step D, #81 7433600003): not nil,
its five visible fields owned at `c`'s; its unknown fields and size cache are dropped. For a client that writes the
header of a reply it received (`Election.observe`'s `hdr.Revision`). -/
theorem hdrDecSt_fields (l : Loc) (c : HdrC) :
    hdrDecSt (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ hdrFields l (DFrac.own 1) c := by
  unfold hdrDecSt hdrFields
  iintro ⟨%v, Hl, %Hv, -, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, a3, a4, a5, us, sc⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hv
  simp only at h1 h2 h3 h4 h5 ⊢
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  isplitr
  · ipureintro; exact Hl0
  iframe

end intro

end EtcdPb
end EtcdGrove
end Perennial
