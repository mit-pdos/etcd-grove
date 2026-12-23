/-
**`PbMarshalErrOk` at `etcdserverpb.InternalRaftRequest`** (#91, landing B, 2026-12-23): a request that holds a string that is not
valid UTF-8, at any level (`irrRefused`), makes the generated marshal return the invalid-UTF-8 error. Over the specs of its
`PbModelSize` and of its failing `PbModelAppend` (`specErr`); closed in `PbInternalRaftRequestMarshalErrLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest__PbModelAppendErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- See the file header. -/
theorem pbIrrC_marshalErrOk
    (wp_Size : InternalRaftRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendErr : InternalRaftRequest.PbModelAppend.specErr (GF := GF) (hG := hG)) :
    PbMarshalErrOk (pbIrrC (GF := GF)) irrRefused := by
  unfold PbMarshalErrOk
  simp only [pbIrrC_ty, pbIrrC_roC, pbIrrC_size]
  refine ⟨fun c h => irrRefused_not_strOk h, irrFresh, fun l c => irrFresh_persistent l c, ?_, wp_AppendErr⟩
  intro l (c : IrrC)
  wp_start_folded as #Hro
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  iapply HΦ
  isplitr
  · ipureintro; exact Hn
  · iintro %h
    iapply Hfr
    ipureintro; first | exact ⟨rfl, h⟩ | exact h

end proof

end EtcdGrove
end Perennial
