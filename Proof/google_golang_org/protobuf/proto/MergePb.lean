/-
The proof of `Spec/google_golang_org/protobuf/proto/MergePb.lean`: `Merge(dst, src)` is
`modelOf(dst).PbModelMerge(modelOf(src).PbModelSelf())` (`models/protobuf-go/proto/merge.go`): both `modelOf`s
succeed (`modelOf.wp_proofPb`), `PbModelSelf` gives the source back, `PbModelMerge` merges and returns `true`
(`PbMergeOk`), so `Merge` does not reach `stuck`.
-/
module

public import Spec.google_golang_org.protobuf.proto.MergePb
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.MergePb.wp_proof : proto.MergePb.spec (GF := GF) (hG := hG) := by
  intro I M hM dst c src cs
  obtain ⟨hty, wp_Self, wp_Merge⟩ := hM
  wp_start as ⟨Hd, #Hro⟩
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty src)
  wp_apply (wp_Self src)
  wp_apply (modelOf.wp_proofPb I hty dst)
  wp_apply (wp_Merge dst c src cs) $$ [$Hd $Hro] as Hd
  iapply HΦ
  iexact Hd

end proof

end EtcdGrove
end Perennial
