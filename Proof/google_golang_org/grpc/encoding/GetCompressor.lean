/-
The proof of `Spec/google_golang_org/grpc/encoding/GetCompressor.lean`, over grpc's translated
`GetCompressor`.
-/
module

public import Spec.google_golang_org.grpc.encoding.GetCompressor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.encoding.Assumptions]

theorem encoding.GetCompressor.wp_proof : encoding.GetCompressor.spec (GF := GF) (hG := hG) := by
  intro name mp M dq dq'
  wp_start as ⟨Hg, Hm⟩
  wp_auto
  wp_apply (wp_map_lookup1 go.string google_golang_org.grpc.encoding.Compressor.ty mp M name dq')
    $$ [$Hm] as Hm
  iapply HΦ
  iframe Hg Hm

end proof

end EtcdGrove
end Perennial
