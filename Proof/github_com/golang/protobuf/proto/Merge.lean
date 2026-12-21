/-
The proof of `Spec/github_com/golang/protobuf/proto/Merge.lean`: `MessageV2` of each argument is the argument
(`proto.MessageV2.spec`), then v2's `Merge` (`proto.MergePb.spec`). No axiom.
-/
module

public import Spec.github_com.golang.protobuf.proto.Merge
public import Spec.github_com.golang.protobuf.proto.MessageV2
public import Spec.google_golang_org.protobuf.proto.MergePb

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
variable [github_com.golang.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.Merge.wp_proof (wp_V2 : proto.MessageV2.spec (GF := GF) (hG := hG))
    (wp_Merge : proto.MergePb.spec (GF := GF) (hG := hG)) :
    proto.Merge.spec (GF := GF) (hG := hG) := by
  intro I M hM hmsg dst c src cs
  wp_start as ⟨Hd, #Hro⟩
  wp_auto
  wp_apply (wp_V2 _ _ hmsg)
  wp_apply (wp_V2 _ _ hmsg)
  wp_apply (wp_Merge I M hM dst c src cs) $$ [$Hd $Hro] as Hd
  iapply HΦ
  iexact Hd

end proof

end EtcdGrove
end Perennial
