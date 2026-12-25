/-
The proof of `HTTP2`: it returns `hasHTTP2Preface`.
-/
module

public import Spec.github_com.soheilhy.cmux.HTTP2
public import Spec.github_com.soheilhy.cmux.hasHTTP2Preface

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.HTTP2.wp_proof
    (hP : cmux.hasHTTP2Preface.spec (GF := GF) (hG := hG)) :
    cmux.HTTP2.spec (GF := GF) (hG := hG) := by
  wp_start as -
  wp_auto
  iapply HΦ
  iintro %V
  unfold cmux.matcherOk
  iintro !> %r %N %S !> %Ψ ⟨#HR, #HN, -, HS⟩ HΨ
  iapply hP r N S $$ [HS]
  · iframe Hpkg HR HN HS
  iintro !> %b ⟨%e, %R, HS, %h⟩
  iapply HΨ
  iexists e, R
  iframe HS
  ipureintro; exact h.1

end proof

end EtcdGrove
end Perennial
