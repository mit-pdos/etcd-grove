/-
The proof of `cmux.Any`.
-/
module

public import Spec.github_com.soheilhy.cmux.Any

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

theorem cmux.Any.wp_proof : cmux.Any.spec (GF := GF) (hG := hG) := by
  unfold cmux.Any.spec
  wp_start
  wp_auto
  iapply HΦ
  iintro %V
  unfold cmux.matcherOk
  iintro !> %r %N %S !> %Φ' ⟨-, -, -, HS⟩ HΦ'
  wp_auto
  iapply HΦ'
  iexists .live, []
  iframe HS
  ipureintro; exact fun _ => trivial

end proof

end EtcdGrove
end Perennial
