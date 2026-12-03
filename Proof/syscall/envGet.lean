/-
Proof of `Spec/syscall/envGet.lean`: the trusted model of `envGet` is the step `GetEnv`
(`wp_GetEnv`).
-/
module

public import Spec.syscall.envGet

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.syscall.Assumptions]

theorem syscall.envGet.wp_proof :
    syscall.envGet.spec (GF := GF) (hG := hG) := fun key => by
  have hk : (#key : val) = LitV (LitString key) := congrFun (go.intoVal_unfold GoString) key
  have hv : (#(goEnv (GF := GF) key) : val) = LitV (LitString (goEnv (GF := GF) key)) :=
    congrFun (go.intoVal_unfold GoString) _
  rw [hk, hv]
  wp_start
  wp_apply wp_GetEnv
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
