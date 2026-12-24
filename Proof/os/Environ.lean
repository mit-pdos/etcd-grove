/-
Proof of `Spec/os/Environ.lean` over the translated `os.Environ`: `return syscall.Environ()`.
-/
module

public import Spec.os.Environ
public import Spec.syscall.Environ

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
variable [package_sem : _root_.Perennial.os.Assumptions]

theorem os.Environ.wp_proof
    (wp_syscall_Environ : syscall.Environ.spec (GF := GF) (hG := hG)) :
    os.Environ.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX
  wp_start
  wp_auto
  wp_apply wp_syscall_Environ as %sl ⟨Hsl, Hcap, %Hlen⟩
  iapply HΦ
  iframe
  ipureintro; exact Hlen

end proof

end EtcdGrove
end Perennial
