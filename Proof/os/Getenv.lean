/-
Proof of `Spec/os/Getenv.lean` over the translated `os.Getenv`: `testlog.Getenv` (Perennial's linked
result: nothing, its logger nil), then `syscall.Getenv` (its Go model: `Fs.fsEnv key`).
-/
module

public import Spec.os.Getenv
public import Spec.syscall.Getenv
public import Perennial.Proof.internal.testlog.Link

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

theorem os.Getenv.wp_proof
    (wp_syscall_Getenv : syscall.Getenv.spec (GF := GF) (hG := hG)) :
    os.Getenv.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX key
  wp_start as #Hpkg
  wp_auto
  wp_apply internal.testlog.wp_Getenv $$ [$Hpkg]
  wp_apply wp_syscall_Getenv as %found -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
