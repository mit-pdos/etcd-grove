/-
Proof of `Spec/syscall/envAt.lean`: the trusted model of `envAt` is the Linux extension's `EnvAt`
(`Fs.wp_osEnvAt`).
-/
module

public import GooseLang.Ext.Fs.Specs
public import Spec.syscall.envAt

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

theorem syscall.envAt.wp_proof :
    syscall.envAt.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX i
  wp_start
  iapply Fs.wp_osEnvAt (L := hG.goose_localGS) i
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
