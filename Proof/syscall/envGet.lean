/-
Proof of `Spec/syscall/envGet.lean`: the trusted model of `envGet` is the Linux extension's `Getenv`
(`Fs.wp_osGetenv`).
-/
module

public import GooseLang.Ext.Fs.Specs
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
    syscall.envGet.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX key
  wp_start
  iapply Fs.wp_osGetenv (L := hG.goose_localGS) key
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
