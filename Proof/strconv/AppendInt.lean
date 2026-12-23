/-
The proof of `strconv.AppendInt` in base 10.
-/
module

public import Spec.strconv.AppendInt
public import Proof.strconv.AppendBasics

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
variable [package_sem : _root_.Perennial.strconv.Assumptions]

theorem strconv.AppendInt.wp_proof : strconv.AppendInt.spec (GF := GF) (hG := hG) := by
  intro dst bs i
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  wp_apply strconv.internalAppendInt _ _ _ $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
