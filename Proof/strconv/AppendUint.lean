/-
The proof of `strconv.AppendUint` in base 10.
-/
module

public import Spec.strconv.AppendUint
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

theorem strconv.AppendUint.wp_proof : strconv.AppendUint.spec (GF := GF) (hG := hG) := by
  intro dst bs i
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  wp_apply strconv.internalAppendUint _ _ _ $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
