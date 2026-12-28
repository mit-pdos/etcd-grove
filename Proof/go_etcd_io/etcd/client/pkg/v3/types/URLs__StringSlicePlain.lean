/-
The proof of `(*types.URLs).StringSlice`'s variant with the URL strings (`URLs__StringSlicePlain.lean`): `specP`, its
strings read one by one.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlice
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlicePlain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.URLs.StringSlicePlain.wp_proof
    (hSS : types.URLs.StringSlice.specP (GF := GF) (hG := hG)) :
    types.URLs.StringSlicePlain.spec (GF := GF) (hG := hG) := by
  intro sl us Hplain
  iintro %Φ Hpre HΦ
  wp_apply (hSS sl us Hplain) $$ Hpre as %out ⟨Hout, -⟩
  iapply HΦ
  iframe Hout
  ipureintro
  refine ⟨List.length_map _, fun j u hu _ => ?_⟩
  rw [List.getElem?_map, hu]; rfl

end proof

end EtcdGrove
end Perennial
