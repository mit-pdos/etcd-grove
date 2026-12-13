/-
The proof of `(*types.URLs).Sort()` (`urls.go:71-73`; m1-adv, 2026-12-11) on at most one URL, over
`sort.Sort.specShort` and `URLs.Len`'s spec. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__Sort
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__Len
public import Spec.sort.Sort

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.URLs.Sort.wp_proof
    (hSort : sort.«Sort».specShort (GF := GF) (hG := hG))
    (hLen : types.URLs.Len.spec (GF := GF) (hG := hG)) :
    types.URLs.Sort.spec (GF := GF) (hG := hG) := by
  intro p dp sl dq us hus
  wp_start as ⟨Hp, Hs⟩
  ihave #Hsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  wp_auto
  wp_apply (hSort ⟨go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.types.URLs.ty, #p⟩
      iprop(p ↦{dp} sl ∗ sl ↦*{dq} us) (W64 us.length) (by word)) $$ [Hp Hs] as ⟨Hp, Hs⟩
  · iframe #
    isplitl []
    · iintro !> %Φ' !> ⟨Hp, Hs⟩ HΦ'
      wp_method_call
      wp_auto
      wp_apply hLen $$ [Hs] as Hs
      · iframe #; iexact Hs
      iapply HΦ'
      iframe
    iframe
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
