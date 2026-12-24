/-
`(TLSInfo).cafiles` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__cafiles

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]

theorem transport.TLSInfo.cafiles.wp_proof :
    transport.TLSInfo.cafiles.spec (GF := GF) (hG := hG) := by
  intro info
  wp_start
  wp_auto
  wp_apply (wp_slice_make2 (V := GoString)) as %cs ⟨Hcs, Hcap⟩
  · ipureintro; exact Int.le_refl _
  wp_if_destruct
  · iapply HΦ
    rw [if_pos (by first | assumption | rfl)]
    simp only [List.replicate_zero]
    iexact Hcs
  · wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sl1 ⟨Hsl1, -⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hcs $Hcap $Hsl1] as %cs' ⟨Hcs, -, -⟩
    iapply HΦ
    rw [if_neg Hif]
    simp only [List.replicate_zero, List.nil_append]
    iexact Hcs

end proof

end EtcdGrove
end Perennial
