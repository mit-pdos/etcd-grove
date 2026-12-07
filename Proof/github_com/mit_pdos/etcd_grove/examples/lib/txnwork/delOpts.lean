/-
Lean-first (no Rocq counterpart).

The proof of `delOpts`: `WithFromKey()` for `FromKey`, `WithRange(end)` for another end, none for the key alone.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delOpts
public import Spec.go_etcd_io.etcd.client.v3.WithFromKey
public import Spec.go_etcd_io.etcd.client.v3.WithRange

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem delOpts.wp_proof (wp_WithFromKey : EtcdGrove.WithFromKey.spec (GF := GF) (hG := hG))
    (wp_WithRange : EtcdGrove.WithRange.spec (GF := GF) (hG := hG)) :
    delOpts.spec (GF := GF) (hG := hG) := by
  intro e
  wp_start
  iapply wp_fupd
  wp_auto
  wp_if_destruct
  · wp_apply wp_WithFromKey as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    ipersist Hl1
    (try wp_auto)
    imodintro
    iapply HΦ
    rw [show delOptsM go!"\x00" = [withFromKeyM] by unfold delOptsM endOptsM fromKeyS; rw [if_pos (by decide)]]
    iapply optsAt_one $$ [$Hl1 $Hf]
  · (try wp_auto)
    have hfk := Hif
    clear Hif
    wp_if_destruct
    · (try wp_auto)
      wp_apply wp_slice_literal (l := ([] : List GoFunc))
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      ipersist Hl1
      (try wp_auto)
      imodintro
      iapply HΦ
      rw [show delOptsM [] = [] by unfold delOptsM endOptsM fromKeyS; simp]
      iapply optsAt_zero $$ [$Hl1]
    · wp_apply wp_WithRange e as %f #Hf
      wp_apply wp_slice_literal (l := [f])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      ipersist Hl1
      (try wp_auto)
      imodintro
      iapply HΦ
      rw [show delOptsM e = [withRangeM e] by unfold delOptsM endOptsM fromKeyS; rw [if_neg (show ¬ e = [W8 0] from hfk), if_neg Hif]]
      iapply optsAt_one $$ [$Hl1 $Hf]

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
