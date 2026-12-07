/-
Lean-first (no Rocq counterpart).

The proof of `putOpts`: `WithIgnoreValue()`, `WithIgnoreLease()` appended as the flags ask.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putOpts
public import Spec.go_etcd_io.etcd.client.v3.WithIgnoreValue
public import Spec.go_etcd_io.etcd.client.v3.WithIgnoreLease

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

theorem putOpts.wp_proof (wp_WithIgnoreValue : EtcdGrove.WithIgnoreValue.spec (GF := GF) (hG := hG))
    (wp_WithIgnoreLease : EtcdGrove.WithIgnoreLease.spec (GF := GF) (hG := hG)) :
    putOpts.spec (GF := GF) (hG := hG) := by
  intro ign
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply wp_slice_literal (l := ([] : List GoFunc))
  isplitr
  · ipureintro; rfl
  iintro %s0 ⟨Hs0, Hc0⟩
  ihave Ho := optsOwn_nil _ $$ [$Hs0 $Hc0]
  (try wp_auto)
  wp_join iprop(∃ s, opts_ptr ↦ s ∗ optsOwn s (if ign &&& W64 1 ≠ W64 0 then [withIgnoreValueM] else []))
    with [opts Ho] as ⟨%s1, opts, Ho⟩
  · iexists _
    iframe opts
    rw [if_neg (fun h => h Hif)]
    iexact Ho
  · rw [if_pos Hif]
    wp_apply wp_WithIgnoreValue as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts
    rw [← List.nil_append [withIgnoreValueM]]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  wp_join iprop(∃ s, opts_ptr ↦ s ∗ optsOwn s ((if ign &&& W64 1 ≠ W64 0 then [withIgnoreValueM] else []) ++
      (if ign &&& W64 2 ≠ W64 0 then [withIgnoreLeaseM] else []))) with [opts Ho] as ⟨%s2, opts, Ho⟩
  · iexists _
    iframe opts
    rw [if_neg (show ¬ (ign &&& W64 2 ≠ W64 0) from fun h => h Hif), List.append_nil]
    iexact Ho
  · rw [if_pos Hif]
    wp_apply wp_WithIgnoreLease as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  iunfold optsOwn at Ho
  icases Ho with ⟨%fs, Hs, -, Hl⟩
  ipersist Hs
  (try wp_auto)
  imodintro
  iapply HΦ
  unfold putOptsM
  iapply optsAt_of_own $$ [$Hs $Hl]

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
