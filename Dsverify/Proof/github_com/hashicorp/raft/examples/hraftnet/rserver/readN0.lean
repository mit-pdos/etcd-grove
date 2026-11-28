/-
`rserver.readN0`'s proof (hraft_robust R6): `durable.Read(n0File(dir))`, its atomic update the caller's (its
postcondition weakened to the rest of the body, `aupd_wand`), then the marker's checks.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.readN0
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.n0File
public import Dsverify.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Read
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

section aupd
variable {PROP : Type _} [BI PROP] [BIFUpdate PROP] {TA TB : Tele}

/-- Weakening an atomic update's commit postcondition with a wand (gryff's `Lab/ClientSpec.lean`'s; not in
iris-lean at the pin, Rocq Iris's `atomic_update_wand`). -/
private theorem aupd_wand' {Eo Ei : CoPset} {α : TA.Arg → PROP} {β Φ1 Φ2 : TA.Arg → TB.Arg → PROP} :
    atomic_update Eo Ei α β Φ1 ∗ (∀.. x, ∀.. y, Φ1 x y -∗ Φ2 x y) ⊢
      atomic_update Eo Ei α β Φ2 := by
  change _ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β Φ2) ()
  iintro ⟨HAU, HW⟩
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β Φ2)
    (fun _ => iprop(atomic_update Eo Ei α β Φ1 ∗ (∀.. x, ∀.. y, Φ1 x y -∗ Φ2 x y))) $$ [] [HAU HW]
  · iintro !> %_ ⟨H, HW⟩
    unfold atomic_update_pre
    ihave H := aupd_aacc $$ H
    iapply atomic_acc_wand $$ [HW] H
    isplit
    · iintro H
      dsimp only
      iframe H HW
    · iintro %x %y H1
      iapply HW $$ H1
  · iframe HAU HW

end aupd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [bvi : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open EtcdGrove

set_option goose.wp.extras true

theorem readN0.wp_proof (wp_n0File : n0File.spec (GF := GF))
    (wp_Read : github_com.mit_pdos.etcd_grove.examples.lib.durable.Read.spec (GF := GF) (hG := hG)) :
    readN0.spec (GF := GF) := by
  intro γ f R qc dir ns hns hf hname
  iintro %Φ #Hpkg #Hos #Hsi #Hdi Hh Hperm HAU
  ihave #Hdpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable $$ []
  · iPkgInit
  wp_func_call; (try wp_call); (try wp_auto)
  wp_apply (wp_n0File dir) $$ []
  (try wp_auto)
  rw [← hname]
  wp_apply (wp_Read γ f R qc hf) $$ Hdpkg Hos Hsi Hdi Hh Hperm [-Hpkg]
  iapply aupd_wand'
  isplitl [HAU]
  · iexact HAU
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro %s H1 Hh Hperm
  ihave HΦ := H1 $$ Hh Hperm
  unfold DurFs.readRes
  generalize s.cur = v at *
  rcases v with _ | ⟨_ | ⟨b, _ | ⟨b2, rest⟩⟩⟩
  · simp only [Option.getD_none, Option.isSome_none]
    wp_auto
    simp only [n0Of, n0Res]
    iexact HΦ
  · simp only [Option.getD_some, Option.isSome_some]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    try wp_auto
    simp only [n0Of, n0Res]
    iexact HΦ
  · simp only [Option.getD_some, Option.isSome_some]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    simp only [List.length_cons, List.length_nil]
    wp_auto
    rw [show uint.Z (W64 (uint.Z b)) = uint.Z b by word, show uint.Z (W64 1) = 1 from rfl]
    by_cases h1 : uint.Z b < 1
    · rw [decide_eq_true h1]
      wp_auto
      have hn : n0Of ns (some [b]) = none := by
        simp only [n0Of]; rw [ite_eq_right_iff]; intro h; exfalso; word
      rw [hn]
      simp only [n0Res]
      iexact HΦ
    rw [decide_eq_false h1]
    wp_auto
    rw [show uint.Z (W64 (uint.Z b)) = uint.Z b by word, show uint.Z (W64 (ns : Int)) = ns by word]
    by_cases h2 : (ns : Int) < uint.Z b
    · rw [decide_eq_true h2]
      wp_auto
      have hn : n0Of ns (some [b]) = none := by
        simp only [n0Of]; rw [ite_eq_right_iff]; intro h; exfalso; word
      rw [hn]
      simp only [n0Res]
      iexact HΦ
    rw [decide_eq_false h2]
    wp_auto
    have hn : n0Of ns (some [b]) = some (uint.nat b) := by
      simp only [n0Of]; rw [ite_eq_left_iff]; intro h; exfalso; word
    rw [hn]
    simp only [n0Res]
    rw [show ((uint.nat b : Nat) : Int) = uint.Z b by word]
    iexact HΦ
  · simp only [Option.getD_some, Option.isSome_some]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    simp only [List.length_cons] at Hlen ⊢
    rw [decide_eq_false (show ¬ (W64 ((rest.length + 1 + 1 : Nat) : Int) = W64 1) by
      intro h; have := congrArg uint.Z h; word)]
    wp_auto
    simp only [n0Of, n0Res]
    iexact HΦ

end proof

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
