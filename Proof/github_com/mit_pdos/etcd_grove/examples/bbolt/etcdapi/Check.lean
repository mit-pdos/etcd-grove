/- Lean-first (no Rocq counterpart).

The proof of `Check`: `WellFormed` decides the address; if it is not valid, `Check` returns. Otherwise
the first round's start, `round{start: state{}}`, is `roundInv 0` (the empty state, persisted, is
`stEnd []`; the empty log prefix is durable; no pending transaction; round `0`'s names, closed, and half
of the clock from `chkStart`), and the loop keeps `roundInv ρ r` for some `ρ` (`checkRound`'s spec); it
never exits.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Check
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.checkRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WellFormed

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)
open Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem Check.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_checkRound : checkRound.spec (GF := GF) (hG := hG)) :
    Check.spec (GF := GF) (hG := hG) := by
  intro _ d Hbound
  wp_start as ⟨#Hlog, #Hclk, Hstart, Haddr, Htok⟩
  try wp_auto
  wp_apply wp_WellFormed d as %b %Hb
  try wp_auto
  cases Haok : addrOk d.Server'
  · have hb : b = false := by simp [Hb, Haok]
    subst hb
    try simp only [Bool.not_false]
    try wp_auto
    iapply HΦ
    iframe Htok
  have hb : b = true := by simp [Hb, Haok]
  subst hb
  try simp only [Bool.not_true]
  try wp_auto
  icases Haddr with (%Hf | #Ha)
  · simp at Hf
  wp_apply (wp_map_make1 (K := GoString) (V := GoMap)) as %sm Hsm
  try wp_auto
  iapply fupd_wp
  imod (ownMap_persist _ _ _) $$ Hsm with #Hsm
  ihave Hd0 := monoListLbOwn_nil (GF := GF) (A := Ev) eg.dur
  imod Hd0 with #Hd0
  imodintro
  unfold chkStart
  icases Hstart with ⟨%γ0, Hrounds, Hγ0, Hcur⟩
  ihave HI : (∃ (ρ : Nat) (rv : ERound), "r" ∷ r_ptr ↦ rv ∗ "Hri" ∷ roundInv ρ rv ∗
      "Htok" ∷ levelTok 0 : IProp GF) $$ [r Hrounds Hγ0 Hcur Htok]
  · iexists 0, _
    iframe
    unfold roundInv
    iexists [], [], [γ0], 0
    iframe
    isplitr
    · unfold stateRep stateOwn
      simp only
      iexists ∅
      isplitr
      · iexact Hsm
      isplitr
      · ipureintro; intro n; simp [stEnd, stAfter, commitsOf]
      imodintro
      iintro %n %ml %Hml
      simp at Hml
    isplitr
    · unfold evDur; iexact Hd0
    isplitr
    · ipureintro; simp
    isplitr
    · unfold pendRep
      iexists []
      isplitl
      · iapply ownSlice_nil
      iapply BigSepL2.bigSepL2_nil.2; iempintro
    isplitr
    · ipureintro; rfl
    iapply BigSepL.bigSepL_singleton.2
    rw [show nCommits ([] : List Ev) = 0 from rfl]
    iexact Hγ0
  iclear Hd0 Hsm
  wp_for HI
  try wp_auto
  wp_apply wp_checkRound d ρ rv Hbound $$ [$Ha $Hlog $Hclk $Hri $Htok] as %r' %hs ⟨Hri, Htok⟩
  try wp_auto
  wp_for_post
  iframe
  iexists ρ + 1, r'
  iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
