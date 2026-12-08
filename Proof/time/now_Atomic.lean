/-
The proof of `time.now.atomicSpec` (`Spec/time/now_Atomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's `wp_clockNowAU` (Perennial, `GooseLang/Ext/Clock/Specs.lean`),
the caller's update run at the read. S2's update gives the previous reading of the boot with
`v ≤ mono`, `τ ≤ τ'`; the caller's (`Clock.readAU`) also asks S3's drift step between the two, which
the drift law gives (`Clock.readingDrift.law`, the one interim assumption on the clock,
`Proof/time/ClockDriftInterim.lean`). Lean-first.
-/
module

public import Spec.time.now_Atomic

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Clock

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.now.atomic_wp_proof
    (hDrift : Clock.readingDrift.law (GF := GF) (hG := hG)) :
    time.now.atomicSpec (GF := GF) (hG := hG) := by
  intro r Q
  wp_start as ⟨#Hlb, HAU⟩
  iapply (wp_clockNowAU (L := hG.goose_localGS) (G := hG.goose_globalGS) r) $$ Hlb
  inext
  iintro %sec %nsec %mono %τ' %n %Hn %Hle #Hrd Hprev Hown
  -- the previous reading, with S3's step to this one (the drift law)
  ihave Hprev' : iprop(⌜n = 0⌝ ∨ ∃ (v : w64) (τ : Rat), machineReadingAt (n - 1) (v, τ) ∗
      ⌜sint.Z v ≤ sint.Z mono ∧ τ ≤ τ' ∧ clockDriftStep (v, τ) (mono, τ')⌝) $$ [Hprev]
  · icases Hprev with (%H0 | ⟨%v, %τ, #Hv, %Hvτ⟩)
    · ileft; ipureintro; exact H0
    · ihave %Hp := hDrift (n - 1) n (v, τ) (mono, τ') $$ [Hv Hrd]
      · isplitl
        · iexact Hv
        · iexact Hrd
      iright
      iexists v, τ
      iframe Hv
      ipureintro
      exact ⟨Hvτ.1, Hvτ.2, driftOk_of_pair Hvτ.2 Hp⟩
  iunfold readAU at HAU
  imod HAU $$ %mono %τ' %n %Hle Hrd Hprev' Hown with ⟨Hown, HQ⟩
  imodintro
  iframe Hown
  iintro #Hlb' -
  iapply HΦ
  iframe Hlb'
  isplitr
  · ipureintro; exact Hn
  isplitr
  · ipureintro; exact Hle
  iexists τ', n
  iexact HQ

end proof

end EtcdGrove
end Perennial
