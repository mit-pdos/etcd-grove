/-
The proof of `time.now.atomicSpec` (`Spec/time/now_Atomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12, §14): S2's `wp_clockNowAU` (Perennial, `GooseLang/Ext/Clock/Specs.lean`),
the caller's update run at the read with S2's facts passed through (the boot's previous reading, the
step conditions `ClockStepSat` of the semantics, the boot's readings `machineHist` and their chain). No interim assumption. Lean-first.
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

theorem time.now.atomic_wp_proof :
    time.now.atomicSpec (GF := GF) (hG := hG) := by
  intro r Q
  wp_start as ⟨#Hlb, HAU⟩
  iapply (wp_clockNowAU (L := hG.goose_localGS) (G := hG.goose_globalGS) r) $$ Hlb
  inext
  iintro %sec %nsec %mono %τ' %prev %hist %Hn %Hle %Hprev %HR %Hh %Hc #Hm Hown
  iunfold readAU at HAU
  imod HAU $$ %sec %nsec %mono %τ' %prev %hist %Hle %Hprev %HR %Hh %Hc Hm Hown with ⟨Hown, HQ⟩
  imodintro
  iframe Hown
  iintro #Hlb' -
  iapply HΦ
  iframe Hlb'
  isplitr
  · ipureintro; exact Hn
  isplitr
  · ipureintro; exact Hle
  isplitr
  · ipureintro
    intro hS
    have h := (readingCond_eq _ _).1 (HR _ hS)
    have h2 : sint.Z mono < 2 ^ 60 := h.2.2.1
    exact ⟨h.2.2.2.1, h.2.2.2.2.2, h.2.1, by omega, h.2.2.2.2.1⟩
  iexists τ'
  iexact HQ

end proof

end EtcdGrove
end Perennial
