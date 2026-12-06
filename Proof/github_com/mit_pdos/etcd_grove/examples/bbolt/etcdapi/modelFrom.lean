/-
Lean-first (no Rocq counterpart).

The proof of `modelFrom`: the four closures meet `initSpec`, `stepSpec`, `equalSpec` and
`hashSpec` of `etcdapiS dec start`, for every decoder; `Partition` and `StepContext` are `nil`.
`Step` decodes its operation through `ioOk` (a boxed `Txn` and `Outcome` with what `dec` says), runs
`runTxn` and compares the results with `sameResults`; the verdict is `stepA`'s.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.modelFrom
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.runTxn
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameResults
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameState
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashState

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)
open github_com.anishathalye.porcupine

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem modelFrom.wp_proof (wp_runTxn : runTxn.spec (GF := GF) (hG := hG))
    (wp_sameResults : sameResults.spec (GF := GF) (hG := hG))
    (wp_sameState : sameState.spec (GF := GF) (hG := hG))
    (wp_hashState : hashState.spec (GF := GF) (hG := hG)) :
    modelFrom.spec (GF := GF) (hG := hG) := by
  intro l D
  wp_start as #Hs
  try wp_auto
  ipersist start
  wp_func_lits
  try wp_auto
  iapply HΦ
  iintro %dec
  unfold isModel isEqHash
  simp only
  isplitr
  · ipureintro; trivial
  isplitr
  · -- Init
    unfold initSpec
    iintro !> %Φ' _ HΦ'
    try wp_auto
    iapply HΦ'
    simp only [etcdapiS, bboltM, viaDec, bboltM']
    unfold repV
    iexists l
    isplitr
    · ipureintro; rfl
    iexact Hs
  isplitr
  · -- Step
    iright
    isplitr
    · ipureintro; exact ⟨trivial, nofun⟩
    unfold stepSpec
    iintro %k %v %s %i %o
    iintro !> %Φ' Hpre HΦ'
    simp only [etcdapiS]
    icases Hpre with ⟨-, #Hrep, #Hio⟩
    unfold repV
    icases Hrep with ⟨%ls, %Hv, #Hls⟩
    icases Hio with ⟨%a, %Hdec, #Hio⟩
    unfold ioRep
    icases Hio with ⟨%x, %y, %Hxy, #Htx, #Hout⟩
    obtain ⟨rfl, rfl⟩ := Hxy
    subst Hv
    have Hstep : (bboltM dec D).step s (boxTxn x, boxOut y) = stepA s a := by
      simp only [bboltM, viaDec, Hdec, Option.bind_some]; rfl
    unfold outOwn
    icases Hout with ⟨%Hk, #Hres⟩
    try wp_auto
    wp_apply wp_runTxn ls s x a.1 DFrac.discard $$ [$Hls $Htx] as %l2 %rs ⟨-, #Hl2, Hrs⟩
    try wp_auto
    rw [Hk]
    cases hk : a.2.known
    · wp_auto
      iapply HΦ'
      isplitr
      · iexists ls; isplitr; · ipureintro; rfl
        iexact Hls
      rw [Hstep]
      unfold stepA
      simp only [hk, _root_.true_or, ↓reduceIte, Option.isSome_some]
      isplitr
      · ipureintro; first | rfl | trivial
      unfold stepPost
      rw [Hstep]
      unfold stepA
      simp only [hk, _root_.true_or, ↓reduceIte]
      iexists l2; isplitr; · ipureintro; rfl
      rw [show (runTxnA s a.1).1 = (if a.1.writable = true ∧ a.1.commit = true then
        (runOpsA s a.1.writable a.1.ops).1 else s) from rfl]
      iexact Hl2
    · wp_auto
      wp_apply wp_sameResults rs y.Results' _ a.2.results (DFrac.own 1)
        DFrac.discard $$ [$Hrs $Hres] as %r ⟨-, -, %Hr⟩
      try wp_auto
      iapply HΦ'
      isplitr
      · iexists ls; isplitr; · ipureintro; rfl
        iexact Hls
      rw [Hstep]
      unfold stepA
      by_cases he : a.2.results = (runTxnA s a.1).2
      · simp only [hk, Bool.true_eq_false, _root_.false_or, he, ↓reduceIte, Option.isSome_some]
        isplitr
        · ipureintro; rw [Hr]; exact decide_eq_true (by rw [he]; rfl)
        unfold stepPost
        rw [Hstep]
        unfold stepA
        simp only [hk, Bool.true_eq_false, _root_.false_or, he, ↓reduceIte]
        iexists l2; isplitr; · ipureintro; rfl
        rw [show (runTxnA s a.1).1 = (if a.1.writable = true ∧ a.1.commit = true then
          (runOpsA s a.1.writable a.1.ops).1 else s) from rfl]
        iexact Hl2
      · simp only [hk, Bool.true_eq_false, _root_.false_or, he, ↓reduceIte, Option.isSome_none]
        isplitr
        · ipureintro; rw [Hr]; exact decide_eq_false (fun h => he (by rw [← h]; rfl))
        unfold stepPost
        rw [Hstep]
        unfold stepA
        simp only [hk, Bool.true_eq_false, _root_.false_or, he, ↓reduceIte]
        ipureintro; trivial
  isplitr
  · ipureintro; nofun
  isplitr
  · -- Equal
    unfold equalSpec
    iintro %k %j %v %w %s %t
    iintro !> %Φ' Hpre HΦ'
    simp only [etcdapiS]
    icases Hpre with ⟨#Hv, #Hw⟩
    unfold repV
    icases Hv with ⟨%la, %Hva, #Hla⟩
    icases Hw with ⟨%lb, %Hwb, #Hlb⟩
    subst Hva Hwb
    try wp_auto
    wp_apply wp_sameState la lb s t DFrac.discard DFrac.discard $$ [$Hla $Hlb] as %b ⟨-, -, %Hb⟩
    iapply HΦ'
    isplitl
    · iexists la; isplitr; · ipureintro; rfl
      iexact Hla
    isplitl
    · iexists lb; isplitr; · ipureintro; rfl
      iexact Hlb
    ipureintro; exact Hb.1
  iright
  unfold hashSpec
  iintro %k %v %s
  iintro !> %Φ' Hv HΦ'
  simp only [etcdapiS]
  unfold repV
  icases Hv with ⟨%ls, %Hvl, #Hls⟩
  subst Hvl
  try wp_auto
  wp_apply wp_hashState ls s DFrac.discard $$ [$Hls] as %h _
  iapply HΦ'
  iexists ls; isplitr; · ipureintro; rfl
  iexact Hls

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
