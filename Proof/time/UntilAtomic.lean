/-
The proof of `time.Until.atomicSpec` (`Spec/time/UntilAtomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's proof of `time.Until` (Perennial, `Proof/time/Until.lean`), the
caller's update passed to the one clock read of each path: `runtimeNano()` for a `t` with a monotonic
reading (the model has no `synctest` bubble: `runtimeIsBubbled()` is `false`), `Now()` otherwise.
Until the S2 swap (2026-12-06) the interim axiom `time.Until.interim_atomic_wp_proof`. Lean-first.
-/
module

public import Spec.time.UntilAtomic
public import Spec.time.NowAtomic
public import Spec.time.runtimeNanoAtomic
public import Perennial.Spec.time.runtimeIsBubbled
public import Perennial.Spec.time.subMono
public import Perennial.Spec.time.Time__Sub
public import Perennial.Proof.time.PtrMethods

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

theorem time.Until.atomic_wp_proof
    (wp_runtimeIsBubbled : _root_.Perennial.time.runtimeIsBubbled.spec (GF := GF) (hG := hG))
    (wp_runtimeNano : time.runtimeNano.atomicSpec (GF := GF) (hG := hG))
    (wp_subMono : _root_.Perennial.time.subMono.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG))
    (wp_Time_Sub : _root_.Perennial.time.Time.Sub.spec (GF := GF) (hG := hG)) :
    time.Until.atomicSpec (GF := GF) (hG := hG) := by
  intro r t Q
  wp_start as ⟨#Hclk, HAU⟩
  ihave #Hi := _root_.Perennial.time.isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  repeat' (first | wp_if_destruct |
    wp_apply wp_runtimeIsBubbled |
    wp_apply (wp_runtimeNano r Q) $$ [$Hclk $HAU] as %x ⟨%Hx, ⟨%mono, %τ', %n, #Hlb, %Hmono, HQ⟩⟩ |
    wp_apply wp_subMono as %d %Hd |
    wp_apply (wp_Now r Q) $$ [$Hpkg $Hclk $HAU] as %now ⟨%mono, %s, %τ', %n, HQ, #Hlb, %Hmono, #Hs, %-⟩ |
    wp_apply wp_Time_Sub as %d - |
    wp_apply _root_.Perennial.time.Time.wp_ptr_Sub_of wp_Time_Sub $$ [$t] as %d t)
  all_goals wp_end
  · iexists mono, s, τ', n
    iframe HQ Hlb Hs
    ipureintro
    refine ⟨Hmono, fun h => ?_⟩
    exact absurd Hif (of_decide_eq_true h)
  · iexists mono, sn, τ', n
    iframe HQ Hlb Hsn
    ipureintro
    exact ⟨Hmono.1, fun _ => by rw [← Hmono.2]; exact Hd⟩

end proof

end EtcdGrove
end Perennial
