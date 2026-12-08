/-
The proof of `time.Now.atomicSpec` (`Spec/time/NowAtomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's proof of `time.Now` (Perennial, `Proof/time/Now.lean`), the
caller's update passed to `runtimeNow()`. Until the S2 swap (2026-12-06) the interim axiom
`time.Now.interim_atomic_wp_proof`. Lean-first.
-/
module

public import Spec.time.NowAtomic
public import Spec.time.runtimeNowAtomic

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

theorem time.Now.atomic_wp_proof
    (wp_runtimeNow : time.runtimeNow.atomicSpec (GF := GF) (hG := hG)) :
    time.Now.atomicSpec (GF := GF) (hG := hG) := by
  intro r Q
  wp_start as ⟨#Hlb, HAU⟩
  ihave #Hi := _root_.Perennial.time.isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  wp_apply (wp_runtimeNow r Q) $$ [$Hlb $HAU] as %sec %nsec %mono ⟨%Hn, %Hle, #Hlb', ⟨%τ', %n, HQ⟩⟩
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals wp_end
  · iexists (W64 0), sn, τ', n
    iframe Hlb' Hsn HQ
    ipureintro
    refine ⟨Hle, fun h => ?_⟩
    rw [_root_.Perennial.time.Time.hasMono_small_wall _ Hn.1 (by omega)] at h; cases h
  · iexists mono, sn, τ', n
    iframe Hlb' Hsn HQ
    ipureintro
    exact ⟨Hle, fun _ => rfl⟩
  · iexists mono, sn, τ', n
    iframe Hlb' Hsn HQ
    ipureintro
    refine ⟨Hle, fun h => ?_⟩
    rw [_root_.Perennial.time.Time.hasMono_small_wall _ Hn.1 (by omega)] at h; cases h

end proof

end EtcdGrove
end Perennial
