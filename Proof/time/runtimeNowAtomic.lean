/-
The proof of `time.runtimeNow.atomicSpec` (`Spec/time/runtimeNowAtomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's proof of `time.runtimeNow`, the caller's update passed to
`now()`. Lean-first.
-/
module

public import Spec.time.runtimeNowAtomic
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

theorem time.runtimeNow.atomic_wp_proof
    (wp_now : time.now.atomicSpec (GF := GF) (hG := hG)) :
    time.runtimeNow.atomicSpec (GF := GF) (hG := hG) := by
  intro r Q
  wp_start as ⟨#Hlb, HAU⟩
  wp_auto
  wp_apply (wp_now r Q) $$ [$Hlb $HAU] as %sec %nsec %mono ⟨%Hn, %Hle, %HS3, #Hlb', HQ⟩
  wp_end
  iframe Hlb' HQ
  ipureintro; exact ⟨Hn, Hle, HS3⟩

end proof

end EtcdGrove
end Perennial
