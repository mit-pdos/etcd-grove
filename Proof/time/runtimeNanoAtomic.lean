/-
The proof of `time.runtimeNano.atomicSpec` (`Spec/time/runtimeNanoAtomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's proof of `time.runtimeNano`, the caller's update passed to
`now()`. Lean-first.
-/
module

public import Spec.time.runtimeNanoAtomic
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

theorem time.runtimeNano.atomic_wp_proof
    (wp_now : time.now.atomicSpec (GF := GF) (hG := hG)) :
    time.runtimeNano.atomicSpec (GF := GF) (hG := hG) := by
  intro r Q
  wp_start as ⟨#Hlb, HAU⟩
  wp_auto
  wp_apply (wp_now r Q) $$ [$Hlb $HAU] as %sec %nsec %mono ⟨%-, %Hle, #Hlb', ⟨%τ', %n, HQ⟩⟩
  wp_if_destruct
  · wp_end
    isplitr
    · ipureintro; word
    iexists mono, τ', n
    iframe Hlb' HQ
    ipureintro
    refine ⟨Hle, ?_⟩
    unfold _root_.Perennial.time.nanoOf
    rw [if_pos (by word)]
  · wp_end
    isplitr
    · ipureintro; word
    iexists mono, τ', n
    iframe Hlb' HQ
    ipureintro
    refine ⟨Hle, ?_⟩
    unfold _root_.Perennial.time.nanoOf
    rw [if_neg (by word)]

end proof

end EtcdGrove
end Perennial
