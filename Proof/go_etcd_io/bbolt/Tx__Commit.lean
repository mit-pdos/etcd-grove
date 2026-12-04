/-
The proof of `Spec/go_etcd_io/bbolt/Tx__Commit.lean` (U10i, `notes/bbolt-proof-plan.md`): the
internal `Tx.Commit_err.specV` (the same function), its error branch's `fmtErrorOk` dropped: first the
versioned `Tx.Commit.specV` (B8, the synced mark `boltSynced`), then `Tx.Commit.spec`, its instance at a
constant `Q`.
-/
module

public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Proof.go_etcd_io.bbolt.Tx__Commit_err
import all Spec.go_etcd_io.bbolt.ApiCrash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem Tx.Commit.wp_proofV
    (wp_Commit_errV : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Tx.Commit_err.specV (GF := GF) (hG := hG)) :
    Tx.Commit.specV (GF := GF) (hG := hG) := by
  intro _ _ _ nc tx γ T Q
  wp_start_folded as Hpre
  wp_apply wp_Commit_errV nc tx γ T Q _ .rfl $$ [Hpre] as %err ⟨Hdone, Hpost⟩
  · iexact Hpre
  iapply HΦ
  iframe Hdone
  icases Hpost with (⟨%He, %ν, HQ, #Hsy⟩ | ⟨%Hne, -, H⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iexists ν
    iframe HQ
    unfold boltSynced; iexact Hsy
  · iright; iframe; ipureintro; exact Hne

theorem Tx.Commit.wp_proof
    (wp_Commit_errV : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Tx.Commit_err.specV (GF := GF) (hG := hG)) :
    Tx.Commit.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc tx γ T Q
  wp_start_folded as Hpre
  wp_apply Tx.Commit.wp_proofV wp_Commit_errV nc tx γ T (fun _ => Q) $$ [Hpre] as %err ⟨Hdone, Hpost⟩
  · cases nc <;> iexact Hpre
  iapply HΦ
  iframe Hdone
  icases Hpost with (⟨%He, %ν, HQ, -⟩ | ⟨%Hne, (⟨%ν, HQ⟩ | H)⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iexact HQ
  · iright
    isplitr
    · ipureintro; exact Hne
    ileft; iexact HQ
  · iright
    isplitr
    · ipureintro; exact Hne
    iright
    cases nc <;> iexact H

end proof

end bbolt
end EtcdGrove
end Perennial
