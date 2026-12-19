/-
The proof of `Spec/go_etcd_io/bbolt/Tx__Commit.lean` (U10i, `notes/bbolt-proof-plan.md`): the
internal `Tx.Commit_err.spec` (the same function) at the carrier `R ∗ (R -∗ update)` (its error arm gives the
carrier back whole, `R` kept and the wand dropped), its error branch's `fmtErrorOk` dropped and the synced
mark sealed as `boltSynced` (B8), as is the pre-version's mark in the update's commit (B8′).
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

theorem Tx.Commit_storage.wp_proof
    (wp_Commit_err : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Tx.Commit_err.spec (GF := GF) (hG := hG)) :
    Tx.Commit_storage.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc tx γ T Q R
  wp_start_folded as Hpre
  -- the carrier `P := R ∗ (R -∗ update)`, turned into the update only at the commit point (`Tx.Commit_err.spec`'s
  -- carrier, given back whole on the uncommitted error arm); B8′: the update's pre-version mark, `boltSynced` unsealed
  have hP : R ∗ (R -∗ ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q) ⊢
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ syncedB (bnsOf γ.gs γ.lvl) ν ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q := by
    refine wand_elim_right.trans ?_
    unfold boltSynced; exact .rfl
  wp_apply wp_Commit_err nc tx γ T Q _ hP $$ [Hpre] as %err ⟨Hdone, Hcld, Hwr, Hpost⟩
  · iexact Hpre
  iapply HΦ
  iframe Hdone Hcld Hwr
  icases Hpost with (⟨%He, %ν, HQ, #Hsy⟩ | ⟨%Hne, #Hfmt, H⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iexists ν
    iframe HQ
    unfold boltSynced; iexact Hsy
  · iright
    isplitr
    · ipureintro; exact Hne
    iframe Hfmt
    icases H with (HQ | ⟨HR, -⟩)
    · ileft; iexact HQ
    · iright; iexact HR

theorem Tx.Commit_fmt.wp_proof
    (hCommit : Tx.Commit_storage.spec (GF := GF) (hG := hG)) :
    Tx.Commit_fmt.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc tx γ T Q R
  wp_start_folded as Hpre
  wp_apply hCommit nc tx γ T Q R $$ Hpre as %err ⟨Hdone, Hcld, Hwr, Hpost⟩
  iapply HΦ
  iframe Hdone Hcld Hwr
  icases Hpost with (H | ⟨%hne, #Herr, H⟩)
  · ileft; iexact H
  · iright; iframe H
    isplitr
    · ipureintro; exact hne
    iapply storageErr_fmt _ $$ Herr

theorem Tx.Commit.wp_proof
    (hCommit : Tx.Commit_fmt.spec (GF := GF) (hG := hG)) :
    Tx.Commit.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc tx γ T Q R
  wp_start_folded as Hpre
  wp_apply hCommit nc tx γ T Q R $$ Hpre as %err ⟨Hdone, Hcld, Hwr, Hpost⟩
  iapply HΦ
  iframe Hdone Hcld Hwr
  icases Hpost with (H | ⟨%hne, -, H⟩)
  · ileft; iexact H
  · iright; iframe H; ipureintro; exact hne

end proof

end bbolt
end EtcdGrove
end Perennial
