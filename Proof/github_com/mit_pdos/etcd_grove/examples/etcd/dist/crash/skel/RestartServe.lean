/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the born member invariant serves every data operation's update** (design
§2-§3, I-B/I-S; risk R1, the nested update, on the restart and run paths). The lemma `memberInvB_serves` is used
once per operation:
- the restart's `RecoverSnapshotBackend`: `oldbe.Close()`, then `OpenSnapshotBackend`'s rename and `syncDir`
  (`storage/backend.go:113-121, 71-75`);
- the live install's rename, `syncDir` and `Release` (`server.go`, `applySnapshot`);
- rafthttp's `SaveDBFrom`.

Each such operation's spec (`dataOp.spec`, `Specs/RsComp.lean`) asks its client for `dataStepAU` over `dataAbs ½`.
`memberInvB` provides it by opening at the operation's commit with the generation's `notCrashed`. The crashed arm is
refuted by that token. The commit closes the invariant at the new state, whose coupling `MOk` the operation's pure
law (K1's, cited at each instance) gives. The operation's precondition `pre` is what the store knows (its payload);
the client learns it at the commit.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.RsComp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs Perennial.EtcdGrove.Robust

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable (K : RsK1) [hK : Pos.Countable K.Dat]

/-- **The member invariant serves a data step** (I-B, I-S). Given the step's pure law, `memberInvB` gives the
`osAUncX` the operation asks for, at any outer mask containing the invariant's namespace. The commit's result is
`True`. -/
theorem memberInvB_serves (γd γa γt : GName) (f : K.Dat → K.Dat) (pre : K.Dat → Prop) (M : CoPset)
    (hN : (↑memberBN : CoPset) ⊆ M)
    (hlaw : ∀ d A, K.MOk d A → pre d → K.MOk (f d) A) :
    ⊢ memberInvB (L := L) K γd γa γt -∗
      dataStepAU (L := L) K γd f pre (fun _ _ => iprop(True)) M := by
  iintro #Hinv
  unfold dataStepAU
  iapply osAUncX_coiter (fun d => dataAbs K γd (1 : Qp).half d)
    (fun d (_ : Unit) => iprop(⌜pre d⌝ ∗ dataAbs K γd (1 : Qp).half (f d))) (fun _ _ => iprop(True))
    (iprop(True)) M $$ [] []
  · iintro !> -
    unfold osAUncXPre
    iintro Hnc
    iunfold memberInvB at Hinv
    imod inv_acc hN $$ Hinv with ⟨Hi, Hclose⟩
    imod Hi with (HB | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    iunfold memberBodyB at HB
    icases HB with ⟨%d, %A, Hd, HA, %hok⟩
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ M \ ↑memberBN from Std.LawfulSet.empty_subset)) with Hmc
    imodintro
    iexists d
    iframe Hd Hnc
    isplit
    · iintro Hd
      imod Hmc with -
      imod Hclose $$ [Hd HA] with -
      · inext; ileft; iunfold memberBodyB; iexists d, A; iframe Hd HA; ipureintro; exact hok
      imodintro; itrivial
    · iintro %_ ⟨%hpre, Hd⟩
      imod Hmc with -
      imod Hclose $$ [Hd HA] with -
      · inext; ileft; iunfold memberBodyB; iexists (f d), A; iframe Hd HA; ipureintro; exact hlaw d A hok hpre
      imodintro; itrivial
  · itrivial

end serve

end Skel
end EtcdGrove
end Perennial
