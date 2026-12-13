/- I-S, I-W. Restart evidence for a torn snapshot above the opened index. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTake
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- At a restart with an opened backend below j, a saved fragment
suffices to find the actual pinned file. No new receipt is presumed. -/
theorem bornOpen_savedAbove (R : Roots) (sd : GoString) (γsd γf γc : GName)
    (WLb : Nat → IProp GF) (g : DataGB) (M : GMap w64 Data) (E : GMap w64 Unit)
    (u : Nat) (j : w64) (hj : u < uint.nat j) :
    snapCrash.snapDirRawM (GF := GF) R sd γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E ∗
    floorCeilB γf γc u ∗ ([∗map] k ↦ D ∈ M, imgPinB g k D) ∗
    (Robust.SDK (bkImage.srvSnapSd γsd γf) (uint.nat j) ∨ snapSaved γsd j) ⊢
    snapCrash.snapDirRawM R sd γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E ∗
    floorCeilB γf γc u ∗ ([∗map] k ↦ D ∈ M, imgPinB g k D) ∗
    ∃ D : Data, ⌜E !! j ≠ none ∧ M !! j = some D⌝ ∗ imgPinB g j D := by
  iintro ⟨Hraw, Hf, Hp, Hs⟩
  ihave ⟨Hf, #Hsv⟩ : iprop(floorCeilB γf γc u ∗ snapSaved γsd j) $$ [Hf Hs]
  · iunfold Robust.SDK at Hs
    icases Hs with ((%hz | ⟨%k, %he, #Hk⟩) | #H)
    · exfalso; omega
    · have hk : k = j := by word
      subst k
      iunfold bkImage.srvSnapSd at Hk
      icases Hk with (⟨-, #H⟩ | #Hlb)
      · iframe Hf H
      · icases floorCeilB_lb γf γc u (uint.nat j) $$ Hf Hlb with ⟨-, %hle⟩
        exfalso; omega
    · iframe Hf H
  icases snapCrash.snapDirRawM_saved R sd γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E j
    (floorCeilB γf γc u) $$ [] Hf Hsv Hraw with ⟨Hraw, Hf, %D, %he, -⟩
  · iintro Hf Hr
    ihave #Hlb := rmLiveB_lb γf WLb j $$ Hr
    icases floorCeilB_lb γf γc u (uint.nat j) $$ Hf Hlb with ⟨-, %hle⟩
    exfalso; omega
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun k V => imgPinB g k V) he.2).1 $$ Hp with ⟨#Hi, Hback⟩
  iframe Hraw Hf
  isplitl [Hback]
  · iapply Hback; iexact Hi
  iexists D; iframe Hi; ipureintro; exact he

end Perennial.EtcdGrove.etcd_dist.Skel
