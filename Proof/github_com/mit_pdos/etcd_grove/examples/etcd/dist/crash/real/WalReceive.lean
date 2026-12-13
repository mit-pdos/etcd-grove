/- I-W, I-S. The WAL consumes evidence from an accepted snapshot. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GoGlobalContext] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-S, I-W. The evidence from the store at acceptance. A file saved by
the HTTP handler alone does not imply that the store recorded its index. -/
def receivedAtF (γf : GName) (j : w64) : IProp GF :=
  iprop(bkImage.snapRecF γf j ∨ monoNatLbOwn γf (uint.nat j))

instance receivedAtF_persistent (γf : GName) (j : w64) :
    Persistent (receivedAtF (GF := GF) γf j) := by
  unfold receivedAtF; infer_instance

/-- I-S. In the receive transition, record a held index exactly once,
using the data store's authority and its existing receive update. -/
theorem recRowB_receive [HasExt Fs.fsExt] (γrc γf : GName) (WLb : Nat → IProp GF) (d d' : DA) (j : w64) (h : rcAtF γf γrc)
    (hkeep : ∀ k : Nat, d.snaps !! k ≠ none → d'.snaps !! k ≠ none) (hj : d'.snaps !! uint.nat j ≠ none) :
    ⊢ recRowB (GF := GF) γrc γf WLb d ==∗ recRowB γrc γf WLb d' ∗ receivedAtF γf j := by
  iintro H
  imod recRowB_record γrc γf WLb d d' j h hkeep hj $$ H with ⟨H, #Hr⟩
  imodintro; iframe H
  iunfold receivedAtF; ileft; iexact Hr

/-- I-S. A receiver already past this index needs no map update. -/
theorem receivedAtF_of_floor (γf : GName) (j : w64) :
    monoNatLbOwn (GF := GF) γf (uint.nat j) ⊢ receivedAtF γf j := by
  iintro H
  iunfold receivedAtF; iright; iexact H

/-- I-W. The directory fact at Ready and the store's evidence at the same
index discharge the received WAL hook, including the released case. -/
theorem receivedAtF_sd (γd γf : GName) (j : w64) :
    receivedAtF (GF := GF) γf j ∗ snapSaved γd j ⊢ □ bkImage.srvSnapSd γd γf j := by
  iintro ⟨#H, #Hs⟩
  imodintro
  iunfold bkImage.srvSnapSd
  iunfold receivedAtF at H
  icases H with (Hr | Hlb)
  · ileft; iframe Hr Hs
  · iright; iexact Hlb

/-- I-W, I-S. The received branch of raftNode.start's SaveSnap. Pass the
accepted receipt and the node's local saved-file fact to the actual WAL
history update. No ownership of the receipt map is needed here. -/
theorem saveSnap_received (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF)
    (v : WalView) (m : SnapshotMetadataM) (γd γf : GName)
    (hloc : γn.snapLoc id = some γd) (hsd : νk.sd = bkImage.srvSnapSd γd γf)
    (hst : WalSnapStep v m) (hb : uint.nat m.Index' ≤ 2 ^ 61 - 1) :
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewK νk (v, none) -∗ snapshotValid γn.cl (SnapshotM.mk [] m) -∗
      receivedAtF γf m.Index' -∗
      □ (∀ g, ⌜γn.snapLoc id = some g⌝ -∗ snapSaved g m.Index') -∗
      □ νk.bc -∗
      AU <{ ∃∃ (Hs : WalHist) (c : Nat), walHistShK νk.γs (1 : Qp).half Hs ∗ νk.ab Hs c }> @ ↑rnDurKN, ∅
        <{ walHistShK νk.γs (1 : Qp).half (Hs ++ [WalOpG.snap m true]) ∗ νk.ab (Hs ++ [WalOpG.snap m true]) c,
          COMM walAppendOkK γn.cl νk.sd νk.rk (Hs ++ [WalOpG.snap m true]) ∗
            rnWalViewK νk ({ v with pend := some m }, none) }> := by
  iintro #Hinv Hview #Hsv #Hrec #Hss #Hbc
  ihave #Hfile := Hss $$ %γd %hloc
  ihave #Hsd : □ νk.sd m.Index' $$ []
  · rw [hsd]
    iapply receivedAtF_sd γd γf m.Index' $$ [$Hrec $Hfile]
  iapply rnDurK_saveSnap_law_holds γn id νk h v m true hst hb $$ Hinv Hview Hsv Hsd Hss Hbc

end Perennial.EtcdGrove.etcd_dist.Skel
