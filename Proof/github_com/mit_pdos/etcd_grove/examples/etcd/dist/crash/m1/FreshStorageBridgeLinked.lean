module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartStartBridgeLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend storage
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
theorem freshStorage_to_guardedRow (hP : mvcc.api.persistent.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (p lw ρ g_t : GName)
    (d : mvcc.KBReal) (Pk : IProp GF)
    (htie : E.BkTie = srvBkTie d) :
    mvccBackend E.γ TimerSlot.callerShare (etcdStorage d) Pk ∗
      TimerSlot.observing E.γ d g_t ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
        srvRetired ρ -∗ TimerSlot.observing E.γ d g_t ={N}=∗
        mvccBackend E.γ TimerSlot.quarter (etcdStorage d) Pk) ∗
      lendRead lw false ∗ (srvRetired ρ ={⊤}=∗ lendRead lw false) ∗ unbumpWit lw ∗
      ghostVar p (1 : Qp).half ρ ∗
      srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗
      dghostVar E.γlv (DFrac.own (1 : Qp).half) false ={⊤}=∗
    mvccBackend E.γ (1 : Qp).half (etcdStorage d) Pk ∗
      inv shareN (srvShare E.γ d E.γl) ∗
      (SnapshotRow.guarded p hSnap).be s E lw := by
  iintro ⟨HmB, Hobs, HretT, Hgl, HlendW, Hub, Hp, Hbe, Hgbe, #Hro, Hpl, Hrt, Hlv⟩
  icases ((hP.2.2.2.2.2.2.2.2.2 E.γ (etcdStorage d) Pk).fractional (1 : Qp).half TimerSlot.quarter).1
    $$ HmB with ⟨HmB2, HmS⟩
  imod inv_alloc shareN ⊤ (srvShare E.γ d E.γl) $$ [HmS] with #Hsh
  · inext; iunfold srvShare; ileft; iexists Pk; iexact HmS
  ihave HtimerW : iprop(∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
      srvRetired ρ -∗ TimerSlot.observing E.γ d g_t ={N}=∗ srvShareQ E.γ d) $$ [HretT]
  · iintro %N %h1 %h2 #Hretρ Hobs'
    imod HretT $$ %N %h1 %h2 Hretρ Hobs' with Hq
    imodintro; iunfold srvShareQ; iexists Pk; iexact Hq
  icases SnapshotRow.packGuarded p lw ρ g_t E.γ d $$ [$Hp $HlendW $Hobs $HtimerW] with ⟨Hflag, Hown⟩
  imodintro
  iframe HmB2 Hsh
  iapply ((SnapshotRow.guarded p hSnap).view s E lw).2
  isplitl [Hbe Hgbe Hpl Hrt Hlv Hgl Hub]
  · iunfold srvBeOwnLent
    iexists d
    iframe Hbe Hgbe Hro Hpl Hrt Hlv Hsh Hub Hgl
    ipureintro; exact htie
  iframe Hflag
  iexists d
  iframe Hsh Hown
  ipureintro; exact htie

end bridge
end Perennial.EtcdGrove.etcd_dist.Skel
