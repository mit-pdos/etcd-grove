/- Reassemble the apply thread's backend after the physical snapshot swap. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerReturnLinked

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Restore has already given one quarter to the timer. Split the remaining
three quarters between the apply thread and the server's share invariant.
The two withdrawal rights stay with the newly installed backend. -/
theorem incomingShareGuarded (Hp : mvcc.api.persistent.law (GF := GF))
    (p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (lw : GName) (d : mvcc.KBReal) (P : IProp GF)
    (htie : E.BkTie = srvBkTie d) :
    mvccBackend E.γ TimerSlot.callerShare (etcdStorage d) P ∗
      srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗
      dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗ lendRead lw false ∗ unbumpWit lw ∗
      SnapshotRow.lendReturn p lw ∗ SnapshotRow.timerOwn p E.γ d (1 : Qp).half.half ={⊤}=∗
    mvccBackend E.γ (1 : Qp).half (etcdStorage d) P ∗
      inv shareN (srvShare E.γ d E.γl) ∗ (SnapshotRow.guarded p hSnap).be s E lw := by
  iintro ⟨Hmv, Hbe, Hg, #Hro, Hpool, Hrt, Hlv, Hread, Hub, Hreturn, Htimer⟩
  icases ((Hp.2.2.2.2.2.2.2.2.2 E.γ (etcdStorage d) P).fractional
    (1 : Qp).half (1 : Qp).half.half).1 $$ Hmv with ⟨Hmv, Hq⟩
  imod inv_alloc shareN ⊤ (srvShare E.γ d E.γl) $$ [Hq] with #Hsh
  · inext; iunfold srvShare; ileft; iexists P; iexact Hq
  imodintro
  isplitl [Hmv]; · iexact Hmv
  isplitr; · iexact Hsh
  iapply ((SnapshotRow.guarded p hSnap).view s E lw).2
  isplitl [Hbe Hg Hpool Hrt Hlv Hread Hub]
  · iunfold srvBeOwnLent
    iexists d
    iframe Hbe Hg Hro Hpool Hrt Hlv Hsh Hread Hub
    ipureintro; exact htie
  isplitl [Hreturn]; · iexact Hreturn
  iexists d
  isplitr; · ipureintro; exact htie
  isplitr; · iexact Hsh
  iexact Htimer

end Perennial.EtcdGrove.etcd_dist.Skel
