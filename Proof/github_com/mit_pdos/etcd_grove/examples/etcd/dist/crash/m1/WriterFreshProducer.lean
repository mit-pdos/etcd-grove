/- I-B, I-L. The first open permits the boot window at index zero. The
saved index must still cover the batch's last write, even in that window. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenGate

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Keep the gate outside the write link so that gatedLink_release recovers crLink. -/
theorem lkCertHeld_writer_phase (threshold : Nat) (γ : ApplyNames) (γr : ReadNames)
    (k0 : Nat) (lw γl γb : GName) :
    srvRaftLogInv (GF := GF) γr.raft ∗ (⌜γ.ph.m0.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) ⊢
      lkCertHeld γ (writerLink (gatedLink threshold γb (writeLink (revisionLink γr lw))) γr k0 γl)
        (srvPr γr k0 γ.ph.ls)
        (fun v m => iprop(ilCert γr k0 (uint.nat γ.ph.m0.1) v m ∗ (⌜m = W64 0⌝ ∨ monoNatLbOwn γb threshold)))
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) := by
  iintro H
  ihave #HW := lkCertW_writer_phase threshold γ (writeLink (revisionLink γr lw)) γr k0 γl γb $$ H
  iunfold lkCertW at HW
  unfold lkCertHeld batchWrites savedWrites
  iintro !> %v ⟨HPr, %e, Hf, Hguard⟩
  ihave Hc := HW $$ %v HPr
  iunfold commitLkW at Hc
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  ihave %hle : ⌜uint.Z e ≤ uint.Z m⌝ $$ [HL Hguard Hf]
  · iunfold consLk at HL
    isimp only [writerLink, gatedLink, writeLink] at HL
    icases HL with (⟨⟨HB,-⟩,-⟩ | ⟨-,⟨⟨-,He⟩,-⟩,-⟩)
    · icases Hguard with (%h | ⟨%nm,#Hn⟩)
      · ipureintro; exact Int.le_trans h hge
      · iexfalso
        iapply srvLink_B_pub γr.raft.raft lw nm $$ [HB]
        iframe Hn
        iExactEq HB; rfl
    iunfold lastWriteHalf at Hf He
    icombine Hf He gives %hag
    ipureintro; rw [hag.2]; exact hok.1
  imod Hc $$ %s %m %hpd %hok %hge HL with ⟨HL,HPr,#HC⟩
  imodintro; isplitl [HL]; · iexact HL
  isplitl [HPr]; · iexact HPr
  isplitr; · iexact HC
  iexists e; iframe Hf Hguard
  ipureintro; exact hle

end Perennial.EtcdGrove.etcd_dist.Skel
