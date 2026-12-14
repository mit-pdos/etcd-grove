/- I-L. The server's KV mirror at the combined writer link. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieChan

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 520000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
  [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Both mirror writes in `srvApi.envAus_tie_link_at` keep the same
apply state. Retain the counter for that exact generation while the
server updates its published eighth of the KV mirror. -/
theorem consInv_writerLink_at (γ0 : ApplyNames) (Rw : TRow GF) (γ : SrvRaft) (γw : GName) (nm : SrvLate)
    (γr : ReadNames) (k0 : Nat) (γb : GName) (s : ApplyState) (hpd : s.pending = true) :
    latePub (GF := GF) γw nm ∗ consInv γ0 Rw (writerLink (srvLink γ γw) γr k0 γb) ∗
      ghostVar γ0.st (1 : Qp).half s ⊢
    ghostVar γ0.st (1 : Qp).half s ∗ ixLinkAt γ nm s ∗
      (ixLinkAt γ nm s -∗ consInv γ0 Rw (writerLink (srvLink γ γw) γr k0 γb)) := by
  iintro ⟨#Hp, Hi, Hst⟩
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s0, %mi, %w, Hc, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold consLk at HL
  isimp only [writerLink] at HL
  icases HL with (⟨⟨HB, -⟩, -⟩ | ⟨#He, HI, Hil⟩)
  · iexfalso; iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  ihave ⟨Hix, Hback⟩ := srvLink_open (γ0.withPh π) γ γw nm s $$ [HI]
  · isplitr
    · iexact Hp
    iunfold consLk
    iright
    iframe He HI
  icases Hix with (⟨Hix, Hf, Hsl⟩ | Hlent)
  rotate_left
  · iunfold lentAt at Hlent
    icases Hlent with ⟨%h, -⟩
    exfalso; rw [hpd] at h; exact absurd h (by decide)
  iframe Hst Hix
  iintro Hix
  ihave HL := Hback $$ %s [Hix Hf Hsl]
  · ileft; iframe Hix Hf Hsl
  iunfold consLk at HL
  icases HL with (⟨HB, -⟩ | ⟨-, HI⟩)
  · iexfalso; iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  iunfold consInv
  iexists π, l, s, mi, w
  iframe Hc Hr Hir
  isplitl [Hk Hs Hrest]
  · ileft
    iunfold consInvAt
    iframe Hk Hs Hrest
  iunfold consLk
  iright
  isimp only [writerLink]
  iframe He HI Hil

end Perennial.EtcdGrove.etcd_dist.Skel
