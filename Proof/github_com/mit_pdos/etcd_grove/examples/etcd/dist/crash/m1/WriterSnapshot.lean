/- I-L. Moving the live writer link to a materialized snapshot. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublish
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHook
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterMirror
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLink

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 640000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- I-L. Once published, the combined link at a physical view is exactly
the server component and the writer agreement at that view. -/
theorem writerLink_opened (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat)
    (γil : GName) (s : ApplyState) (nm : SrvLate) :
    latePub (GF := GF) γw nm ∗ consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢
      consLk γ (srvLink γr.raft.raft γw) s ∗ restLinkAt γr k0 γ.ph.ls s := by
  iintro ⟨#Hp, HL⟩
  iunfold consLk at HL
  isimp only [writerLink] at HL
  icases HL with (⟨⟨HB, -⟩, -⟩ | ⟨#He, HI, Hil⟩)
  · iexfalso; iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]
  iframe Hil
  iunfold consLk
  iright
  iframe He HI

/-- I-L. Reassemble the writer at the server link's current physical view. -/
theorem writerLink_close_opened (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat)
    (γil : GName) (s : ApplyState) (nm : SrvLate) :
    latePub (GF := GF) γw nm ∗ consLk γ (srvLink γr.raft.raft γw) s ∗ restLinkAt γr k0 γ.ph.ls s ⊢
      consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s := by
  iintro ⟨#Hp, HL, Hil⟩
  iunfold consLk at HL
  icases HL with (⟨HB, -⟩ | ⟨#He, HI⟩)
  · iexfalso; iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]
  iunfold consLk
  iright
  isimp only [writerLink]
  iframe He HI Hil

/-- I-L. The swap installs the new generation's half at its image index.
Restoring the mirror leaves that half and its prefix evidence in place. -/
theorem snapLink_writer (γr : ReadNames) (γw : GName) (k0 : Nat) (γil : GName) :
    SnapLink γr γw (writerLink (srvLink (GF := GF) γr.raft.raft γw) γr k0 γil) where
  move γ := lkMoveK_writer γ γr.raft.raft γw γr k0 γil
  hook γ := lkStepR_writer_hook γ γr.raft.raft γw γr k0 γil
  mirror γ nm := consInv_writerLink_at γ TRow.triv γr.raft.raft γw nm γr k0 γil
  swap γ π s s' A h0 hps he hp hA := by
    iintro ⟨Hh, Hu, Hls, #HA, HL⟩
    iunfold lendHalf at Hh
    icases Hh with ⟨%nm, #Hp, Hh⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, -⟩
    ihave Hhh : lendHalf (GF := GF) γw false $$ [Hh]
    · iunfold lendHalf; iexists nm; iframe Hp Hh
    imod srvLink_lendCore γ γr.raft.raft γw π s s' hps $$ [$Hhh $Hu $HL] with ⟨Hu, HL, HX⟩
    ihave Hil := restLink_of_opened γr k0 π s' A h0 he hp hA $$ [$Hls $HA]
    imodintro
    iframe Hu HX
    iapply writerLink_close_opened (γ.withPh π) γr γw k0 γil s' nm $$ [$Hp $HL $Hil]
  restore γ nm n s A pd hn hok he := by
    iintro ⟨Ho, Hm, #HA, HL, Hsl⟩
    iunfold lentOut at Ho
    icases Ho with ⟨#Hp, Ho⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    ihave Ho' : lentOut (GF := GF) γw nm n $$ [Ho]
    · iunfold lentOut; iframe Hp Ho
    imod srvLink_relink_restore γ γr.raft.raft γw nm n s A pd hn hok he $$ [$Ho' $Hm $HA $HL $Hsl] with ⟨HL, Hh⟩
    imodintro
    iframe Hh
    iapply writerLink_close_opened γ γr γw k0 γil s nm $$ [$Hp $HL $Hil]

end Perennial.EtcdGrove.etcd_dist.Skel
