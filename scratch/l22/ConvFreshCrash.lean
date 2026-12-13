/- I-W, I-R. The WAL half of recovery at the actual X04 member. -/

import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOpenPins
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCrashW33
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULentImg0


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/- T1 lead 22, convergence experiment (rule 1): the producer `walKeep_crashK_img0` (mark 0 allowed) feeding the
fresh path's crash exit, `ImgR.walCrash` at the real member (the same consumer as `walOpen`'s, whose `RestW` carries
`savedBootR`), with the fresh keep's resources after `Start`. `hfloor` is the one fact the producer does not give:
it marks where the fact is lost. -/
theorem freshWalCrash_img0 (a : Inputs) :
    let R := member c d bl i (pinInputs a)
    ∀ (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γn : SrvRaft) (νk : WalNamesK etcdDistGF)
      (h : WalH etcdDistGF) (m : Nat),
    γn.cl = (memberClD c d bl).γ.cl →
    νk.sd = bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf →
    (∃ cid, h.md = walMetaEnc (memberIdD d i) cid) →
    (∀ w' σ, walP1Cut walSnapHistR h.md w' → w'.contents? = some σ → (memberClD c d bl).γ.cl.bootLen ≤ σ.commit) →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := etcdDistGF) γn;
    ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf)
      iprop(memberRowsD c d bl i ∗ rnDurInvK γn (memberIdD d i) νk h ∗ isCluster γn.cl srvClusterN ∗
        (∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝) ∗ □ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb νk.γc j)
      iprop(token νk.tk ∗ nodeCrashTok γn.cl (memberIdD d i) νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L (memberWalLoc (memberNameD d i)) h m)) := by
  intro R L γd γf γn νk h m hcl hsd hmd hfloor
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) γn
  intro L' Q V' hL' hQ
  have hctx' : atCtx L' = L' := by unfold atCtx; rw [← hL']
  dsimp only [walKeep_crash.spec, R, member, ImgR.ofParts, parts, memberParts, extra, realExtra, WalU.RestW, pinInputs, realSD]
  iintro ⟨#Hmem, #Hinv, #Hcl, #Hh, #Hconv⟩ ⟨Hlc, Htk, Hnt, Hst, HWS⟩ HCW Hcr
  ihave HCW0 : Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
      Fs.osInv (L := atCtx L') $$ [HCW]
  · iExactEq HCW; rw [hctx']; rfl
  have hk := walKeep_crashK_img0 L L' (memberWalLoc (memberNameD d i)) Q hQ V' γn (memberIdD d i) νk h m
    (rnCommitLb νk.γc) (fun _ => by iintro H; iexact H)
  unfold walKeep_crash.spec at hk
  imod hk $$ [Hinv Hcl Hh] [Hlc Htk Hnt Hst HWS] HCW0 Hcr with
    ⟨%w1, %w2, %C', %A', %hok, Hlb', #Hcert, #Hbounds, ⟨Hrest', %hcut⟩, Hpx, Hcd⟩
  · iframe Hinv Hcl Hh
  · iframe Hlc Htk Hnt Hst HWS
  imodintro
  iexists w1, w2, C', A'
  isplitr
  · ipureintro; exact hok
  isplitl [Hlb']
  · rw [hcl]; iExactEq Hlb'; rfl
  isplitr
  · rw [← hsd]; iexact Hcert
  isplitr
  · imodintro
    iintro %j Hj
    iapply Hbounds $$ %j
    iapply Hconv $$ %j Hj
  isplitl [Hrest']
  · isplitl
    · iExactEq Hrest'; rw [hctx']; rfl
    · ipureintro
      intro σ hσ
      refine ⟨?_, hfloor w2 σ hcut hσ⟩
      obtain ⟨H, m', he⟩ := walP1Cut_made hcut
      rw [he]
      exact hmd
  isplitl [Hpx]
  · unfold realProtoX
    isplitl [Hpx]
    · rw [← hcl]; iExactEq Hpx; rfl
    · iexact Hmem
  · iExactEq Hcd; rfl

#print axioms freshWalCrash_img0

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
