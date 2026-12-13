/- I-W, I-R. The WAL half of recovery at the actual X04 member. -/

import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOpenPins
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCrashW33
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalCrashBF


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

/- WAL lead 8, convergence experiment (rule 1; lead 22's, rerun): the producer `walKeep_crashK_imgBF`
(`walKeep_crashK_img0` with lead 1's carry and `walBootFirst` in the bundle, the cut through `walP1_cutRest_cb`)
feeding the fresh path's crash exit, `ImgR.walCrash` at the real member (the same consumer as `walOpen`'s, whose
`RestW` carries `savedBootR`), with the fresh keep's resources after `Start`. No `hfloor`: the one named input is
`walKeep_crashKBF.law` (codex-1's producer). -/
theorem freshWalCrash_imgBF (hBF : walKeep_crashKBF.law (GF := etcdDistGF)) (a : Inputs) :
    let R := member c d bl i (pinInputs a)
    ∀ (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γn : SrvRaft) (νk : WalNamesK etcdDistGF)
      (h : WalH etcdDistGF) (m : Nat),
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := etcdDistGF) γn;
    γn.cl = (memberClD c d bl).γ.cl →
    νk.sd = bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf →
    (∃ cid, h.md = walMetaEnc (memberIdD d i) cid) →
    ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf)
      iprop(memberRowsD c d bl i ∗ rnDurInvK γn (memberIdD d i) νk h ∗ isCluster γn.cl srvClusterN ∗
        (∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝) ∗
        □ ∀ j, walLbF (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j -∗ rnCommitLb νk.γc j)
      iprop(token νk.tk ∗ nodeCrashTok γn.cl (memberIdD d i) νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L (memberWalLoc (memberNameD d i)) h m)) := by
  intro R L γd γf γn νk h m hcl hsd hmd
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) γn
  intro L' Q V' hL' hQ
  have hctx' : atCtx L' = L' := by unfold atCtx; rw [← hL']
  dsimp only [walKeep_crash.spec, R, member, ImgR.ofParts, parts, memberParts, extra, realExtra, WalU.RestW, pinInputs, realSD]
  iintro ⟨#Hmem, #Hinv, #Hcl, #Hh, #Hconv⟩ ⟨Hlc, Htk, Hnt, Hst, HWS⟩ HCW Hcr
  ihave HCW0 : Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
      Fs.osInv (L := atCtx L') $$ [HCW]
  · iExactEq HCW; rw [hctx']; rfl
  have hk := walKeep_crashK_imgBF hBF L L' (memberWalLoc (memberNameD d i)) Q hQ V' γn (memberIdD d i) νk h m hmd
    (rnCommitLb νk.γc) (fun _ => by iintro H; iexact H)
  unfold walKeep_crash.spec at hk
  imod hk $$ [Hinv Hcl Hh] [Hlc Htk Hnt Hst HWS] HCW0 Hcr with
    ⟨%w1, %w2, %C', %A', %hok, Hlb', #Hcert, #Hbounds, ⟨Hrest', %hsb⟩, Hpx, Hcd⟩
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
    rw [← hcl]
    iapply Hbounds $$ %j
    iapply Hconv $$ %j Hj
  isplitl [Hrest']
  · isplitl
    · iExactEq Hrest'; rw [hctx']
    · ipureintro
      rw [hcl] at hsb; exact hsb
  isplitl [Hpx]
  · unfold realProtoX
    isplitl [Hpx]
    · rw [← hcl]; iExactEq Hpx; rfl
    · iexact Hmem
  · iExactEq Hcd; rfl

#print axioms freshWalCrash_imgBF

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
