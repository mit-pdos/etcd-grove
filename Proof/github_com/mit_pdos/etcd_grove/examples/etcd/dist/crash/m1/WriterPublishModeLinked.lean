/- Publish one member on either startup path. Both the live call and
the snapshot installer read the backend identity from this same cell. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLiveLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedPublishLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingWalkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragBootLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver

section live
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

def etcd_dist.server.srvLiveDf (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvDfReady s E.γbe E.γlv ∗ ∃ γp : WTNames, srvWTPool E γp)

instance etcd_dist.server.srvLiveDf_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (etcd_dist.server.srvLiveDf s E) := by
  unfold etcd_dist.server.srvLiveDf
  infer_instance

def RestartSeam.liveAt (K : RestartSeam GF) (s : Loc) (k : Nat)
    (slot : Loc → GName → GName → GoString → Ino → IProp GF) : SrvLent GF :=
  { K.modeAt s k with dfSlot := some slot }

end live
end Perennial.EtcdGrove

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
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

open Iris.Std Fs backend storage
theorem memberPin_publishMode (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (owner : Option GName) (δ : ApplyNames) (p : GName)
    (s : Loc) (k : Nat) (b : mvcc.KBReal) (I J : Ino) (idx : w64) (γbe γlv : GName)
    (qd : Qp := (1 : Qp).half.half)
    (hqd : (¬ ∃ id, c.γ.cl.leaderIds = GMap.listToSet [id]) → qd = (1 : Qp).half.half := by intro; rfl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let dd := (memberDataNU c d bl i).dd
    let Tk := fun key => (memberPinSeamFor c d bl i π a L γw γd γf owner δ p key).TkS s k b.γB I J idx;
    ⊢ Tk none ∗ runPermitB γf ∗ pinTemp L c d bl i ∗
        dghostVar γbe (.own qd) (bkKey b) ∗ srvBeDf b (config.backendPathOf dd) true ∗
        bPathQ b.γB.db (config.backendPathOf dd) srvRowShare J -∗
      |NC={⊤}=> ∃ key : GName, Tk (some key) ∗ srvDfReady s γbe γlv ∗
        pinSlot L c d bl i γd γf key s γbe γlv dd J := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro dd Tk
  simp only [Tk, memberPinSeamFor, srvBeDf, ↓reduceIte]
  iintro ⟨⟨Ht, #Hcfg⟩, Hpermit, Htmp, Hg, ⟨%md, %hmd, #Hbe⟩, Hpath⟩ Hnc
  have h : ⊢ (memberPinStore c d bl i L γd γf owner δ (fun _ => True) p none).Tk b.γB I J idx ∗
      runPermitB γf ∗ dghostVar γbe (.own qd) (bkKey b) ∗
      srvBeDfAt b (config.backendPathOf dd) md ∗ bPathQ b.γB.db (config.backendPathOf dd) srvRowShare J ∗
      pinTemp L c d bl i -∗ |NC={⊤}=> ∃ key γs : GName,
        (memberPinStore c d bl i L γd γf owner δ (fun _ => True) p (some key)).Tk b.γB I J idx ∗
        □ SrvStore.snapDirPin dd J ∗ srvDfReady s γbe γlv ∗
        srvDfCellQ s γbe γlv γs (config.backendPathOf dd) (pinTemp L c d bl i)
          (pinPermit L c d bl i γd γf (some key)) true qd := by
    cases owner with
    | none => exact memberPinned_publish c d bl i L γd γf δ p b I J idx s γbe γlv md hmd qd
    | some ρ => exact memberRestartPinned_publish c d bl i L γd γf δ ρ p b I J idx s γbe γlv md hmd qd
  imod h $$ [$Ht $Hpermit $Hg $Hbe $Hpath $Htmp] Hnc with ⟨Hnc, %key, %γs, Ht, #Hdir, #Hready, #Hcell⟩
  imodintro; iframe Hnc
  iexists key
  iframe Ht Hcfg Hready
  iunfold pinSlot
  by_cases hs : ∃ id, c.γ.cl.leaderIds = GMap.listToSet [id]
  · rw [if_pos hs]
    iframe Hdir
    iexists γs
    iapply srvDfCellQ_forget s γbe γlv γs _ _ _ true qd $$ Hcell
  rw [if_neg hs]
  iunfold liveSlot
  iframe Hdir
  iexists γs
  iExactEq Hcell; rw [hqd hs]

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
