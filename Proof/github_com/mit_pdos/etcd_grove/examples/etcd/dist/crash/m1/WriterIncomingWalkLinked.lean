module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLiveLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfTmp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingWalkCoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinCommonLinked
@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
variable (L : GooseLocalGS etcdDistGF)

def pinTemp (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : IProp etcdDistGF :=
  tmpCell (Robust.atCtxD L) (config.snapDirOf (memberDataNU c d bl i).dd)

def pinPermit (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (γd γf : GName) (key : Option GName) : BNames → IProp etcdDistGF :=
  match key with
  | none => fun _ => iprop(True)
  | some k => runDefragPermitB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf k (seamLbStar c d i L γf)

open Classical in
def pinSlot (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (γd γf key : GName) : Loc → GName → GName → GoString → Ino → IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  if ∃ id, c.γ.cl.leaderIds = GMap.listToSet [id] then
    fun s γbe γlv dd J => iprop(□ SrvStore.snapDirPin dd J ∗ ∃ γs : GName,
      srvDfCell s γbe γlv γs (config.backendPathOf dd)
        (pinTemp L c d bl i) (pinPermit L c d bl i γd γf (some key)) true)
  else liveSlot (pinTemp L c d bl i) (pinPermit L c d bl i γd γf (some key))

/-- Install an incoming snapshot with the selected member's store. The timer
and apply thread share the pin across the backend swap. The registry belongs
to this boot, while the image and crash obligation use the cluster names. -/
theorem applySnapshot_walkPinned [HasExt reflectExt] (fresh : Bool) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (key : Option GName) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γd γf p γil gBoot : GName) (owner : Option GName) (δ : ApplyNames) (ic : Cluster → Prop),
      walkPinnedGoal L fresh cn dep bl i γf p γil gBoot δ
        (memberPinStore cn dep bl i L γd γf owner δ ic p key) key
        (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γd γf key) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i γd γf p γil gBoot owner δ ic
  refine etcdserver.EtcdServer.applySnapshot.wp_proofWalkCore L fresh cn dep bl i γf p γil gBoot δ
    (memberPinStore cn dep bl i L γd γf owner δ ic p key) key
    (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γd γf key) ?_ ?_
    (fun old J j D => memberPin_read cn dep bl i L γd γf owner ic p δ old J j D key)
    (fun old J j D => memberPin_image cn dep bl i L γd γf owner ic p δ old J j D key)
    (fun π j J old D γo F hl => memberPin_install cn dep bl i L γd γf owner ic p δ π j J old D γo F hl key)
  · intro B k he
    subst key
    simp only [pinPermit, runDefragPermitB, bornWriteB]
    iintro ⟨%g, %r, %ρ, -, -, -, -, Hfree⟩
    iexists BornPh.running none none 0 r false (some ρ) (some k)
    iExactEq Hfree; rfl
  · intro B I J idx k he hns
    subst key
    exact memberPin_permit cn dep bl i L γd γf owner δ p ic B I J idx k hns

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
