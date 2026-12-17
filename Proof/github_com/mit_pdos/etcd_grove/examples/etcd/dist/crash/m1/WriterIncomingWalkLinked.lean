module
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

/-- Install an incoming snapshot with the selected member's store. The timer
and apply thread share the pin across the backend swap. The registry belongs
to this boot, while the image and crash obligation use the cluster names. -/
theorem applySnapshot_walkPinned [HasExt reflectExt] (fresh : Bool) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γd γf p γil gBoot : GName) (owner : Option GName) (δ : ApplyNames) (ic : Cluster → Prop),
      walkPinnedGoal L fresh cn dep bl i γf p γil gBoot δ
        (memberPinStore cn dep bl i L γd γf owner δ ic p) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i γd γf p γil gBoot owner δ ic
  exact applySnapshot_walkCore L fresh cn dep bl i γf p γil gBoot δ
    (memberPinStore cn dep bl i L γd γf owner δ ic p)
    (memberPin_read cn dep bl i L γd γf owner ic p δ)
    (memberPin_image cn dep bl i L γd γf owner ic p δ)
    (memberPin_install cn dep bl i L γd γf owner ic p δ)

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
