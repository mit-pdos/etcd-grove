/- The Maintenance call borrows the backend reader from the dispatch
pool. The server supplies the current live backend and its wait pool. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublishModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDefragPool
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Defragment
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Defragment

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode CorruptionCheck
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem maintDefrag_callee [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (hDef : EtcdServer.Defragment.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ server.srvLiveDf s E ⊢
      □ v3rpc.defragCallee s (defragCall s E) := by
  haveI : ThreadBoundLe GF (2 ^ 30 - 1) :=
    ⟨Nat.le_trans (ThreadBoundLe.le (GF := GF) (2 ^ 28)) (by decide)⟩
  haveI : ReceiptBoundLe GF (2 ^ 63) :=
    ⟨Nat.le_trans (ReceiptBoundLe.le (GF := GF) (2 ^ 48)) (by decide)⟩
  unfold server.srvLiveDf v3rpc.defragCallee defragCall defragLive
  iintro ⟨#Hpkg, #Hready, %γp, #Hpool⟩ !> %Φ !> ⟨Hlt, Hrd, Hlv⟩ HΦ
  iapply (hDef s E γp lvPoolShare) $$ [Hlt Hrd Hlv] [HΦ]
  · iframe Hpkg Hrd Hlv Hlt Hready Hpool
  inext
  iintro %err ⟨Herr, Hrd, Hlv, Hlt⟩
  iapply HΦ
  iframe

end Perennial.EtcdGrove.etcd_dist
end
