/- The Snapshot registration extends the same member's Maintenance table. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallerBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotAddrLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net CorruptionCheck backend.SnapshotPipe
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart leasetiming

variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [HasExt reflectExt] [GoGlobalContext]

section global
variable [lctx : GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem snapshotAddrAt_maintCaller (kf : w64 → Option GName) (c : ClusterNames) (a : GoString)
    (mid : w64) (digest : List w8 → List w8) :
    snapshotAddrAt (G := G) kf c a mid digest ⊢
      maintCallerAt a c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen (kf mid)) := by
  unfold snapshotAddrAt maintCallerAt
  iintro ⟨%σ, #Ha⟩
  iexists σ, snapshotSvc kf c mid digest
  iframe Ha
  isplitl []
  · ipureintro
    intro name e he
    unfold snapshotSvc
    rw [he]
    rfl
  ipureintro
  intro ha
  exact absurd ha Bool.false_ne_true

/-- The combined table supplies both the ordinary caller facts and the
same health endpoint at that member's floor. -/
theorem maintClientAt_of_snapshot (d : Deployment) (kf : w64 → Option GName) (c : ClusterNames)
    (digest : List w8 → List w8) :
    ([∗list] n ∈ cmsD d, withHealth d kf
      (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c n.client n.id) ⊢
      [∗list] n ∈ cmsD d, withHealth d kf (maintClientAt (GF := GF) kf) c n.client n.id := by
  refine BigSepL.bigSepL_mono fun _ => ?_
  unfold withHealth
  iintro ⟨Ha, Hh⟩
  iframe Hh
  iapply snapshotAddrAt_maintCaller $$ Ha

end global
end Perennial.EtcdGrove.etcd_dist
end
