/- I-L, I-B, I-F. The fixed generation of a batch lock. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-F. The immutable link stored in Ir. The backend half of the
pair names exactly the keys used by the batch lock. -/
def gatePin (δ : GName) (γB : BNames) (γb : GName) : IProp GF :=
  Robust.dataPin δ (γB.hkd, γb)

instance gatePin_persistent (δ : GName) (γB : BNames) (γb : GName) :
    Persistent (gatePin (GF := GF) δ γB γb) := by
  unfold gatePin Robust.dataPin; infer_instance

instance gatePin_timeless (δ : GName) (γB : BNames) (γb : GName) :
    Timeless (gatePin (GF := GF) δ γB γb) := by
  unfold gatePin Robust.dataPin; infer_instance

/-- I-F. The batch carries the gate at the lock's fixed generation.
Only the opening and finalization need to know the stage name. -/
def batchGate (δ : GName) (γB : BNames) (S : Data) : IProp GF :=
  iprop(∃ b : GName, gatePin δ γB b ∗ writeGate b S)

instance batchGate_persistent (δ : GName) (γB : BNames) (S : Data) :
    Persistent (batchGate (GF := GF) δ γB S) := by
  unfold batchGate; infer_instance

end Perennial.EtcdGrove.etcd_dist.Skel
