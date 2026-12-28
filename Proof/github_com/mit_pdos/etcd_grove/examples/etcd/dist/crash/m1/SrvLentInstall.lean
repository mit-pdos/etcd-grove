/- I-L, I-B. Replace the retired payload at directory sync under the actual commit invariant. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentRetire

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B. The directory sync callback has already opened the born store.
It still has the old backend's commit namespace. -/
theorem writer_install_mask : (↑cmtN : CoPset) ⊆ Fs.osAuMask ∖ ↑dataBN := by
  have h1 : (↑Fs.osN : CoPset) ## ↑cmtN := by
    unfold Fs.osN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑Fs.osShN : CoPset) ## ↑cmtN := by
    unfold Fs.osShN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h3 : (↑dataBN : CoPset) ## ↑cmtN := by
    unfold dataBN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩, fun hn => h2 q ⟨hn, hq⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

end Perennial.EtcdGrove.etcd_dist.Skel
