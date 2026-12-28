/- I-B, I-L. The received snapshot already certifies the log prefix,
MVCC image and claim used by the pre-restore commit observer. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingCommit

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

/-- Use the receiver's pinned KV names for every fact about the same prefix. -/
theorem incomingRead_image (γr : ReadNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (hm : metaIs D π.m0) (hpre : γr.raft.pre = []) (hz : γr.raft.ai0 = W64 0)
    (hpin : kvPin γr.raft.raft γr.kv) :
    srvImageM (GF := GF) γr.raft.raft π.m0.1 D ⊢
      ∃ (A : List EntryModel) (u : Bool), srvRLogLb γr.raft A ∗
        ⌜uint.nat (metaIdx D) = A.length ∧ imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
          claimOfP d.P D = kvClaim γr.kv A⌝ ∗
        mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u := by
  have er : γr.raft = ⟨γr.raft.raft, [], W64 0⟩ := by rw [← hpre, ← hz]
  unfold srvImageM
  iintro Himg
  icases srvImageOn_at γr.raft.raft γr.kv hpin π.m0.1 D $$ Himg with ⟨%A,%u,#Hlb,%hi,#Hmv,-⟩
  obtain ⟨hlen, -, hst, hc⟩ := hi
  iexists A, u
  isplitr
  · rw [er]; iexact Hlb
  iframe Hmv
  ipureintro
  have hi : uint.Z (metaIdx D) = A.length := by rw [metaIdx_of_metaIs hm]; exact hlen
  rw [claimOfP_KB d D]
  exact ⟨by have := uint_nat_eq (metaIdx D); omega, hst, hc.1⟩

end Perennial.EtcdGrove.etcd_dist.Skel
