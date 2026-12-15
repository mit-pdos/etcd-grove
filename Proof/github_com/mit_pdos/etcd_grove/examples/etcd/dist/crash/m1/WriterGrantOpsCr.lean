module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterGrantCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSkipCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalGrantOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClusterCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem ilModel_grant_rejected (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (g : apply.LeaseGrantModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.grantKindOk rq)
    (hg : rq.leaseGrant = some g) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hok : ¬ leaseGrantOk (ilModel γr k0 A).1 g.id g.ttl) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨hn, hm⟩ := dispatchKind_leaseGrant_noCluster rq hk.1
  have hentry (s : OnState) := kvEntryOn_of_granted γr.kv.c0 γr.kv.ch0 s m rq hdec hk.2.1
    (fun h => by rw [hk.1] at h; simp [apply.authKVKind, apply.isKVKind] at h)
  have hlease : kvLeases γr.kv ((γr.raft.pre ++ A) ++ [m]) =
      kvLeases γr.kv (γr.raft.pre ++ A) := by
    unfold kvLeases
    rw [kvFold_snoc _ _ _ (not_revokeSkipped_of_dec hdec (by rw [hk.1]; decide)), hentry]
    simp only [kvTable, ht, hd, hdec, ↓reduceIte, decide_eq_true hv, dispatchTable, hk.1,
      apply.preV3Kind, Bool.false_eq_true, Bool.true_eq_false, _root_.or_self]
    rw [chainTable_grant _ _ _ _ hk.1 hg, ite_eq_right (fun h => hok h.2)]
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, hlease, restModelAt_append,
    restEntry_normal _ m rq _ ht hd hdec, apply.restAfter_other rq _ _ hn hm, kvRaftOfOn_snoc, hentry]


theorem writerGrantOpsCrBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    NormalGrantOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo true where
  close γ TM γr γw E _ A m st ci b rt hlen hpre rq ht hd hdec hgr hv hgo hmt hemt d rs hTM :=
    writerGrantCr_closeOpt qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre
      rq ht hd hdec hgr hv hgo hmt hemt d rs (hTM rfl) W
  skip γ s i γr γw E _ A m rq hp hi hlt hlen ht hd hdec hgr hv g hg hno hid := by
    have hn : ¬ leaseGrantOk (ilModel γr γr.raft.raft.boot.length A).1 g.id g.ttl := by
      rw [srvIds_lg E _ (apply.AEnv.lg_true_of_lm hgr.1), appliedTableM_true] at hno
      exact hno
    have hm : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A := by
      constructor
      · rw [crevOf_snoc]; unfold kvCrevEntry
        rw [ite_eq_left ht, ite_eq_right hd, hdec]
        exact apply.dispatchCrev_nonCmp _ _ _ _ (by rw [hgr.2.1]; decide)
      · rw [kvClaim_snoc]; unfold claimStep
        split
        · simp [hdec, hgr.2.1]
        · rfl
    exact skip_done_crOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid hm
      (ilModel_grant_rejected γr γr.raft.raft.boot.length A m rq g ht hd hdec hgr.2 hg hv hn)

end Perennial.EtcdGrove.etcd_dist.Skel
