/- Masked lease revocations keep the installed writer's image. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalMaskedOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSkipCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterKVcloseCr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel


theorem ilModel_masked (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (hp : γr.raft.pre = []) (hs : revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  have hlease : kvLeases γr.kv (A ++ [m]) = kvLeases γr.kv A := by
    unfold kvLeases
    rw [kvFold_snoc_mask, ite_eq_left hs]
  obtain ⟨ht, hd, -, rq, hdec, hk, -⟩ := hs
  obtain ⟨h1, h2⟩ := dispatchKind_leaseRevoke_noCluster rq hk
  have hau (c : w64) (ch : apply.Chain) (s : OnState) : (kvEntryOn c ch s m).1 = s.1 := by
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    rw [hk] at h; cases h
  simp only [ilModel, srvImgModelOn, hp, List.nil_append, hlease,
    restModelAt_append, restEntry_normal _ m rq _ ht hd hdec,
    apply.restAfter_other rq _ _ h1 h2 (by rw [hk]; decide), kvRaftOfOn_snoc, hau]

theorem writerMaskedOpsCrBootOpt (γil : GName) (qo : Option Qp) :
    NormalMaskedOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil) qo true where
  move γ γr _ lw := crMoveK γ lw γr γr.raft.raft.boot.length γil
  nxT γ st γr γw E _ A m hlen hi hlt :=
    nxT_crOpt γil qo γ st γr γw E γr.raft.raft.boot.length A m hlen hi hlt
  skip γ s i γr γw E _ A m hp hi hlt hlen hp0 hs hid hmeta :=
    skip_done_crOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid hmeta
      (ilModel_masked γr γr.raft.raft.boot.length A m hp0 hs)
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} hp0 hs hid hcl hrev hTM =>
    hookClose_cr_unchangedOpt γr.raft.raft.boot.length γil qo γ TM γr γw E A m st ci b rt hlen hpre
      (ilModel_masked γr γr.raft.raft.boot.length A m hp0 hs) hid hcl (hrev rfl) (hTM rfl)

end linked
end EtcdGrove
end Perennial
