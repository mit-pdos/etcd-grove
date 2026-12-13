/- W45 P1.c′. The fresh allocator at a deployed member's actual snapshot hook. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashFresh
public import Proof.go_etcd_io.raft.v3.InvNodeRule
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Match the unborn member's unique crash token to the armed vacancy while the
cluster mask is available. The vacancy and NC continue to StartNode. The same x,
handle metadata and data generation parameterize both sides of the handoff. -/
theorem walP1_fresh (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (E : CoPset) (HE : ↑srvClusterN ⊆ E) (x : CrashNames) (h : WalH GF) (bc : IProp GF) (γw γf : GName) :
    letI : CrashGS GF := hG.goose_localGS.goose_crashGS;
    let γn := (memberClD c d bl).γ;
    let id := memberIdD d i;
    let sd := bkImage.srvSnapSd (GF := GF) (memberDataNU c d bl i).γsd γf;
    ⊢ isCluster γn.cl srvClusterN -∗ notCrashed -∗ nodeVacantA γn.cl id x -∗ memberRaftU γn.cl id -∗
      ▷ walHistH h [] true -∗ walAbsU γw (1 : Qp).half (.made h.md [] 0) -∗
      walAbsU γw (1 : Qp).half (.made h.md [] 0) ={E}=∗
      notCrashed ∗ nodeVacantA γn.cl id x ∗ nodeCrashTok γn.cl id x ∗
      ∃ νk : WalNamesK GF, ⌜νk.sd = sd ∧ νk.rk = 0 ∧ νk.x = x⌝ ∗
        walHandedK νk γw h.md ∗ rnCommitLb νk.γc 0 ∗
        ⌜νk.ν.h = h ∧ νk.bc = bc ∧ νk.ab = walAbsPartK γw h.md⌝ ∗
        rnDurInvK γn id νk h ∗ token νk.tk ∗ token νk.ν.stop ∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 0) ∗ walHistLb h [] ∗
        walHistInvK h νk.γs (walAbsPartK γw h.md) ∗ walHistShLbK νk.γs [] ∗
        rnWalViewKF νk rnViewK0 true ∗ token νk.ν.app ∗ Perennial.EtcdGrove.walCommitLb νk.ν [] := by
  letI : CrashGS GF := hG.goose_localGS.goose_crashGS
  intro γn id sd
  iintro #Hcl Hnc Hv Hm Hhist Hstore Hcode
  iunfold memberRaftU at Hm
  icases Hm with ⟨Hr, %y, Htok⟩
  imod nodeVacantA_crashTok_agree γn.cl srvClusterN id x y E HE $$ Hcl Hnc Hv Htok
    with ⟨Hnc, Hv, Htok, %hxy⟩
  subst y
  iunfold walAbsU at Hstore
  iunfold walAbsU at Hcode
  imod rnFreshAllocK_holds E γn id x sd h bc γw h.md $$ Hhist [Hr] Hstore Hcode
    with ⟨%νk, %heq, #Hinv, Hview, Hstop, Happ, #Hlb, Htk, #Hhand, #Hb, #Hown, #Hsh, #Hhl, #Hsy⟩
  · inext; iexact Hr
  obtain ⟨hx, hsd, hh, hbc, hab, hrk⟩ := heq
  imodintro
  iframe Hnc Hv Htok
  iexists νk
  iframe Hhand Hb Hinv Htk Hstop Hsy Hhl Hown Hsh Hview Happ Hlb
  isplitr
  · ipureintro; exact ⟨hsd, hrk, hx⟩
  ipureintro; exact ⟨hh, hbc, hab⟩

end Perennial.EtcdGrove.etcd_dist.Skel
