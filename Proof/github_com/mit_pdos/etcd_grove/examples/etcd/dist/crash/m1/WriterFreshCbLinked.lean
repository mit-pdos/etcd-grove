module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshLocLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 7100000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Allocate when the linear backend initializer first learns the
physical names. The spare mirror half stays in the unopened phase until
SetBackend. Each timer uses the same phase invariant. -/
theorem freshPhase_openCommit (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (hfresh : mvccImage_fresh.law (GF := GF))
    (c : DataNU) (γc γb ρ : GName) (r : Option Nat) (γr : ReadNames)
    (k0 : Nat) (lw γil gr : GName) (γ : ApplyNames) (π : ApplyPhys) (γs : KVSNames)
    (d : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0) (hD : preCreateB D)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hbp : mvcc.bridgeParams d.P)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv) :
    let α := γ.withPh (futPhys π d.γB)
    let Lk := writerLink (GF := GF) (gatedLink 2 γb (writeLink (revisionLink γr lw))) γr k0 γil
    let T := freshRtMeta (GF := GF) c.cl none lw
    let L := freshPhaseShares (GF := GF) π d D γs lw
    let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
    srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      ghostVar π.mt (1 : Qp).half π.m0.1 ={⊤}=∗
    ∃ g : GName, freshPhaseState incomingN g L F ∗ ghostVar g (1 : Qp).half FreshPhase.unopened ∗
      □ ∀ path : GoString, ⌜d.γB.db.ns = dbNs path⌝ -∗
        cmtLastLawRLC d.γB d.P (mvccW d.gx) (incomingHeld T γ π d.P lw Ir Q d.γB)
          (freshRestPr γr k0 π.ls lw gr) (freshPendingKB gr c γc γb ρ r γ π (1 : Qp).half.half)
          (fun S => iprop(openedHk 2 γb γr k0 γ π d.P d.γB S ∗ applyRegd α))
          (savedLast π.q (uint.nat (metaIdx D))) := by
  intro α Lk T L F
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true := by
    intro b hb; simp [mvcc.KBReal.P, hb]
  have hclaim : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    dsimp only [BParams.hk, mvcc.KBReal.P]; decide
  haveI : ∀ g, Persistent (freshPhaseState incomingN g L F) := by
    intro g; unfold freshPhaseState; infer_instance
  iintro ⟨#Hlog,#HA,#Hi,Hmt⟩
  imod freshPhaseState_alloc incomingN ⊤ L F $$ [Hmt] with ⟨%g,#Hphase,Hg⟩
  · simp only [L, F, freshPhaseShares, freshPhasePermission]; iframe Hmt
  imodintro; iexists g; iframe Hphase Hg
  iintro !> %path %hns
  ihave #Hread := freshReleasedReadStaged_of_state Hp Hr hfresh γr k0 lw γil γb gr ρ g
    d γ π γs Ir Q path hns hP hbp hclaim hp hz hpin.2.2.1 D hD $$ [$Hphase $Hlog $HA]
  iapply freshWriterCommitStaged c γc γb ρ r γr k0 lw γil gr γ π d.γB d.P (mvccW d.gx)
    D hm Ir Q path hns hP hp hc hpin $$ [$Hlog $Hi]
  try unfold T
  rw [← hcl]
  iExactEq Hread; rfl

/-- Specialization before OpenBackend returns its Go pointer. -/
theorem freshPhase_bootCommit (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (hfresh : mvccImage_fresh.law (GF := GF))
    (c : DataNU) (γc γb ρ : GName) (r : Option Nat) (γr : ReadNames)
    (k0 : Nat) (lw γil gr : GName) (γ : ApplyNames) (π : ApplyPhys) (γs : KVSNames)
    (γB : BNames) (gx : GName) (lim : w64) (D : Data) (hm : metaIs D π.m0) (hD : preCreateB D)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (h0 : 0 < sint.Z lim) (h1 : sint.Z lim ≤ 2 ^ 57)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv) :
    let d := bootKB γB null gx lim
    let Lk := writerLink (GF := GF) (gatedLink 2 γb (writeLink (revisionLink γr lw))) γr k0 γil
    srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      ghostVar π.mt (1 : Qp).half π.m0.1 ={⊤}=∗
    ∃ g : GName, freshPhaseState incomingN g (freshPhaseShares π d D γs lw)
        (freshPhasePermission γr d ρ γs lw gr) ∗ ghostVar g (1 : Qp).half FreshPhase.unopened ∗
      □ ∀ path : GoString, ⌜γB.db.ns = dbNs path⌝ -∗
        cmtLastLawRLC γB (bootP lim) (mvccW gx)
          (incomingHeld (freshRtMeta c.cl none lw) γ π (bootP lim) lw Ir Q γB)
          (freshRestPr γr k0 π.ls lw gr) (freshPendingKB gr c γc γb ρ r γ π (1 : Qp).half.half)
          (fun S => iprop(openedHk 2 γb γr k0 γ π (bootP lim) γB S ∗
            applyRegd (γ.withPh (futPhys π γB)))) (savedLast π.q (uint.nat (metaIdx D))) := by
  obtain ⟨hbp,hP,_⟩ := bootKB_P γB null gx lim h0 h1
  exact freshPhase_openCommit Hp Hr hfresh c γc γb ρ r γr k0 lw γil gr γ π γs
    (bootKB γB null gx lim) D hm hD Ir Q hP hbp hc hpin

end Perennial.EtcdGrove.etcd_dist.Skel
