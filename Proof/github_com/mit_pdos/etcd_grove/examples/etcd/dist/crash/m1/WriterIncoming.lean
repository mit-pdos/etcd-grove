/- Snapshot replacement. Allocate the generation's lock counter together
with both last-write shares. The batch takes one share at open and the
apply thread takes the other to SetBackend. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SavedRuntimeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- The backend name is still unknown at allocation. The same counter
and initial index will be used by the lock and the SetBackend link. -/
def incomingWrites (lw q : GName) (a : w64) : IProp GF :=
  iprop(srvLockQ q a ∗ batchWrites lw q a ∗ lastWriteHalf q a)

theorem incomingWrites_alloc (lw : GName) (a : w64) :
    ⊢ |==> ∃ q : GName, incomingWrites (GF := GF) lw q a := by
  iintro
  imod batchWrites_alloc (GF := GF) lw a with ⟨%q,Hq,-,Hbatch,Hlast⟩
  imodintro; iexists q
  iunfold incomingWrites; iframe Hq Hbatch Hlast

/-- The SetBackend half is returned outside the open callback, so creating
the batch lock cannot consume it. The raw-map predicate is fixed at π0.ls
by the caller and need not be trivial. -/
abbrev incomingCreate (cl : Cluster) (lw : GName) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : BParams) (D : Data) (W : IProp GF) (Lk : TLink GF)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (TM : TMFam GF) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    (⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
    inv applyN (consInv γA TRow.triv Lk) -∗ token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
    dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗
    (∀ γB : BNames, IrB γB) -∗ (∀ γB : BNames, QB γB π0.m0.1) -∗
    incomingWrites lw π0.q π0.m0.1 -∗ lastWriteHalf π0.q π0.m0.1 ∗
      ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB))
          (TM (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True))) ∗
        snapOpenKR_TM TM γA π0 P D (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => Pr) γB ∗
        hkcLaw γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
          (TM (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True)))))

private theorem incomingCreate_of_snap (cl : Cluster) (lw : GName) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : BParams) (D : Data) (W : IProp GF) (Lk : TLink GF)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (T : TMFam GF)
    (hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true) (hrd : γA.rd = true) :
    snapCreateLawTM cl T γA π0 P D W Lk
      (fun γB => iprop(IrB γB ∗ batchWrites lw π0.q π0.m0.1)) QB (fun _ => Pr) ⊢
    incomingCreate cl lw γA π0 P D W Lk IrB QB Pr
      (fun π γB P' _ _ => T π γB P' iprop(IrB γB ∗ batchWrites lw π.q π.m0.1) (QB γB)) := by
  iintro Hcr #Hpkg #Hpr #Hinv Hpend Hmt Hck HW HIr HQ Hin
  iunfold incomingWrites at Hin
  icases Hin with ⟨Hq,Hbatch,Hlast⟩
  isplitl [Hlast]; · iexact Hlast
  ihave #HmS := bootstrapBackend.metaSnap.rowsAt_TM hMS T γA hrd Lk Pr $$ [$Hinv $Hpkg]
  ihave HIr' : iprop(∀ γB : BNames, IrB γB ∗ batchWrites lw π0.q π0.m0.1) $$ [HIr Hbatch]
  · iintro %γB; iframe Hbatch; iapply HIr $$ %γB
  ihave H := Hcr $$ HmS Hpr Hinv Hpend Hmt Hck HW HIr' HQ Hq
  iExactEq H; rfl

/-- A received snapshot supplies the restart marker at its own index. -/
theorem incomingCreate_rt (cl : Cluster) (lw : GName) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : BParams) (D : Data) (W : IProp GF) (Lk : TLink GF)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true) (hrd : γA.rd = true)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) :
    ⊢ incomingCreate cl lw γA π0 P D W Lk IrB QB Pr
      (rtClaimRow cl (some (uint.nat π0.m0.1)) lw IrB QB) := by
  iintro
  ihave Hcr := snap_createR_rt_snap cl γA π0 P D W hm hr hP hrs Lk
    (fun γB => iprop(IrB γB ∗ batchWrites lw π0.q π0.m0.1)) QB (fun _ => Pr)
  ihave H := incomingCreate_of_snap cl lw γA π0 P D W Lk IrB QB Pr
    (rtMeta cl (some (uint.nat π0.m0.1))) hMS hrd $$ Hcr
  iExactEq H; rfl

/-- In a fresh server the old writer's publication supplies the fresh
marker, even before the replacement's backend name is known. -/
theorem incomingCreate_fresh (cl : Cluster) (lw : GName) (γr : ReadNames) (E : apply.AEnv GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF) (Lk : TLink GF)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true) (hrd : γA.rd = true)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P)
    (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hrs : π0.rs = γA.ci.rs) :
    srvLatePub lw γr E ⊢ incomingCreate cl lw γA π0 P D W Lk IrB QB Pr
      (freshClaimRow cl (some (uint.nat π0.m0.1)) lw IrB QB) := by
  iintro #Hpub
  ihave Hcr := snap_createR_freshRt_snap cl lw γr E γA π0 P D W hm hr hP hc hrs Lk
    (fun γB => iprop(IrB γB ∗ batchWrites lw π0.q π0.m0.1)) QB (fun _ => Pr) $$ Hpub
  ihave H := incomingCreate_of_snap cl lw γA π0 P D W Lk IrB QB Pr
    (freshRtMeta cl (some (uint.nat π0.m0.1)) lw) hMS hrd $$ Hcr
  iExactEq H; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
