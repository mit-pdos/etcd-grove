/- The fresh run loop retains the publication witness across saves.
The active writer name remains fixed when the physical backend changes. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RunCrRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartStartBridgeLinked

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

abbrev crFreshTMt (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → TMFam GF :=
  fun cl tag => freshClaimRow cl tag lw (IrB tag) (QB tag)

abbrev crFreshTMht (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → ApplyNames → TMFam GF :=
  fun cl tag => heldClaimRow (freshRtMeta cl tag lw) lw (IrB tag) (QB tag)

theorem EtcdServer.wp_runCrFreshH [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (γil g lw p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (qo : Option Qp) (L : SrvLent GF) (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptTH (fun cl => crFreshTMt lw IrB QB cl tag)
      (fun cl => crFreshTMht lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half))) (crFreshTMt lw IrB QB) tag RtC
      (crRestartRow p lw hSnap).be crRestartChan (crFreshTMht lw IrB QB))
    (hKit : runKitLaw MirK (freshCITriple lw) (ciSavedFreshAt g lw)) (hNext : runNextLaw (GF := GF) MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw (GF := GF) (ciSavedFreshAt g lw) MirK) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half))) (crFreshTMt lw IrB QB) tag0 MirS crRestartChan
      (crRestartRow p lw hSnap).be (crFreshTMht lw IrB QB) :=
  EtcdServer.wp_runL_of_jobsF _ _ L qo (ciSavedFreshAt g lw) (freshCITriple lw) (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)))
    (crFreshTMt lw IrB QB) tag0 MirK RtC MirS crRestartChan (crRestartRow p lw hSnap).be
    (crFreshTMht lw IrB QB)
    (fun tag => wp_batch_withNames δ (TMsch := fun cl => crFreshTMht lw IrB QB cl tag)
      (EtcdServer.wp_batchCrFreshH γil g lw qo tag (IrB tag) (QB tag) L hmono (hrm tag) (hQ tag)
        (crRestartRow p lw hSnap) hpri))
    hAS hKit hNext hRtC hSeed hLS (runRevokeLaw_any _ _)
    (fun cl tag => freshClaimRow_freezeH cl tag lw g (IrB tag) (QB tag) (hQ tag)) (crRestartRow p lw hSnap).own
    (SnapshotRow.stopView (crRestartRow p lw hSnap))

theorem EtcdServer.wp_startCrFreshH [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (γil g lw p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (qo : Option Qp) (L : SrvLent GF) (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (MSt : Cluster → ApplyNames → RNNames GF → IProp GF) [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)]
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptTH (fun cl => crFreshTMt lw IrB QB cl tag)
      (fun cl => crFreshTMht lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half))) (crFreshTMt lw IrB QB) tag RtC
      (crRestartRow p lw hSnap).be crRestartChan (crFreshTMht lw IrB QB))
    (hKit : runKitLaw MirK (freshCITriple lw) (ciSavedFreshAt g lw)) (hNext : runNextLaw (GF := GF) MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw (GF := GF) (ciSavedFreshAt g lw) MirK)
    (hMS : ∀ cl γ γn, MSt cl γ γn ⊢
      (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (crFreshTMt lw IrB QB cl tag)) ∗ MirS γ γn) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half))) (crFreshTMt lw IrB QB) tag0 MSt
      crRestartChan (crRestartRow p lw hSnap).be (crFreshTMht lw IrB QB) :=
  EtcdServer.wp_startL_of_runF _ _ L qo (TMht := crFreshTMht lw IrB QB) MSt
    (EtcdServer.wp_runCrFreshH γil g lw p hSnap qo L δ IrB QB tag0 MirK RtC MirS hmono hpri hrm hQ hAS hKit hNext
      hRtC hSeed hLS) hMS

end linked

end EtcdGrove
end Perennial

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend storage
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A fresh member has no recovered entries and sealed the zero index.
Publication gives the remaining persistent evidence for the writer. -/
def freshBootSeed (gBoot lw : GName) (_ : ApplyNames) (γn : RNNames GF) : IProp GF :=
  iprop(⌜γn.a0.length = 0⌝ ∗ bootSeal gBoot (W64 0) ∗ latePublished lw)

instance freshBootSeed_persistent (gBoot lw : GName) (γ : ApplyNames) (γn : RNNames GF) :
    Persistent (freshBootSeed (GF := GF) gBoot lw γ γn) := by
  unfold freshBootSeed; infer_instance

theorem freshBootSeed_runSeedLaw [HasExt reflectExt] (gBoot lw : GName) :
    runSeedLaw (GF := GF) (savedFreshMirK gBoot lw) (freshBootSeed gBoot lw) := by
  intro γ γn A hpre
  iintro ⟨Hloop, #Hseed⟩
  iunfold freshBootSeed at Hseed
  icases Hseed with ⟨%h0, #Hseal, #Hpub⟩
  have hpos : 0 < max A.length γn.a0.length → γn.t0 ≠ W64 0 := by
    have := hpre.length_le
    omega
  have ha0 : uint.Z (W64 0) ≤ (γn.a0.length : Int) := by
    rw [show uint.Z (W64 0) = 0 from rfl]; omega
  iunfold savedFreshMirK
  iframe Hpub
  iapply savedMirK_seed gBoot γn A (W64 0) hpos ha0
  iframe Hloop Hseal
  ileft; ipureintro; exact h0

theorem runRtCLaw_savedFresh (gBoot lw : GName) :
    runRtCLaw (GF := GF) (savedFreshMirK gBoot lw) srvRtCert := by
  intro γn rt j hrt
  iintro ⟨#Hm, #Hk⟩
  iunfold savedFreshMirK at Hk
  icases Hk with ⟨#Hk, -⟩
  iapply runRtCLaw_saved gBoot γn rt j hrt
  iframe Hm Hk

theorem freshRunLoad_of_mirK (gBoot lw : GName) :
    runLoadLaw (GF := GF) (ciSavedFreshAt gBoot lw) (savedFreshMirK gBoot lw) := by
  intro γ γn st rt n hle
  iintro ⟨#Hsup, #Hmir⟩
  iunfold savedFreshMirK at Hmir
  icases Hmir with ⟨#Hsaved, #Hpub⟩
  ihave #Hload := restartRunLoad_of_mirK gBoot γ γn st rt n hle $$ [$Hsup $Hsaved]
  iunfold ciLoadSupC at Hload
  iunfold ciLoadSupC
  iframe Hsup
  icases Hload with ⟨-, (%he | #Hci)⟩
  · ileft; ipureintro; exact he
  iright; iintro !>
  iunfold ciSavedFreshAt
  iframe Hci
  iright; iexact Hpub

theorem crFreshMSt_hMS
    (gBoot : GName) (γr : ReadNames) (lw γil : GName) (k0 : Nat)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [∀ γ γn, Persistent (MirS γ γn)] :
    ∀ cl γ γn,
      crRestartMSt (GF := GF) gBoot γr lw γil k0 MirS cl γ γn ⊢
        (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (crFreshTMt lw IrB QB cl tag)) ∗
        MirS γ γn := by
  intro cl γ γn
  iintro #H
  iunfold crRestartMSt at H
  icases H with ⟨%hrd, #Hepkg, #Hinv, #HmirS⟩
  iframe HmirS
  iintro %tag
  iunfold srvMetaSnap
  iapply bootstrapBackend.metaSnap.rowsAt_TM
    (bootstrapBackend.metaSnap_rdTrue_TM backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange)
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket)
    (crFreshTMt lw IrB QB cl tag) γ hrd (crLink γr lw k0 γil)
  iframe Hinv Hepkg

/-- Start a fresh member with its own saved-index and publication laws. -/
theorem EtcdServer.wp_startCrFreshH_saved [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] [HasExt idIssueExt]
    (γil gBoot p lw : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (γr : ReadNames) (k0 : Nat) (qo : Option Qp) (L : SrvLent GF)
    (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptTH (fun cl => crFreshTMt lw IrB QB cl tag)
      (fun cl => crFreshTMht lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt gBoot lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half))) (crFreshTMt lw IrB QB) tag
      (fun cl j rt => srvRtCert cl j rt) (crRestartRow p lw hSnap).be crRestartChan
      (crFreshTMht lw IrB QB)) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt gBoot lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half))) (crFreshTMt lw IrB QB) tag0
      (crRestartMSt gBoot γr lw γil k0 (freshBootSeed gBoot lw))
      crRestartChan (crRestartRow p lw hSnap).be (crFreshTMht lw IrB QB) :=
  EtcdServer.wp_startCrFreshH γil gBoot lw p hSnap qo L δ IrB QB tag0
    (savedFreshMirK gBoot lw) (fun cl j rt => srvRtCert cl j rt) (freshBootSeed gBoot lw)
    (crRestartMSt gBoot γr lw γil k0 (freshBootSeed gBoot lw))
    hmono hpri hrm hQ hAS
    (fun γ γn rtm n => savedFreshMirK_kit gBoot lw γ.reg γ.dn γn rtm n)
    (savedFreshMirK_next gBoot lw)
    (runRtCLaw_savedFresh gBoot lw)
    (freshBootSeed_runSeedLaw gBoot lw)
    (freshRunLoad_of_mirK gBoot lw)
    (crFreshMSt_hMS gBoot γr lw γil k0 IrB QB (freshBootSeed gBoot lw))

end bridge
end Perennial.EtcdGrove.etcd_dist.Skel
