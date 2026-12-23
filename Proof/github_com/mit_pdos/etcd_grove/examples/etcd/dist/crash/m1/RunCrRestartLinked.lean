/- I-L. (ledger "Amendment D1 run channel and row"; zeldovich-4's applyNormal lead, item 8, 2026-12-14) **The selected
restart's run loop at codex-1's restart instance**: `run.spec` at a lent mode `L`, at the families of
`wp_batchCrRestart` (`WriterApplyCrLinked`): links `selCrLink γil`, the writer's predicate `savedWriterPr.P`, the server's CI
predicate `ciSavedAt g`, the hook's triple `srvCITriple` and predicate `crHookAt srvCITriple q`, the batch-lock family
`rtClaimRow cl tag lw (IrB tag) (QB tag)` per generation (the backend-indexed `IrB`/`QB` given per tag: `run` quantifies
its batch job over the generation), the channel with the loan (`loan := true`) and a fixed abstract `SnapshotRow`'s
`be`. The mirror row `MirK`, its seed `MirS` and the reload's certificate `RtC` are the saved instance's
(agy-1's). Over `wp_runL_of_jobsF`; the jobs at those families (`hAB` at every tag, `hAS` with the observer generation's
switch, codex-1's) and the laws are hypotheses until their producers land; the batch job is `wp_batchCrRestart`. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClosesQ
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterApplyCrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookBatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimSnapLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapshotName
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerReturnLinked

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

/-- The restart instance's batch-lock family per generation (`wp_applyEntryNormalCrRestart`'s `TMsc` at the tag). -/
abbrev crRestartTMt (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → TMFam GF :=
  fun cl tag => rtClaimRow cl tag lw (IrB tag) (QB tag)

/-- (ledger "Amendment D1 held family, layer 2: the restart instance") The restart instance's held family per
generation: the selected writer's held row over `rtMeta` (`heldClaimRow`, `WriterIncomingHooks`), for the batch and
the snapshot job alike. -/
abbrev crRestartTMht (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → ApplyNames → TMFam GF :=
  fun cl tag => heldClaimRow (rtMeta cl tag) lw (IrB tag) (QB tag)

/-- The selected restart's snapshot row: the guarded row (`SnapshotRow.guarded`, the timer's pin `p`) at the writer
name `lw` (`SnapshotRow.atWriter`: the apply thread keeps the name through every backend swap). -/
abbrev crRestartRow [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (p lw : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG)) : SnapshotRow (GF := GF) :=
  (SnapshotRow.guarded p hSnap).atWriter lw

/-- The restart instance's channel: the server's, with the loan. -/
abbrev crRestartChan : ApplyNames → GName → apply.KChan GF := fun γ w => { srvApi.srvChan γ w with loan := true }

/-- (ledger "Amendment D1 run row at stop") **A snapshot row's view at the stop**: `SnapshotRow.view`, its `carry`
dropped (the stop keeps no lend). -/
theorem SnapshotRow.stopView [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (row : SnapshotRow (GF := GF)) (s : Loc) (E : apply.AEnv GF) (lw : GName) :
    row.be s E lw ⊢ srvBeOwnLent s E lw ∗ ∃ d : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ row.own E.γ d := by
  iintro H
  icases (row.view s E lw).1 $$ H with ⟨Hbo, -, Hd⟩
  iframe Hbo Hd

/-- **`run` at the selected restart's instance** (see the file header): the batch job at every generation is codex-1's
`wp_batchCrRestart` at the tag (#92 7710777909: `selCrLink γil`, `savedWriterPr.P` at `boot.length`, `ciSavedAt g`,
`srvCITriple`, `crHookAt srvCITriple q`, `rtClaimRow cl tag lw (IrB tag) (QB tag)`, the row's `be`, the loan channel),
with its removal supply `hrm` (`memberSelected_rmT` at the selected mode) and `hQ` per tag. Hypotheses: the snapshot
job `hAS` at those families (codex-1's piece 3, with the observer generation's switch) and the mirror row's laws
(agy-1's saved instance). The hook is `hookWithNames δ (crHookAt …)` at the server's initial apply names `δ`
(codex-1 #92 7712102904: it keeps the names `applySnapshot` identifies the store by); the batch job is wrapped by
`wp_batch_withNames δ`, the revoke law is `runRevokeLaw_any`, the freeze law `rtClaimRow_freeze` per tag. The stop runs over the row's view
(`SnapshotRow.stopView`, its `carry` dropped; ledger "Amendment D1 run row at stop"), taking the window share and
leaving the row's quarter with the row. -/
theorem EtcdServer.wp_runCrRestart [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (γil g lw : GName) (qo : Option Qp) (L : SrvLent GF) (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (row : SnapshotRow (GF := GF)) (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptT (fun cl => crRestartTMt lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag RtC row.be crRestartChan)
    (hKit : runKitLaw MirK srvCITriple (ciSavedAt g)) (hNext : runNextLaw (GF := GF) MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw (GF := GF) (ciSavedAt g) MirK)
    :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag0 MirS crRestartChan row.be :=
  EtcdServer.wp_runL_of_jobsF _ _ L qo (ciSavedAt g) srvCITriple (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half)))
    (crRestartTMt lw IrB QB) tag0 MirK RtC MirS crRestartChan row.be
    -- (ledger "Amendment D1 held family") the held family at the lock's, until the instance takes `heldClaimRow`
    (fun cl tag _ => crRestartTMt lw IrB QB cl tag)
    (fun tag => wp_batch_withNames δ
      (EtcdServer.wp_batchCrRestart γil g lw qo tag (IrB tag) (QB tag) L hmono (hrm tag) (hQ tag) row hpri))
    hAS hKit hNext hRtC hSeed hLS (runRevokeLaw_any _ _)
    (fun cl tag => tmFreezeLawH_of (rtClaimRow_freeze cl tag lw (IrB tag) (QB tag) g (hQ tag))) row.own (SnapshotRow.stopView row)

/-- (ledger "Amendment D1 start at the families") **`start` at the selected restart's instance**: `wp_startL_of_runF`
over `wp_runCrRestart`, with the built row's meta-snapshot bundle `MSt` and its law `hMS` (agy-1's selected core:
`run`'s meta-snapshot rows at `rtClaimRow` per tag and the saved seed `MirS`, its `monoNatLbOwn gBoot 0`). -/
theorem EtcdServer.wp_startCrRestart [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (γil g lw : GName) (qo : Option Qp) (L : SrvLent GF) (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (row : SnapshotRow (GF := GF)) (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (MSt : Cluster → ApplyNames → RNNames GF → IProp GF) [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)]
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptT (fun cl => crRestartTMt lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag RtC row.be
      crRestartChan)
    (hKit : runKitLaw MirK srvCITriple (ciSavedAt g)) (hNext : runNextLaw (GF := GF) MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw (GF := GF) (ciSavedAt g) MirK)
    (hMS : ∀ cl γ γn, MSt cl γ γn ⊢
      (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (crRestartTMt lw IrB QB cl tag)) ∗ MirS γ γn) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag0 MSt
      crRestartChan row.be :=
  EtcdServer.wp_startL_of_runF _ _ L qo MSt
    (EtcdServer.wp_runCrRestart γil g lw qo L δ IrB QB row tag0 MirK RtC MirS hmono hpri hrm hQ hAS hKit hNext hRtC
      hSeed hLS) hMS

/-- (ledger "Amendment D1 held family, layer 2: the restart instance") **`run` at the selected restart's instance,
held**: `wp_runCrRestart` with the stop channels' and the server view's held lock at the selected writer's
(`crRestartTMht`: `heldClaimRow (rtMeta cl tag) lw (IrB tag) (QB tag)`, for the batch and the snapshot job), and the
snapshot row the guarded one at the writer `lw` (`crRestartRow`). The batch job is `wp_batchCrRestartH` per tag,
both freeze laws codex-1's (`rtClaimRow_freezeDH`, `rtClaimRow_freezeH`); the floor raise at the held family `hrm`
and the snapshot job `hAS` at it are arguments. -/
theorem EtcdServer.wp_runCrRestartH [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (γil g lw p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (qo : Option Qp) (L : SrvLent GF) (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptTH (fun cl => crRestartTMt lw IrB QB cl tag)
      (fun cl => crRestartTMht lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag RtC
      (crRestartRow p lw hSnap).be crRestartChan (crRestartTMht lw IrB QB))
    (hKit : runKitLaw MirK srvCITriple (ciSavedAt g)) (hNext : runNextLaw (GF := GF) MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw (GF := GF) (ciSavedAt g) MirK) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag0 MirS crRestartChan
      (crRestartRow p lw hSnap).be (crRestartTMht lw IrB QB) :=
  EtcdServer.wp_runL_of_jobsF _ _ L qo (ciSavedAt g) srvCITriple (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half)))
    (crRestartTMt lw IrB QB) tag0 MirK RtC MirS crRestartChan (crRestartRow p lw hSnap).be
    (crRestartTMht lw IrB QB)
    (fun tag => wp_batch_withNames δ (TMsch := fun cl => crRestartTMht lw IrB QB cl tag)
      (EtcdServer.wp_batchCrRestartH γil g lw qo tag (IrB tag) (QB tag) L hmono (hrm tag) (hQ tag)
        (crRestartRow p lw hSnap) hpri))
    hAS hKit hNext hRtC hSeed hLS (runRevokeLaw_any _ _)
    (fun cl tag => rtClaimRow_freezeH cl tag lw g (IrB tag) (QB tag) (hQ tag)) (crRestartRow p lw hSnap).own
    (SnapshotRow.stopView (crRestartRow p lw hSnap))

/-- (ledger "Amendment D1 held family, layer 2: the restart instance") **`start` at the selected restart's instance,
held**: `wp_startL_of_runF` over `wp_runCrRestartH` (`wp_startCrRestart`'s, at the held family `crRestartTMht` and
the guarded row at the writer `lw`). -/
theorem EtcdServer.wp_startCrRestartH [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (γil g lw p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (qo : Option Qp) (L : SrvLent GF) (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (MSt : Cluster → ApplyNames → RNNames GF → IProp GF) [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)]
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptTH (fun cl => crRestartTMt lw IrB QB cl tag)
      (fun cl => crRestartTMht lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag RtC
      (crRestartRow p lw hSnap).be crRestartChan (crRestartTMht lw IrB QB))
    (hKit : runKitLaw MirK srvCITriple (ciSavedAt g)) (hNext : runNextLaw (GF := GF) MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw (GF := GF) (ciSavedAt g) MirK)
    (hMS : ∀ cl γ γn, MSt cl γ γn ⊢
      (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (crRestartTMt lw IrB QB cl tag)) ∗ MirS γ γn) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag0 MSt
      crRestartChan (crRestartRow p lw hSnap).be (crRestartTMht lw IrB QB) :=
  EtcdServer.wp_startL_of_runF _ _ L qo (TMht := crRestartTMht lw IrB QB) MSt
    (EtcdServer.wp_runCrRestartH γil g lw p hSnap qo L δ IrB QB tag0 MirK RtC MirS hmono hpri hrm hQ hAS hKit hNext
      hRtC hSeed hLS) hMS

end linked

end EtcdGrove
end Perennial
