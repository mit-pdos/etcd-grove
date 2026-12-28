/- I-B, I-F. Link the boot observation to the actual alarm restore call. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlarm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section

namespace Perennial.EtcdGrove
open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.api _root_.Perennial.go_etcd_io.etcd.server.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B. The real restore call performs the requested observation while locked. -/
theorem EtcdServer.wp_restoreAlarmsObs [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.restoreAlarms.specObs (GF := GF) (hG := hG) :=
  EtcdServer.restoreAlarms.wp_proofObs schema.wp_NewAlarmBackend
    (v3alarm.NewAlarmStore.wp_proofObs
      (v3alarm.AlarmStore.restore.wp_proofObs schema.alarmBackend.wp_CreateAlarmBucket
        schema.alarmBackend.wp_GetAllAlarms
        (schema.alarmBackend.ForceCommit.wp_proofObs
          (backend.backend.ForceCommit.wp_proofObs
            (backend.batchTxBuffered.Commit.wp_proofObs backend.batchTx.wp_lock
              backend.batchTxBuffered.wp_commit backend.batchTx.wp_Unlock)))
        v3alarm.AlarmStore.wp_addToMap)
      v3alarm.AlarmStore.wp_Get v3alarm.AlarmStore.wp_Activate v3alarm.AlarmStore.wp_Deactivate)

end Perennial.EtcdGrove

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- I-B, I-F. At NewServer's alarm restore, spend the born store's stage-2
run token under the actual writer and recover the same run with bootClosed. -/
theorem dataBorn_restoreAlarms [HasExt reflectExt] (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (g : DataGB)
    (x : GName × Ino × Option Nat × GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (d : mvcc.KBReal) (cl : Cluster) (γA : ApplyNames) (Ir : IProp GF)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (γr : ReadNames) (k0 : Nat)
    (q : Qp) (γk : KVNames) (γa : auth.AuthNames) (stl : Loc) (RD : IProp GF)
    (s lg a0 : Loc) (dq : DFrac) (r : GMap GoString BktData)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk) (hci : ciKeys d.P) (hhas : d.P.has mvcc.alarmBI)
    (hr : r.insert go!"alarm" ∅ = restBootBk) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let W := mvcc.api.mvccW (GF := GF) d.gx
    let Pk := batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir)
    let Pr := srvPr (GF := GF) γr k0 γA.ph.ls
    let S := kitSet (.on γa)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvBeAddr s ↦{dq} (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be :
          GoInterface) ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB q ∗ backend.wbTok d.γB ∗
      backend.wbTok d.γB ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbPart d.γB S r ∗ backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      srvAlarmStoreAddr s ↦ a0 ∗ ⌜(r.lookup go!"alarm").getD ∅ = ∅⌝ ∗
      dataStoreB c img eqD L g γd γf WLb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ monoNatLbOwn g.γb 2 ∗
      cmtInvKc d.γB d.P W Pk
        (kbStageB c x.2.2.2 g.γb x.2.2.1) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout γt Hk Pr ∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] ∗ authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"restoreAlarms")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ backend.bOpen d.γB q ∗
      backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB S restBootBk ∗
      authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗
      ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ bootClosed g.γb ∗
      backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      srvBeAddr s ↦{dq} (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be :
          GoInterface) ∗
      ∃ a : Loc, ⌜a ≠ null⌝ ∗ srvAlarmStoreAddr s ↦ a ∗
        isAlarmStore a CorruptionCheck.noSpaceOnly ∗ alarmSt a d.be [] ∗ alarmApplyOk a CorruptionCheck.noSpaceOnly }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  dsimp only
  wp_start_folded as ⟨#Hlg, #Hz, Hbe, #Hb, Ho, Hwb, Hwb2, Hpl, Htk, Hrb, Hct, Ha0, %Hal,
    #HDS, Hv, #Hlb2, #Hci, #HL, Hauth⟩
  have hs := kitSet_of (.on γa) go!"alarm" (by simp [authBkts, auth.authBkts])
  ihave Hcb := dataBorn_alarm_obs c img eqD L γd γf g x WLb d cl γA Ir gic gout γt Hk
    (srvPr γr k0 γA.ph.ls) q γk γa stl RD hfresh hpin hci (schema.kb_RB d) $$ HDS Hv Hlb2 Hci HL Hauth
  wp_apply (EtcdServer.wp_restoreAlarmsObs s lg d (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir)) q a0 dq (kitSet (.on γa)) r
      (srvPr γr k0 γA.ph.ls) iprop(authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗
        ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ bootClosed g.γb) [] hs hhas CorruptionCheck.noSpaceOnly_nil)
    $$ [Hbe Ho Hwb Hwb2 Hpl Htk Hrb Hct Ha0 Hcb]
    as %aerr ⟨%Haerr, Ho, Hpl, Htk, Hrb, ⟨Hauth, Hv, #Hcl⟩, Hct, Hbe, Ha⟩
  · iframe Hbe Ho Hwb Hwb2 Hpl Htk Hrb Hct Ha0
    iframe #
    isplitr; · ipureintro; exact ⟨Hal, List.nodup_nil⟩
    isplitr; · iapply srvPr_rbUpdS_alarm γr k0 γA.ph.ls _ r hs
    rw [alarmBk_nil, hr]; iexact Hcb
  isimp only [alarmBk_nil, hr] at Hrb
  iapply HΦ
  iframe Ho Hpl Htk Hrb Hauth Hv Hcl Hct Hbe Ha
  ipureintro; exact Haerr
end Perennial.EtcdGrove.etcd_dist.Skel
