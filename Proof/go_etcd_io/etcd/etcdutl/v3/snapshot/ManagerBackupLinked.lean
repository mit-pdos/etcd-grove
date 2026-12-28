/- etcdutl's Save forwards the manager's logger and returns the version
and error from the snapshot client. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SnapshotBackupLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb Fs Net
open go_etcd_io.etcd.api.v3 etcd_dist client
open _root_.Perennial.go_etcd_io.etcd.client.v3 (Config)
open go_etcd_io.etcd.etcdutl.v3.snapshot (v3Manager)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [go.BasicIntoValInj]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)]

/-- Save preserves the manager's logger field on both paths. On success
the returned version and published file refer to the same server image. -/
theorem v3Manager.Save.wp_backup [HasExt netExt] [NetProtoGS] [NetSlotGS]
    (s lg : Loc) (cfg : Config) (ep : GoString)
    (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (hs ht : NamesH)
    (hb : NameOk b) (hpart : hs.cur !! (b ++ go!".part") = none) (hdb : ht.cur !! b = none)
    (ci : GoInterfaceOk) (V : WEnv GF)
    (hu : cfg.Username' = []) (hp : ∀ b ∈ ep, passthroughByteOk b)
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (hvalid : ∀ D T, accept D T → validImage D T)
    (digest : List w8 → List w8) (Svc : GrpcSvc GF)
    (hentry : Svc snapshotPath = some (snapshotEntry accept digest)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
      s.[v3Manager, go!"lg"] ↦ lg ∗ levelTok 0 ∗ clientCfgOk cfg [ep] ∗
      zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" ∗
      grpcAddrAt (Gg := hG.goose_globalGS) ep Svc ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ context.isContext ci cd ∗
      osInv ∗ osSharedInv R ∗ osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht }}
    (App (App (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Save"))
      (Val #(GoInterface.ok ci))) (Val #cfg)) (Val #(child d b)))
  {{ (vs : GoString) (err : GoInterface), RET (PairV #vs #err);
       s.[v3Manager, go!"lg"] ↦ lg ∗ levelTok 0 ∗
       (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ osPathS R d (.own qd) j ∗
         osCallPerm (callKey R d) qc ∗
         ∃ (cid mid : w64) (D : Data) (T : Nat),
           restore.published b j cid mid digest vs D T ∗ ⌜accept D T⌝)) }} := by
  wp_start as ⟨Hlog, Htok, Hcfg, #Hlg, #Hname, #Haddr, Hctx, Hce, Hci,
    #Hi, #Hsi, Hd, Hc, Hs, Ht⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.snapshot $$ []
  · iPkgInit
  wp_auto
  wp_apply SaveWithVersion.wp_backup lg cfg ep d b R j qd qc hs ht hb hpart hdb ci V hu hp
    hclean hpath hfits cd accept hvalid digest Svc hentry
    $$ [$Hpkg $Htok $Hcfg $Hlg $Hname $Haddr $Hctx $Hce $Hci $Hi $Hsi $Hd $Hc $Hs $Ht]
    as %vs %err ⟨Htok, Hr⟩
  iapply HΦ
  iframe Hlog Htok Hr

end Perennial.EtcdGrove.backend.SnapshotPipe
