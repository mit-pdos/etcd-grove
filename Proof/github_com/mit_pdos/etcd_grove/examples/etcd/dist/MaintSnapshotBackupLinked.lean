/- Invoke the translated etcdutl Save against the exact combined table
used by wp_Serve_snapshot. The address can be fixed before either call. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotServeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.ManagerBackupLinked
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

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
variable [HasExt reflectExt] [HasExt clockExt] [go.BasicIntoValInj]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)]

open CorruptionCheck

theorem v3Manager.Save.wp_at_server [HasExt netExt] [π : NetProtoGS]
    (Γ : DistView) (wl : Option KVWl) (member : w64) (γ : ServerRaftNames)
    (ha : Γ.auth = false) (fl : Nat → IProp GF)
    (s lg : Loc) (cfg : Config) (ep : GoString)
    (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (hs ht : NamesH)
    (hb : NameOk b) (hpart : hs.cur !! (b ++ go!".part") = none) (hdb : ht.cur !! b = none)
    (ci : GoInterfaceOk) (V : WEnv GF)
    (hu : cfg.Username' = []) (hep : Net.addrOk ep = true)
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (hvalid : ∀ D T, accept D T → validImage D T)
    (digest : List w8 → List w8) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
      s ↦ ({ (zero_val v3Manager) with lg' := lg } : v3Manager) ∗ threadTok ∗ clientCfgOk cfg [ep] ∗
      zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" ∗
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) ep
        (withSnapshot (etcdSvcMaintW Γ wl member (hashAnswerOk γ Γ.kv) fl) accept digest)) ∗
      ctxOk ci cd ∗ context.isContext ci cd ∗
      osInv ∗ osSharedInv R ∗ osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht }}
    (App (App (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Save"))
      (Val #(GoInterface.ok ci))) (Val #cfg)) (Val #(child d b)))
  {{ (vs : GoString) (err : GoInterface), RET (PairV #vs #err);
       s ↦ ({ (zero_val v3Manager) with lg' := lg } : v3Manager) ∗ threadTok ∗
       (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ osPathS R d (.own qd) j ∗
         osCallPerm (callKey R d) qc ∗
         ∃ (cid mid : w64) (D : Data) (T : Nat),
           restore.published b j cid mid digest vs D T ∗ ⌜accept D T⌝)) }} := by
  iintro %Φ ⟨#Hpkg, Hlog, Htok, Hcfg, #Hlg, #Hname, ⟨%σ, #Haddr⟩, Hctx, #Hci, Hfs⟩ HΦ
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of context.wp_ErrAny rpctypesEtcdError_asTarget $$ Hcp
  iunfold ctxErrClientAllW at Hall
  ihave Hce := Hall $$ %ci %cd Hci
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hlog
  iStructNamedSuffix Hlog "M"
  icases threadTok_level0.1 $$ Htok with ⟨Htok, Hrest⟩
  wp_apply v3Manager.Save.wp_backup s lg cfg ep d b R j qd qc hs ht hb hpart hdb ci V hu
    (addrOk_passthroughBytes hep) hclean hpath hfits cd accept hvalid digest _
    (withSnapshot_entry Γ wl member (hashAnswerOk γ Γ.kv) fl ha accept digest)
    $$ [lgM Htok Hcfg Hctx Hce Hfs] as %vs %err ⟨HlgM, Htok, Hres⟩
  · iframe lgM Htok Hcfg Hctx Hce Hfs; iframe #
  iapply HΦ
  ihave Htok := threadTok_level0.2 $$ [$Htok $Hrest]
  iframe Htok Hres
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end Perennial.EtcdGrove.backend.SnapshotPipe
