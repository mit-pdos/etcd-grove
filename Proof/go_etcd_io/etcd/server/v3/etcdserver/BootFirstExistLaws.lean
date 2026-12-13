/-
I-B, I-F. The first-start laws of `bootstrapBackend`'s name check, moved down from the proof modules
`bootstrapBackend.lean` (`bootstrapBackend.specFirstExist`) and `bootstrapBackendExistHalf.lean`
(`bootstrapBackend.existHalfIff.law`), names and statements unchanged, so that the defs modules
`m1/DataBornBackend`/`m1/DataBornSync` that state their callers import no proof (CLAUDE.md, "Import tiers").
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendHooks
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir
public import Proof.os.SharedExt
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

section existHalf
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Fs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-F. The fractional name check also rules out absence on a positive answer. -/
abbrev bootstrapBackend.existHalfIff.law : Prop :=
  ∀ (p : GoString) (N : Fs.NameSet) (j : Fs.Ino) (q : Qp) (h : Fs.NamesH),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre p N j q h }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
  {{ (x : Bool), RET #x; bootstrapBackend.existHalfPre p N j q h ∗
      ⌜∀ (d b : GoString), p = Fs.child d b → NameOk b → (x = false ↔ h.cur !! b = none)⌝ }}

end existHalf

section firstExist
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B, I-F. The first-start case keeps both facts returned by the name check. The caller
needs the second one to establish durability when this call skips directory sync. -/
abbrev bootstrapBackend.specFirstExist : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (cl : Cluster)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF) (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF) (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data)
    (Qc0 Qo0 Qs0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
          backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
        bootOpenLaw cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir Q Pr HkOk ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        bootSyncLaw mf Qo0 Qs0) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜HkOk Hk⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' Qo0 Qs0) i0 mf (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          bootBackendNewM cl N γA d D (mf.at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 }}

end firstExist

end EtcdGrove
end Perennial
