/- The snapshot opener passes the hook contract to the backend opened
at the renamed inode. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedStorageSpecs
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- The guarded open contract at the inode selected by the snapshot rename. -/
abbrev storage.OpenSnapshotBackend.specInGH : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (P : BParams) (D : Data) (W Pk Pkh K : BNames → IProp GF) (γo : VDB)
    (R' : IProp GF) (c1 : Qp) (s1 : Option Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (c2 : Qp) (s2 : Option Qp) (J : Fs.Ino)
    (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr Rp : Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J ∗
      (∀ is : Fs.Ino, openPreRGH G cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P D W Pk Pkh K (bm is) Pr Hk) ∗
      (⌜js = J⌝ -∗ renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γo
        c1 s1 s2 J F Qr) ∗
      (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
        renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
        |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend)) (Val #cfg))
      (Val #ss)) (Val #sn)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
          newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk ∗
          hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
          openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
          bFile γ (config.backendPathOf cfg.DataDir') ∗
          renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
            (config.backendPathOf cfg.DataDir')) ∨
       (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
          ¬ (snap.dirReadOk ss ∧
            renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir'))⌝ ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J)) }}

end spec

end EtcdGrove
end Perennial
