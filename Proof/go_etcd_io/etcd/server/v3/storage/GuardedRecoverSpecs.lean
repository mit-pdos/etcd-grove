/- Snapshot recovery with a guarded replacement backend. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedSnapshotSpecs
public import Spec.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend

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

/-- The old backend closes under its original lock contract. Only the
replacement backend receives the new guard and post-hook resource. -/
def rsbRecPreMQPrGH (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk Pkh K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    IProp GF :=
  iprop(∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo Pr0 Hk0 ∗
    isStopChansM γo P0 W0 Pk0 bo t Pr0 ∗ bOpen γo 1 ∗ X ∗
    commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y Pr0 Hk0 ∗
    (∀ is : Fs.Ino, openPreRGH G cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
      P D W Pk Pkh K (bm is) Pr Hk) ∗
    ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗
    ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
    (∀ D0 : Data, recClosedAtM γo t D0 -∗ ⌜Tie D0⌝ -∗ ⌜js = J⌝ -∗
      renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd c1 s1 s2 J
        F Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
      |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)))

/-- Recovery preserves idle bucket ownership and returns the commit
invariant at the resource established by the replacement backend's hook. -/
abbrev storage.RecoverSnapshotBackend.specPrInGH : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk Pkh K : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      (if beExist then
        iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
          □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
       else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
      (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
        rsbRecPreMQPrGH G cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk Pkh K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk ∗ Kr) ∗
      □ (∀ D0 : Data, ⌜uint.Z c < uint.Z md.Index'⌝ -∗ bStopView γo P0 W0 Pk0 D0 ∗ Kr ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ Kr ∗ ⌜Tie D0⌝) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend))
      (Val #cfg)) (Val #(rsbBe bo))) (Val #sn)) (Val #beExist)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜uint.Z md.Index' ≤ uint.Z c ∧ be = rsbBe bo ∧ err = GoInterface.nil⌝ ∗
          (if beExist then RT else iprop(True)) ∗ Rh) ∨
       (⌜uint.Z c < uint.Z md.Index'⌝ ∗ Y ∗ Kr ∗
          (∃ D0 : Data, bStopView γo P0 W0 Pk0 D0 ∗ (bClosedM γo t D0 ∨ ⌜¬ dbCloseOk⌝)) ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
              ⌜be = rsbBe b⌝ ∗ newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
              ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir'))⌝ ∗
              (∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R') ∗
              ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)))) }}

/-- The rename selects an inode. Its open precondition supplies a seed
and a law that converts the seed and the initial commit record into K. -/
abbrev storage.OpenSnapshotBackend.specInGHWith : Prop :=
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
      (∀ is : Fs.Ino, ∃ K0 : BNames → IProp GF,
        ⌜handsOffCommit P W Pk Pkh K0 K (bm is) D Pr Hk⌝ ∗
        openPreRGH G cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
          P D W Pk Pkh K0 (bm is) Pr Hk) ∗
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

/-- Only the replacement backend uses the inode's commit handoff.
The old backend closes under its original lock contract. -/
def rsbRecPreMQPrGHWith (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk Pkh K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    IProp GF :=
  iprop(∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo Pr0 Hk0 ∗
    isStopChansM γo P0 W0 Pk0 bo t Pr0 ∗ bOpen γo 1 ∗ X ∗
    commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y Pr0 Hk0 ∗
    (∀ is : Fs.Ino, ∃ K0 : BNames → IProp GF,
      ⌜handsOffCommit P W Pk Pkh K0 K (bm is) D Pr Hk⌝ ∗
      openPreRGH G cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P D W Pk Pkh K0 (bm is) Pr Hk) ∗
    ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗
    ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
    (∀ D0 : Data, recClosedAtM γo t D0 -∗ ⌜Tie D0⌝ -∗ ⌜js = J⌝ -∗
      renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd c1 s1 s2 J
        F Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
      |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)))

/-- Successful replacement delivers K for the opened backend.
Skipping recovery leaves the old backend and its resources in place. -/
abbrev storage.RecoverSnapshotBackend.specPrInGHWith : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk Pkh K : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      (if beExist then
        iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
          □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
       else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
      (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
        rsbRecPreMQPrGHWith G cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk Pkh K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk ∗ Kr) ∗
      □ (∀ D0 : Data, ⌜uint.Z c < uint.Z md.Index'⌝ -∗ bStopView γo P0 W0 Pk0 D0 ∗ Kr ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ Kr ∗ ⌜Tie D0⌝) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend))
      (Val #cfg)) (Val #(rsbBe bo))) (Val #sn)) (Val #beExist)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜uint.Z md.Index' ≤ uint.Z c ∧ be = rsbBe bo ∧ err = GoInterface.nil⌝ ∗
          (if beExist then RT else iprop(True)) ∗ Rh) ∨
       (⌜uint.Z c < uint.Z md.Index'⌝ ∗ Y ∗ Kr ∗
          (∃ D0 : Data, bStopView γo P0 W0 Pk0 D0 ∗ (bClosedM γo t D0 ∨ ⌜¬ dbCloseOk⌝)) ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
              ⌜be = rsbBe b⌝ ∗ newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
              ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir'))⌝ ∗
              (∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R') ∗
              ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)))) }}

end spec

end EtcdGrove
end Perennial
