/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/RecoverSnapshotBackend.lean` (bootstrap restart S4-A,
2026-12-02, #34): the old backend's consistent index read at its meta view (`schema.ReadConsistentIndex`,
joined with the `beExist = false` case at `c`), then the skip (`oldbe` returned) or the recovery
(`oldbe.Close()`, a fresh snapshotter, `OpenSnapshotBackend`), with the log lines. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedRecoverSpecs
public import Spec.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__SnapDir
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.New
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Logger__Info

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `ServerConfig`'s `TypeRepr` from its `TypeAssumptions` (as `OpenSnapshotBackend.lean`'s). -/
instance (priority := high) rsb_serverConfig_typeRepr :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
instance (priority := high) rsb_serverConfig_typeRepr_u :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.underlying
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)

/-- The recovery code forwards the opener's precondition and both parts
of its successful result. The guard and the hook resource stay abstract. -/
private theorem storage.RecoverSnapshotBackend.wp_proofPrAt
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (OP : IProp GF) (NP : Fs.Ino → Loc → BNames → Fs.Ino → IProp GF)
    (OO : Fs.Ino → BNames → Fs.Ino → IProp GF)
    (hdd : cfg.DataDir'.length < 2 ^ 60) (hmo : (o.map SnapMetaC.model).getD metaZero = md)
    (hOSB : ∀ (ss : Loc) (js J : Fs.Ino),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
          sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
          OP ∗
          (⌜js = J⌝ -∗ renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd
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
              NP is b γ i0 ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              OO is γ i0 ∗ R' ∗ Rp is ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
              ¬ (snap.dirReadOk ss ∧
                renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir'))⌝ ∗
              snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
        (if beExist then
          iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
            □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
         else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
        (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
          (∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo Pr0 Hk0 ∗
            isStopChansM γo P0 W0 Pk0 bo t Pr0 ∗ bOpen γo 1 ∗ X ∗
            commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y Pr0 Hk0 ∗
            OP ∗
            ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗
            ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
            (∀ D0 : Data, recClosedAtM γo t D0 -∗ ⌜Tie D0⌝ -∗ ⌜js = J⌝ -∗
              renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd c1 s1 s2 J
                F Qr) ∗
            (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
              |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is))) ∗ Kr) ∗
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
                ⌜be = rsbBe b⌝ ∗ NP is b γ i0 ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                OO is γ i0 ∗ R' ∗ Rp is ∗
                bFile γ (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                  (config.backendPathOf cfg.DataDir')) ∨
             (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
                ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                  (config.backendPathOf cfg.DataDir'))⌝ ∗
                (∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R') ∗
                ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)))) }} := by
  subst hmo
  wp_start as ⟨#Hlg, Hmdp, Hsm, Hbe, HRh, Hwand, #Htie⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
  · iPkgInit
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamed Hcf
  -- the index read (`beExist`), joined with the `0` of `!beExist` at `c`
  wp_join iprop(consistentIndex_ptr ↦ c ∗ oldbe_ptr ↦ rsbBe bo ∗ (if beExist then RT else iprop(True)))
    with [consistentIndex oldbe Hbe] as ⟨consistentIndex, oldbe, HRTo⟩
  · icases Hbe with %hc
    subst hc
    iframe consistentIndex oldbe
  · icases Hbe with ⟨#Hbe, HRT, #Hacc⟩
    iunfold isMetaBackend at Hbe
    icases Hbe with ⟨%bi, %Hbi, #HReadTx⟩
    simp only [rsbBe, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Hbi
    subst Hbi
    try dsimp only
    (try wp_auto)
    wp_apply HReadTx as %rt ⟨#Hrt, -⟩
    (try wp_auto)
    wp_apply_core (hRCI rt E View RT) $$ [HRT] [consistentIndex oldbe]
    · iframe Hsch Hrt HRT
    iunfold readCIAU
    iunfold readAU
    ihave Hacc1 := Hacc
    imod Hacc1 with ⟨%m, Hv, %hm, Hcl⟩
    subst hm
    imodintro
    iexists m
    iframe Hv
    iintro Hv
    imod Hcl $$ Hv with -
    imodintro
    by_cases h0 : m.1 = W64 0
    · simp only [h0, ↓reduceIte]
      iintro HRT
      (try wp_auto)
      wp_join_done
    · simp only [h0, ↓reduceIte]
      ihave Hacc2 := Hacc
      imod Hacc2 with ⟨%m', Hv', %-, Hcl'⟩
      imodintro
      iexists m'
      iframe Hv'
      iintro Hv'
      imod Hcl' $$ Hv' with -
      imodintro
      iintro HRT
      (try wp_auto)
      wp_join_done
  (try wp_auto)
  wp_apply hGetIndex $$ [$Hrpb $Hsm] as Hsm
  (try wp_auto)
  wp_if_destruct
  · -- the skip: `oldbe`, `nil`
    wp_apply hU64 as %f1 -
    try (· iframe #)
    try wp_auto
    wp_apply hGetIndex $$ [$Hrpb $Hsm] as Hsm
    try wp_auto
    wp_apply hU64 as %f2 -
    try (· iframe #)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply hInfo
    try (· iframe #)
    try wp_auto
    iapply HΦ
    iframe Hmdp Hsm
    ileft
    iframe HRTo HRh
    ipureintro
    exact ⟨Hif, rfl, rfl⟩
  · -- the recovery
    have hlt : uint.Z c < uint.Z ((o.map SnapMetaC.model).getD metaZero).Index' := by word
    wp_apply hU64 as %f1 -
    try (· iframe #)
    try wp_auto
    wp_apply hGetIndex $$ [$Hrpb $Hsm] as Hsm
    try wp_auto
    wp_apply hU64 as %f2 -
    try (· iframe #)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply hInfo
    try (· iframe #)
    try wp_auto
    ispecialize Hwand $$ %hlt HRTo HRh
    icases Hwand with ⟨Hpre, HKr⟩
    icases Hpre with ⟨%Pkh0, %Sv0, %HkC0, #HB, HSC, Hopen, HX, Hreq, Hopre, %js, Hheld, %J, Hpath, Hst, Hkn⟩
    wp_apply hClose γo P0 W0 Pk0 Pkh0 Sv0 Pr0 HkC0 bo X Y t $$ [HSC Hopen HX Hreq] as %cerr ⟨HY, Hstop⟩
    · iframe HSC Hopen HX Hreq; iframe #
    -- (T1, 2026-12-05) `Close`'s commit witness to the caller's update (`Close` succeeds: `dbCloseOk` holds)
    icases Hstop with ⟨%D0, Hsv, Hc⟩
    icases Hc with (⟨-, Hc⟩ | %Hc)
    rotate_left
    · exact absurd (show backend.dbCloseOk from trivial) Hc
    -- (T+B1) `Close`'s witness at the data it closed, and the caller's tie at it (the frame `Kr` lent)
    icases bClosedM_recClosedAtM γo t D0 $$ Hc with ⟨Hc, #Hrc⟩
    imod Htie $$ %D0 %hlt [Hsv HKr] with ⟨Hsv, HKr, %htie⟩
    · iframe Hsv HKr
    ispecialize Hst $$ %D0 Hrc %htie
    try wp_auto
    wp_apply (hSnapDir cfg_ptr _ cfg.DataDir' hdd) $$ [$DataDir] as -
    wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨_, rfl⟩) $$ [] as %ss Hss
    · iapply zapLoggerOk_orNil
      iexact Hlg
    try wp_auto
    wp_apply (hOSB ss js J)
      $$ [$Hpkg $Hss $Hmdp $Hsm $Hheld $Hpath $Hopre $Hst $Hkn] as %be %err ⟨Hmdp, Hsm, Hres⟩
    try wp_auto
    iapply HΦ
    iframe Hmdp Hsm
    iright
    iframe HY HKr
    isplitr
    · ipureintro; exact hlt
    isplitl [Hsv Hc]
    · iexists D0
      iframe Hsv
      ileft; iexact Hc
    icases Hres with (Hok | ⟨%Hp, H1, H2⟩)
    · ileft; iexact Hok
    · iright
      isplitr
      · ipureintro
        exact ⟨Hp.1, Hp.2.1, ss, Hp.2.2⟩
      isplitl [H1]
      · iexists js; iexact H1
      iexists J
      iexact H2

theorem storage.RecoverSnapshotBackend.wp_proofPr
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG)) :
    storage.RecoverSnapshotBackend.specPr (GF := GF) (hG := hG) := by
  intro _ _ cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk hdd hmo hc1 hc2
  exact storage.RecoverSnapshotBackend.wp_proofPrAt hRCI hGetIndex hU64 hInfo hClose hSnapDir hNew
    cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0
    iprop(∀ is : Fs.Ino, openPreR cfg (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) P D W Pk K (bm is) Pr Hk)
    (fun is b γ i0 => newPostKM γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk)
    (fun is γ i0 => openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    hdd hmo (fun ss js J => hOSB cfg ss sn mp hk dq dq' md o P D W Pk K γd R' c1 s1 js F c2 s2 J
      bm Qc Qo Qr Rp Pr Hk hdd hmo hc1 hc2)

/-- Recovery preserving idle bucket ownership. -/
theorem storage.RecoverSnapshotBackend.wp_proofPrIn
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.specIn (GF := GF) (hG := hG)) :
    storage.RecoverSnapshotBackend.specPrIn (GF := GF) (hG := hG) := by
  intro _ _ cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk hdd hmo hc1 hc2
  exact storage.RecoverSnapshotBackend.wp_proofPrAt hRCI hGetIndex hU64 hInfo hClose hSnapDir hNew
    cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0
    iprop(∀ is : Fs.Ino, openPreR cfg (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) P D W Pk K (bm is) Pr Hk)
    (fun is b γ i0 => newPostKMIn γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk)
    (fun is γ i0 => openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    hdd hmo (fun ss js J => hOSB cfg ss sn mp hk dq dq' md o P D W Pk K γd R' c1 s1 js F c2 s2 J
      bm Qc Qo Qr Rp Pr Hk hdd hmo hc1 hc2)

/-- Recovery with a guarded replacement backend and a distinct post-hook resource. -/
theorem storage.RecoverSnapshotBackend.wp_proofPrInGH
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.specInGH (GF := GF) (hG := hG)) :
    storage.RecoverSnapshotBackend.specPrInGH (GF := GF) (hG := hG) := by
  intro _ _ G cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk Pkh K γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk hrel hdd hmo hc1 hc2
  exact storage.RecoverSnapshotBackend.wp_proofPrAt hRCI hGetIndex hU64 hInfo hClose hSnapDir hNew
    cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0
    iprop(∀ is : Fs.Ino, openPreRGH G cfg (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) P D W Pk Pkh K (bm is) Pr Hk)
    (fun is b γ i0 => newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk)
    (fun is γ i0 => openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    hdd hmo (fun ss js J => hOSB G cfg ss sn mp hk dq dq' md o P D W Pk Pkh K γd R' c1 s1 js F c2 s2 J
      bm Qc Qo Qr Rp Pr Hk hrel hdd hmo hc1 hc2)

/-- Forward the inode-specific commit handoff on the replacement path. -/
theorem storage.RecoverSnapshotBackend.wp_proofPrInGHWith
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.specInGHWith (GF := GF) (hG := hG)) :
    storage.RecoverSnapshotBackend.specPrInGHWith (GF := GF) (hG := hG) := by
  intro _ _ G cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk Pkh K γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk hrel hdd hmo hc1 hc2
  exact storage.RecoverSnapshotBackend.wp_proofPrAt hRCI hGetIndex hU64 hInfo hClose hSnapDir hNew
    cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0
    iprop(∀ is : Fs.Ino, ∃ K0 : BNames → IProp GF,
      ⌜handsOffCommit P W Pk Pkh K0 K (bm is) D Pr Hk⌝ ∗
      openPreRGH G cfg (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) P D W Pk Pkh K0 (bm is) Pr Hk)
    (fun is b γ i0 => newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk)
    (fun is γ i0 => openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    hdd hmo (fun ss js J => hOSB G cfg ss sn mp hk dq dq' md o P D W Pk Pkh K γd R' c1 s1 js F c2 s2 J
      bm Qc Qo Qr Rp Pr Hk hrel hdd hmo hc1 hc2)

theorem storage.RecoverSnapshotBackend.wp_proof
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG)) :
    storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG) :=
  storage.RecoverSnapshotBackend.spec_of_Pr
    (storage.RecoverSnapshotBackend.wp_proofPr hRCI hGetIndex hU64 hInfo hClose hSnapDir hNew hOSB)

end proof

end EtcdGrove
end Perennial
