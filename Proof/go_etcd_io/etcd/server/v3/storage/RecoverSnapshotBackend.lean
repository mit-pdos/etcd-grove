/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/RecoverSnapshotBackend.lean` (bootstrap restart S4-A,
2026-12-02, #34): the old backend's consistent index read at its meta view (`schema.ReadConsistentIndex`,
joined with the `beExist = false` case at `c`), then the skip (`oldbe` returned) or the recovery
(`oldbe.Close()`, a fresh snapshotter, `OpenSnapshotBackend`), with the log lines. Lean-first.
-/
module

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
  intro _ _ cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh c1 s1 F c2 s2 bm Qc Qo Qr Tie Pr0 Pr Hk hdd hmo hc1 hc2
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
    simp only [rsbBe, interface.mkOk, GoInterface.ok.injEq] at Hbi
    subst Hbi
    dsimp only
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
    iunfold rsbRecPreMQPr at Hpre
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
    wp_apply (hOSB cfg ss sn mp hk dq dq' _ o P D W Pk K γd R' c1 s1 js F c2 s2 J bm Qc Qo Qr
        Pr Hk hdd rfl hc1 hc2)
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
