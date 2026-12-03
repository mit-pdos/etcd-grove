/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/UpdateCapability.lean` (recover-proof,
2026-12-03): `enableMapMu`'s write lock through the package fact's guard (`capInit`, `CapPool.lean`),
`curVersion` and `enabledMap` written under it (`capMapP` at `1`), the new map from the read-only
capability table (`capMapsOk`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.IsValidClusterVersionChange
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.Assumptions]

theorem api.UpdateCapability.wp_proof
    (hIVC : version.IsValidClusterVersionChange.spec (GF := GF) (hG := hG))
    (hVS : semver.Version.String.spec (GF := GF) (hG := hG))
    (hVC : version.Cluster.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    api.UpdateCapability.spec (GF := GF) (hG := hG) := by
  intro lg v
  wp_start as ⟨#Hlg, #Hv⟩
  ihave Hi : (capInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold capInit at Hi
  icases Hi with ⟨#Hguard, #Hmaps, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hvp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #Hav : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hzp : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · -- `v == nil`: return
    iapply HΦ; itrivial
  · icases Hv with (%Hvn | ⟨%x, #Hx⟩)
    · exact absurd Hvn (by assumption)
    wp_apply (sync.RWMutex.wp_Lock_guard (globalAddr enableMapMu) capMapP) $$ [$Hsync $Hguard]
      as ⟨Hlk, HR⟩
    iunfold capMapP at HR
    icases HR with ⟨%m, %cv, Hm, Hcv, #Hc, #Hcvx⟩
    wp_auto
    -- `if curVersion != nil && !IsValidClusterVersionChange(curVersion, v)`
    have Hchk : cv = null ∨ cv ≠ null := by by_cases h : cv = null <;> simp [h]
    iunfold capMapsOk at Hmaps
    icases Hmaps with ⟨%cm, %cmm, #Hcm, #Hcmm, #Hacc⟩
    rcases Hchk with Hcn | Hcn
    · subst Hcn
      wp_auto
      -- `curVersion = v; enabledMap = capabilityMaps[curVersion.String()]`
      wp_apply (hVS v DFrac.discard x) $$ [$Hsp $Hx] as -
      (try wp_auto)
      wp_apply (wp_map_lookup1 (K := GoString) (V := Loc) go.string
        (go.GoType.MapType Capability.ty go.bool) cm cmm (semver.render x) DFrac.discard) $$ [$Hcmm] as -
      (try wp_auto)
      ihave #Hnm : iprop(⌜(cmm !! semver.render x).getD (zero_val Loc) = map.nil⌝ ∨
          ∃ mm : GMap GoString Bool, ((cmm !! semver.render x).getD (zero_val Loc)) ↦$□ mm) $$ []
      · rcases hk : cmm !! semver.render x with _ | w
        · ileft; ipureintro; rfl
        · iright
          try simp only [Option.getD_some]
          iunfold capMapsAcc at Hacc
          ihave Hw := Hacc $$ %(semver.render x) %w %hk
          iexact Hw
      wp_apply (sync.RWMutex.wp_Unlock_guard (globalAddr enableMapMu) capMapP) $$ [$Hsync $Hlk Hm Hcv]
      · (try inext); iunfold capMapP
        iexists _, v
        iframe Hm Hcv
        isplitl []
        · iexact Hnm
        iright; iexists x; iexact Hx
      (try wp_auto)
      -- `if lg != nil { lg.Info(...) }`
      icases Hlg with (%Hln | #Hlgok)
      · subst Hln
        (try wp_auto)
        iapply HΦ; itrivial
      · ihave %Hlgnn := zapLoggerOk_ne_null $$ Hlgok
        (try rw [decide_eq_false Hlgnn])
        (try wp_auto)
        wp_apply (hVS v DFrac.discard x) $$ [$Hsp $Hx] as -
        (try wp_auto)
        wp_apply hVC as %cs -
        (try wp_auto)
        wp_apply hZS as %f -
        (try wp_auto)
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hInfo _ _ _ $$ []
        · iframe #
        (try wp_auto)
        iapply HΦ; itrivial
    · icases Hcvx with (%Hcn' | ⟨%y, #Hy⟩)
      · exact absurd Hcn' Hcn
      (try rw [decide_eq_false Hcn])
      (try wp_auto)
      wp_apply (hIVC cv v DFrac.discard DFrac.discard y x) $$ [$Hy $Hx] as %b ⟨-, -⟩
      (try wp_auto)
      cases b <;> (try wp_auto)
      · -- not a valid change: unlock and return
        wp_apply (sync.RWMutex.wp_Unlock_guard (globalAddr enableMapMu) capMapP) $$ [$Hsync $Hlk Hm Hcv]
        · (try inext); iunfold capMapP
          iexists m, cv
          iframe Hm Hcv
          isplitl []
          · iexact Hc
          iright; iexists y; iexact Hy
        (try wp_auto)
        iapply HΦ; itrivial
      · (try wp_auto)
        -- `curVersion = v; enabledMap = capabilityMaps[curVersion.String()]`
        wp_apply (hVS v DFrac.discard x) $$ [$Hsp $Hx] as -
        (try wp_auto)
        wp_apply (wp_map_lookup1 (K := GoString) (V := Loc) go.string
          (go.GoType.MapType Capability.ty go.bool) cm cmm (semver.render x) DFrac.discard) $$ [$Hcmm] as -
        (try wp_auto)
        ihave #Hnm : iprop(⌜(cmm !! semver.render x).getD (zero_val Loc) = map.nil⌝ ∨
            ∃ mm : GMap GoString Bool, ((cmm !! semver.render x).getD (zero_val Loc)) ↦$□ mm) $$ []
        · rcases hk : cmm !! semver.render x with _ | w
          · ileft; ipureintro; rfl
          · iright
            try simp only [Option.getD_some]
            iunfold capMapsAcc at Hacc
            ihave Hw := Hacc $$ %(semver.render x) %w %hk
            iexact Hw
        wp_apply (sync.RWMutex.wp_Unlock_guard (globalAddr enableMapMu) capMapP) $$ [$Hsync $Hlk Hm Hcv]
        · (try inext); iunfold capMapP
          iexists _, v
          iframe Hm Hcv
          isplitl []
          · iexact Hnm
          iright; iexists x; iexact Hx
        (try wp_auto)
        -- `if lg != nil { lg.Info(...) }`
        icases Hlg with (%Hln | #Hlgok)
        · subst Hln
          (try wp_auto)
          iapply HΦ; itrivial
        · ihave %Hlgnn := zapLoggerOk_ne_null $$ Hlgok
          (try rw [decide_eq_false Hlgnn])
          (try wp_auto)
          wp_apply (hVS v DFrac.discard x) $$ [$Hsp $Hx] as -
          (try wp_auto)
          wp_apply hVC as %cs -
          (try wp_auto)
          wp_apply hZS as %f -
          (try wp_auto)
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl ⟨-, -⟩
          (try wp_auto)
          wp_apply hInfo _ _ _ $$ []
          · iframe #
          (try wp_auto)
          iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
