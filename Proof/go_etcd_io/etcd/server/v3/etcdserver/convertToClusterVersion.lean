/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/convertToClusterVersion.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.convertToClusterVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Spec.github_com.Masterminds.semver.v3.NewVersion
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- `semver.New(ver.Major(), ver.Minor(), 0, "", "")` of the parsed `x`, returned. -/
local macro "conv_tail" : tactic => `(tactic| (
  wp_apply (hMaj ver DFrac.discard x) $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply (hMin ver DFrac.discard x) $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply (hNew x.major' x.minor' (W64 0) go!"" go!"") $$ [] as %w ⟨-, %orig, #Hw⟩
  (try wp_auto)
  iapply HΦ
  ileft
  isplitr
  · ipureintro; rfl
  iexists x.major', x.minor', orig
  iframe Hw
  ipureintro))

theorem convertToClusterVersion.wp_proof
    (hNV : semver.NewVersion.spec (GF := GF) (hG := hG))
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG)) :
    convertToClusterVersion.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start as -
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HEv, -⟩
  ihave #NWF := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrWrongDowngradeVersionFormat)
    (m := go!"etcdserver: wrong downgrade target version format")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HEv
  ihave #LWF := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NWF
  ihave ⟨%eWF, #HeWF, #HaWF⟩ := errVarLeaf_get _ $$ LWF
  wp_auto
  wp_apply (hNV v) $$ [$Hsp] as %ver %err H1
  (try wp_auto)
  icases H1 with (⟨%hh, %x, #Hx, %hp⟩ | %hh)
  · obtain ⟨-, rfl⟩ := hh
    (try wp_auto)
    conv_tail
    unfold version.dgVersion; rw [hp]; rfl
  obtain ⟨hp0, hne⟩ := hh
  cases err with
  | nil => exact (hne rfl).elim
  | ok e =>
  (try wp_auto)
  wp_apply (hNV (v ++ go!".0")) $$ [$Hsp] as %ver %err H1
  (try wp_auto)
  icases H1 with (⟨%hh, %x, #Hx, %hp⟩ | %hh)
  · obtain ⟨-, rfl⟩ := hh
    (try wp_auto)
    conv_tail
    unfold version.dgVersion; rw [hp0, hp]; rfl
  obtain ⟨hp, hne'⟩ := hh
  cases err with
  | nil => exact (hne' rfl).elim
  | ok e' =>
  (try wp_auto)
  iapply HΦ
  iright
  iframe #
  ipureintro
  exact ⟨rfl, nofun, by unfold version.dgVersion; rw [hp0, hp]; rfl⟩

end proof

end EtcdGrove
end Perennial
