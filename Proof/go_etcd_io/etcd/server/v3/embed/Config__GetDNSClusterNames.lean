/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__GetDNSClusterNames.lean`: the two lookups by `srv.GetCluster`, called
through the package variable `getCluster` (`embed.getClusterInit`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__GetDNSClusterNames
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertisePeerURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__GetLogger
public import Spec.go_etcd_io.etcd.client.pkg.v3.srv.GetCluster
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.errors.Join
public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_AdvertisePeerUrls
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_Name
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_DNSCluster
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_DNSClusterServiceName

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

set_option hygiene false in
/-- One log line: its seven fields and `Info`. -/
local macro "dns_log" : tactic => `(tactic| (
  wp_apply wp_ZString as %f1 -
  wp_apply wp_ZString as %f2 -
  wp_apply wp_ZString as %f3 -
  wp_apply wp_ZString as %f4 -
  wp_apply (wp_Adv p dq dqu c us Hplain) $$ [$Hc $Hus] as %al ⟨Hc, Hus, -⟩
  wp_apply wp_ZStrings as %f5 -
  wp_apply wp_ZStrings as %f6 -
  wp_apply wp_ZError as %f7 -
  wp_apply (wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4, f5, f6, f7])
  isplitr
  · ipureintro; rfl
  iintro %fa -
  wp_apply (wp_Info c.logger') $$ [$Hlg]))

set_option maxHeartbeats 1600000 in
theorem embed.Config.GetDNSClusterNames.wp_proof
    (wp_GetLogger : embed.Config.GetLogger.spec (GF := GF) (hG := hG))
    (wp_GetCluster : srv.GetCluster.spec (GF := GF) (hG := hG))
    (wp_Adv : embed.Config.getAdvertisePeerURLs.spec (GF := GF) (hG := hG))
    (wp_ZString : zap.String.spec (GF := GF) (hG := hG))
    (wp_ZStrings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Join : errors.Join.spec (GF := GF) (hG := hG)) :
    embed.Config.GetDNSClusterNames.spec (GF := GF) (hG := hG) := by
  intro p dq dqu c us P Hplain
  have Hshown : ∀ u ∈ us, srv.urlShown u := by
    intro u hu
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := Hplain u hu
    exact ⟨by rw [h1]; decide, h2, h3, h9, h4⟩
  wp_start as ⟨Hc, Hus, Hmu, #Hlg⟩
  ihave #Hgc := go_etcd_io.etcd.server.v3.embed.getClusterInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.server.v3.embed.getClusterInit at Hgc
  wp_auto
  wp_bind (if _ then _ else _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = execute_val⌝ ∗ p ↦{dq} c ∗ ∃ sfx : GoString, serviceNameSuffix_ptr ↦ sfx))
    $$ [Hc serviceNameSuffix]
  · wp_if_destruct
    · wp_auto
      iframe Hc
      isplitr
      · ipureintro; rfl
      iexists _; iexact serviceNameSuffix
    · wp_auto
      iframe Hc
      isplitr
      · ipureintro; rfl
      iexists _; iexact serviceNameSuffix
  iintro %v ⟨%hv, Hc, %sfx, serviceNameSuffix⟩
  subst hv
  wp_auto
  wp_apply (wp_GetLogger p dq c P) $$ [$Hc $Hmu] as ⟨Hc, Hmu⟩
  wp_apply (wp_GetCluster _ _ _ _ _ us dqu Hshown) $$ [$Hus] as %sl1 %e1 ⟨Hus, H1⟩
  trace_state
  sorry

end proof

end EtcdGrove
end Perennial
