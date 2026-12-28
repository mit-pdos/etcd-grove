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
  wp_apply (wp_Adv p dq dqu c us Hplain) $$ [Hc Hus] as %al ⟨Hc, Hus, -⟩
  · iframe Hc Hus
    try iPkgInit
  wp_apply wp_ZStrings as %f5 -
  wp_apply wp_ZStrings as %f6 -
  wp_apply wp_ZError as %f7 -
  wp_apply (wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4, f5, f6, f7])
  isplitr
  · ipureintro; rfl
  iintro %fa -
  try wp_auto
  wp_apply (wp_Info c.logger') $$ []
  · iframe Hlg
    try iPkgInit
  try wp_auto))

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
  have he : stringToGoString "" = [] := by simp [stringToGoString]
  have Hshown : ∀ u ∈ us, srv.urlShown u := by
    intro u hu
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := Hplain u hu
    exact ⟨by rw [h1]; decide, h2.trans he, h3, h9, h4.trans he⟩
  wp_start as ⟨Hc, Hus, Hmu, #Hlg⟩
  ihave #Hgc := go_etcd_io.etcd.server.v3.embed.getClusterInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.server.v3.embed.getClusterInit at Hgc
  wp_auto
  wp_join iprop(∃ sfx : GoString, p ↦{dq} c ∗ cfg_ptr ↦ p ∗ serviceNameSuffix_ptr ↦ sfx)
    with [Hc cfg serviceNameSuffix] as ⟨%sfx, Hc, cfg, serviceNameSuffix⟩
  try wp_auto
  wp_apply (wp_GetLogger p dq c P) $$ [Hc Hmu] as ⟨Hc, Hmu⟩
  · iframe Hc Hmu
    try iPkgInit
  try wp_auto
  wp_apply (wp_GetCluster _ _ _ _ _ us dqu Hshown) $$ [Hus] as %sl1 %e1 ⟨Hus, H1⟩
  · iframe Hus
    try iPkgInit
  try wp_auto
  wp_join iprop(∃ (slA : GoSlice) (ssA : List GoString), clusterStrs_ptr ↦ slA ∗ slA ↦* ssA ∗
      ownSliceCap GoString slA (DFrac.own 1) ∗ cerr_ptr ↦ e1 ∗ ⌜∀ s ∈ ssA, srv.clusterEntry go!"https" c.Name' s⌝)
    at next with [H1 clusterStrs cerr] as ⟨%slA, %ssA, clusterStrs, HsA, HcA, cerr, %hA⟩
  · cases e1 with
    | nil =>
      icases H1 with (⟨-, %ss, Hss, Hcap, %hss⟩ | ⟨-, H⟩)
      · try wp_auto
        isplitr
        · ipureintro; rfl
        iexists sl1, ss
        iframe
        ipureintro; exact hss
      · iunfold errReadable at H
        icases H with %hf
        exact hf.elim
    | ok x1 =>
      try wp_auto
      wp_apply wp_slice_make2 (V := GoString) as %out ⟨Hout, Hcap⟩
      · ipureintro; decide
      try wp_auto
      isplitr
      · ipureintro; rfl
      iexists out, _
      iframe
      ipureintro
      intro s hs
      exact absurd hs (by simp)
  try wp_auto
  dns_log
  wp_apply (wp_GetCluster _ _ _ _ _ us dqu Hshown) $$ [Hus] as %sl2 %e2 ⟨Hus, H2⟩
  · iframe Hus
    try iPkgInit
  try wp_auto
  wp_join iprop(∃ (slB : GoSlice) (ssB : List GoString), clusterStrs_ptr ↦ slB ∗ slB ↦* ssB ∗ httpCerr_ptr ↦ e2 ∗
      ⌜∀ s ∈ ssB, srv.clusterEntry go!"https" c.Name' s ∨ srv.clusterEntry go!"http" c.Name' s⌝)
    at next with [H2 clusterStrs defaultHTTPClusterStrs httpCerr HsA HcA] as ⟨%slB, %ssB, clusterStrs, HsB, httpCerr, %hB⟩
  · cases e2 with
    | nil =>
      icases H2 with (⟨-, %ss, Hss, Hcap, %hss⟩ | ⟨-, H⟩)
      · try wp_auto
        wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [$HsA $HcA $Hss] as %slB ⟨HsB, -, -⟩
        try wp_auto
        isplitr
        · ipureintro; rfl
        iexists slB, _
        iframe
        ipureintro
        intro s hs
        rcases List.mem_append.1 hs with h | h
        · exact Or.inl (hA s h)
        · exact Or.inr (hss s h)
      · iunfold errReadable at H
        icases H with %hf
        exact hf.elim
    | ok x2 =>
      try wp_auto
      isplitr
      · ipureintro; rfl
      iexists slA, ssA
      iframe
      ipureintro
      exact fun s h => Or.inl (hA s h)
  try wp_auto
  dns_log
  wp_apply (wp_slice_literal (V := GoInterface) [e1, e2])
  isplitr
  · ipureintro; rfl
  iintro %ea ⟨Hea, -⟩
  try wp_auto
  wp_apply wp_Join $$ [$Hea] as %e -
  try wp_auto
  iapply HΦ
  iframe
  ipureintro
  exact hB

end proof

end EtcdGrove
end Perennial
