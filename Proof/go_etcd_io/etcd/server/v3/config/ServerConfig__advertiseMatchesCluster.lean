/-
Proof of `config.ServerConfig.advertiseMatchesCluster.spec` (m1-adv, 2026-12-11): the configuration's own entry
looked up, the advertised URLs' strings (`StringSlice`), `urls.Sort()` (one element: nothing stored), `sort.Strings`
(one string: unchanged), `context.WithTimeout(context.TODO(), 30s)` with its `cancel` deferred, the entry's strings,
and `netutil.URLStringsEqual` of the two equal lists (true: `return nil`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__advertiseMatchesCluster
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlice
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__Sort
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.URLStringsEqual
public import Spec.context.TODO
public import Spec.context.WithTimeoutTodo
public import Perennial.Spec.sort.Strings

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.config.Assumptions]

theorem config.ServerConfig.advertiseMatchesCluster.wp_proofNil
    (hSS : types.URLs.StringSlice.specP (GF := GF) (hG := hG))
    (hSort : types.URLs.Sort.spec (GF := GF) (hG := hG))
    (hStrings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (hTODO : context.TODO.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutTodo.spec (GF := GF) (hG := hG))
    (hEq : netutil.URLStringsEqual.spec (GF := GF) (hG := hG)) :
  ∀ (p : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) (peer : List _root_.Perennial.net.url.URL),
  (m.lookup cfg.Name').isSome → config.advOk peer (urls cfg.Name') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Name" p ↦□ cfg.Name' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"InitialPeerURLsMap" p ↦□ cfg.InitialPeerURLsMap' ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"PeerURLs" p ↦□ cfg.PeerURLs' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"Logger" p ↦□ cfg.Logger' ∗ structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DiscoveryCfg" p ↦□ cfg.DiscoveryCfg' ∗
      cfg.InitialPeerURLsMap' ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) ∗ cfg.PeerURLs' ↦*□ peer ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty @!! go!"advertiseMatchesCluster")) (Val #()))
  {{ RET #GoInterface.nil; True }} := by
  intro p cfg m urls peer Hin Hadv
  obtain ⟨Hpe, Hlen, Hpl⟩ := Hadv
  wp_start as ⟨#Hname, #Hmapf, #Hpeerf, #Hlgf, #Hdisc, #Hm, #Hsls, #Hpeer, #Hlg⟩
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hsortp : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hnetp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply (wp_map_lookup1 (K := GoString) (V := GoSlice) _ _ cfg.InitialPeerURLsMap' m cfg.Name'
    DFrac.discard) $$ [Hm] as -
  · iframe #
  try wp_auto
  obtain ⟨sl, hsl⟩ : ∃ sl, m !! cfg.Name' = some sl := Option.isSome_iff_exists.1 Hin
  rw [hsl]
  simp only [Option.getD_some]
  ihave #Hsl := BigSepM.bigSepM_lookup (Φ := fun k (sl : GoSlice) =>
    iprop(sl ↦*□ urls k)) hsl $$ Hsls
  have Hplain : ∀ u ∈ peer, http.urlRootPlain u := fun u hu => (Hpl u hu).1
  -- `c.PeerURLs.StringSlice()`
  (try wp_auto)
  wp_apply (hSS cfg.PeerURLs' peer Hplain) $$ [] as %ap ⟨Hap, %Hapnn⟩
  · iframe #
  try wp_auto
  have Hlen' : (urls cfg.Name').length ≤ 1 := Hpe ▸ Hlen
  -- `urls.Sort()`: one element at most, nothing stored
  wp_apply (hSort urls_ptr (DFrac.own 1) sl DFrac.discard (urls cfg.Name') Hlen') $$ [urls] as ⟨urls, -⟩
  · iframe #; iframe urls
  try wp_auto
  -- `sort.Strings(apurls)`: one string at most, unchanged
  wp_apply (hStrings ap (peer.map fun u => go!"http://" ++ u.Host')) $$ [Hap] as %xs' ⟨Hap, %Hperm, -⟩
  · iframe #; iframe Hap; ipureintro; simp only [List.length_map]; omega
  have hxs' : xs' = peer.map fun u => go!"http://" ++ u.Host' := by
    have hl : (peer.map fun u => go!"http://" ++ u.Host').length ≤ 1 := by simpa using Hlen
    generalize (peer.map fun u => go!"http://" ++ u.Host') = L at Hperm hl
    match L, hl with
    | [], _ => exact List.Perm.nil_eq Hperm |>.symm
    | [a], _ => exact (List.perm_singleton.1 Hperm.symm)
  subst hxs'
  try wp_auto
  -- `context.WithTimeout(context.TODO(), 30*time.Second)`
  wp_apply hTODO
  try wp_auto
  wp_apply (hWT _) as %ctx' %cd %cancel ⟨#Hcancel, -, -⟩
  try wp_auto
  -- `urls.StringSlice()`: the same strings (the entry is the advertised list)
  have Hplain' : ∀ u ∈ urls cfg.Name', http.urlRootPlain u := Hpe ▸ Hplain
  (try wp_auto)
  wp_apply (hSS sl (urls cfg.Name') Hplain') $$ [] as %us ⟨Hus, -⟩
  · iframe #
  rw [← Hpe]
  try wp_auto
  -- `netutil.URLStringsEqual(ctx, c.Logger, apurls, urls.StringSlice())`: equal lists, `true`
  have Hss : ∀ s ∈ peer.map (fun u => go!"http://" ++ u.Host'), types.plainPeerURL s := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
    refine ⟨?_, ?_⟩
    · exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)
    · show http.urlHostOk _
      have : (go!"http://" ++ u.Host').drop 7 = u.Host' := by simp
      rw [this]; exact netutil.ipv4HostPort_urlHostOk (Hpl u hu).2
  have Hip : ∀ s ∈ peer.map (fun u => go!"http://" ++ u.Host'), netutil.ipv4HostPort (s.drop 7) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
    have : (go!"http://" ++ u.Host').drop 7 = u.Host' := by simp
    rw [this]; exact (Hpl u hu).2
  wp_apply (hEq _ _ ap us (DFrac.own 1) (DFrac.own 1) _ (by simpa using Hlen) Hss Hip) $$ [Hap Hus] as ⟨-, -⟩
  · iframe #; iframe
  try wp_auto
  -- `return nil`, then the deferred `cancel()`
  wp_apply Hcancel
  try wp_auto
  iapply HΦ
  itrivial

theorem config.ServerConfig.advertiseMatchesCluster.wp_proof
    (hSS : types.URLs.StringSlice.specP (GF := GF) (hG := hG))
    (hSort : types.URLs.Sort.spec (GF := GF) (hG := hG))
    (hStrings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (hTODO : context.TODO.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutTodo.spec (GF := GF) (hG := hG))
    (hEq : netutil.URLStringsEqual.spec (GF := GF) (hG := hG)) :
    config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG) := by
  intro p cfg m urls peer Hin Hadv
  iintro %Φ H HΦ
  wp_apply (config.ServerConfig.advertiseMatchesCluster.wp_proofNil
    hSS hSort hStrings hTODO hWT hEq p cfg m urls peer Hin Hadv) $$ H
  iapply HΦ
  itrivial

/-- `wp_proof` with `errOrNil Er` of the error, which is `nil`. -/
theorem config.ServerConfig.advertiseMatchesCluster.wp_proofErr (Er : GoInterface → IProp GF)
    (hSS : types.URLs.StringSlice.specP (GF := GF) (hG := hG))
    (hSort : types.URLs.Sort.spec (GF := GF) (hG := hG))
    (hStrings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (hTODO : context.TODO.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutTodo.spec (GF := GF) (hG := hG))
    (hEq : netutil.URLStringsEqual.spec (GF := GF) (hG := hG)) :
    config.ServerConfig.advertiseMatchesCluster.specErr Er (GF := GF) (hG := hG) := by
  intro p cfg m urls peer Hin Hadv
  iintro %Φ H HΦ
  wp_apply (config.ServerConfig.advertiseMatchesCluster.wp_proofNil
    hSS hSort hStrings hTODO hWT hEq p cfg m urls peer Hin Hadv) $$ H
  iapply HΦ
  iapply errOrNil_nil

end proof

end EtcdGrove
end Perennial
