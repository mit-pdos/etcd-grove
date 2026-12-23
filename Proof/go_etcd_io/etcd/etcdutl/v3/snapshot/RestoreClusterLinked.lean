/- Restore calls NewClusterFromURLsMap without cluster options. Retain
the logger and the fields needed to install the one replacement member. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterNone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterFromURLsMap

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver.api

set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem wp_NewClusterFromURLsMap
    (hOpts : membership.newClusterOpts.specNone (GF := GF) (hG := hG))
    (hNM : membership.NewMember.spec (GF := GF) (hG := hG))
    (hGen : membership.RaftCluster.genID.spec (GF := GF) (hG := hG))
    (lg : Loc) (token name : GoString) (mp : Loc)
    (m : GMap GoString GoSlice) (urls : GoString → List _root_.Perennial.net.url.URL)
    (hsingle : m.domList = [name]) (hfips : crypto.fips140.GodebugFips140Off)
    (hplain : ∀ u ∈ urls name, http.urlRootPlain u)
    (hnz : (membership.memberOfURLs name (urls name) token).id ≠ W64 0)
    (hlen : (urls name).length ≤ 2 ^ 62)
    (hbytes : (((urls name).map membership.urlStrOf).map List.length).sum < 2 ^ 61) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       zapLoggerOk lg ∗ mp ↦$□ m ∗ ([∗map] k ↦ sl ∈ m, sl ↦*□ urls k) }}
      (App (App (App (App (Val (@! membership.NewClusterFromURLsMap))
        (Val #lg)) (Val #token)) (Val #mp)) (Val #slice.nil))
    {{ (c : Loc), RET (PairV #c #GoInterface.nil); ⌜c ≠ null⌝ ∗
       ∃ ms : GMap w64 Loc, membership.rcBeAddr c ↦ GoInterface.nil ∗
         membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
         membership.memAt c 1 ms (membership.memOfList [membership.memberOfURLs name (urls name) token]) ∗
         membership.rcLgAddr c ↦□ lg ∗
         membership.rcCidAddr c ↦□ membership.clusterIdOf [(membership.memberOfURLs name (urls name) token).id] ∗
         membership.rcLocalIDAddr c ↦□ W64 0 }} := by
  let Q : Loc → IProp GF := fun c => iprop(membership.rcLgAddr c ↦ lg ∗
    membership.rcLocalIDAddr c ↦ W64 0 ∗ membership.rcBeAddr c ↦ GoInterface.nil)
  have hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      zapLoggerOk lg }}
      (App (App (Val (@! membership.NewCluster)) (Val #lg)) (Val #slice.nil))
      {{ (c : Loc), RET #c; ⌜c ≠ null⌝ ∗ Q c ∗
        membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
        membership.memAt c 1 ∅ ∅ ∗ membership.rcCidAddr c ↦ (W64 0 : w64) }} := by
    iintro %Φ ⟨#Hpkg, #Hlg⟩ HΦ
    wp_apply membership.NewCluster.wp_proofNoneFields hOpts lg slice.nil
      $$ [] as %c ⟨%hn, %rp, %dp, Hclg, Hlid, Hcid, Hbe, Hmu, -, Hmem, -⟩
    · iframe #
      iapply ownSlice_nil
    iapply HΦ
    unfold Q
    iframe
    ipureintro; exact hn
  have hkey : ∀ k, (m.lookup k).isSome → k = name := by
    intro k hk
    have := (GMap.mem_dom_list m k).2 hk
    simpa [hsingle] using this
  have hsz : GMap.size m ≤ 2 ^ 58 := by
    rw [GMap.size_eq_dom_list_length, hsingle]
    simp
  have hnz' : W64 0 ∉ m.domList.map (fun k => (membership.memberOfURLs k (urls k) token).id) := by
    rw [hsingle, List.map_cons, List.map_nil, List.mem_singleton]
    exact Ne.symm hnz
  iintro %Φ ⟨#Hpkg, #Hlg, #Hm, #Hurls⟩ HΦ
  iapply wp_fupd
  wp_apply membership.NewClusterFromURLsMap.wp_proofCore hNM hGen
    lg token mp m urls slice.nil (zapLoggerOk lg) Q hNew
    hfips (fun k hk => by rw [hkey k hk]; exact hplain)
    (by simp [hsingle]) hnz' hsz
    (fun k hk => by rw [hkey k hk]; exact hlen) (fun k hk => by rw [hkey k hk]; exact hbytes)
    $$ [$Hpkg $Hlg $Hm $Hurls] as %c ⟨%hn, HQ, %ms, %ids, %hids, Hmu, Hmem, Hcid⟩
  let mm := membership.memberOfURLs name (urls name) token
  rw [hsingle, List.map_cons, List.map_nil] at hids
  have hp : ids.Perm [mm.id] :=
    (List.perm_ext_iff_of_nodup hids.1 (by simp)).2
      (fun k => (hids.2.1 k).trans (membership.memOfList_isSome [mm] (by simp) k))
  have : ids = [mm.id] := List.perm_singleton.mp hp
  subst ids
  unfold Q
  icases HQ with ⟨Hclg, Hlid, Hbe⟩
  ipersist Hclg
  ipersist Hlid
  ipersist Hcid
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; exact hn
  iexists ms
  rw [hsingle, List.map_cons, List.map_nil]
  iframe Hbe Hmu Hmem Hclg Hcid Hlid

end Perennial.EtcdGrove.restore
