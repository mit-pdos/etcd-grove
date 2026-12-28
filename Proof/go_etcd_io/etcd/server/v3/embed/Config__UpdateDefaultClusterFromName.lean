/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__UpdateDefaultClusterFromName.lean`: neither advertised URL is replaced. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__UpdateDefaultClusterFromName
public import Spec.net.url.URL__Hostname
public import Spec.net.url.URL__Port
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__defaultPeerHost
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__defaultClientHost
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__InitialClusterFromName
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.UpdateDefaultClusterFromName.wp_proof
    (hHostname : _root_.Perennial.net.url.URL.Hostname.spec (GF := GF) (hG := hG))
    (hPort : _root_.Perennial.net.url.URL.Port.spec (GF := GF) (hG := hG))
    (hPeerHost : embed.Config.defaultPeerHost.spec (GF := GF) (hG := hG))
    (hClientHost : embed.Config.defaultClientHost.spec (GF := GF) (hG := hG))
    (hInitial : embed.Config.InitialClusterFromName.spec (GF := GF) (hG := hG)) :
    embed.Config.UpdateDefaultClusterFromName.spec (GF := GF) (hG := hG) := by
  intro p dqu c dflt lp lc ap ac h1 h2 hpl h3 h4
  wp_start as ⟨#Hv, Hc, Hlp, Hlc, Hap, Hac⟩
  ihave ⟨⟨%dh, #Hdh⟩, %st, #Hst⟩ := embed.varsInit_host $$ Hv
  wp_auto
  have hpl1 : ∀ u ∈ ap, http.urlRootPlain u := fun u hu => hpl u (by simp [hu])
  have hpl2 : ∀ u ∈ ac, http.urlRootPlain u := fun u hu => hpl u (by simp [hu])
  by_cases hd : dh = go!"" ∨ st ≠ interface.nil
  · by_cases hd1 : dh = go!""
    · rw [decide_eq_true hd1]
      wp_auto
      wp_join iprop("Hc" ∷ p ↦ embed.defaultedCluster c dflt ap ∗ "Hap" ∷ c.AdvertisePeerUrls' ↦*{dqu} ap ∗
          "cfg" ∷ cfg_ptr ↦ p) with [Hc Hap cfg defaultInitialCluster] as ⟨Hc, Hap, cfg⟩
      · rw [show embed.defaultedCluster c dflt ap = c by unfold embed.defaultedCluster; rw [if_neg (fun h => h.1 (by assumption))]]
        iframe
      · by_cases hi : c.InitialCluster' = dflt
        · rw [decide_eq_true hi]
          wp_auto
          wp_apply hInitial p (DFrac.own 1) dqu c ap c.Name' hpl1 $$ [Hc Hap] as ⟨Hc, Hap⟩
          · iframe
          rw [show embed.defaultedCluster c dflt ap = { c with InitialCluster' := types.clusterStr (ap.map fun u =>
              (if c.Name' = go!"" then go!"default" else c.Name', embed.urlStr u)) } by
            unfold embed.defaultedCluster; rw [if_pos ⟨by assumption, hi⟩]]
          wp_join_done
        · rw [decide_eq_false hi]
          wp_auto
          rw [show embed.defaultedCluster c dflt ap = c by unfold embed.defaultedCluster; rw [if_neg (fun h => hi h.2)]]
          wp_join_done
      iapply HΦ
      iframe
    · rw [decide_eq_false hd1]
      obtain ⟨i, rfl⟩ : ∃ i, st = interface.ok i := by
        cases st with
        | nil => exact absurd rfl (hd.resolve_left hd1)
        | ok i => exact ⟨i, rfl⟩
      wp_auto
      wp_join iprop("Hc" ∷ p ↦ embed.defaultedCluster c dflt ap ∗ "Hap" ∷ c.AdvertisePeerUrls' ↦*{dqu} ap ∗
          "cfg" ∷ cfg_ptr ↦ p) with [Hc Hap cfg defaultInitialCluster] as ⟨Hc, Hap, cfg⟩
      · rw [show embed.defaultedCluster c dflt ap = c by unfold embed.defaultedCluster; rw [if_neg (fun h => h.1 (by assumption))]]
        iframe
      · by_cases hi : c.InitialCluster' = dflt
        · rw [decide_eq_true hi]
          wp_auto
          wp_apply hInitial p (DFrac.own 1) dqu c ap c.Name' hpl1 $$ [Hc Hap] as ⟨Hc, Hap⟩
          · iframe
          rw [show embed.defaultedCluster c dflt ap = { c with InitialCluster' := types.clusterStr (ap.map fun u =>
              (if c.Name' = go!"" then go!"default" else c.Name', embed.urlStr u)) } by
            unfold embed.defaultedCluster; rw [if_pos ⟨by assumption, hi⟩]]
          wp_join_done
        · rw [decide_eq_false hi]
          wp_auto
          rw [show embed.defaultedCluster c dflt ap = c by unfold embed.defaultedCluster; rw [if_neg (fun h => hi h.2)]]
          wp_join_done
      iapply HΦ
      iframe
  · obtain ⟨hd1, hd2⟩ := not_or.1 hd
    have hd2 : st = interface.nil := Classical.not_not.1 hd2
    subst hd2
    rw [decide_eq_false hd1]
    wp_auto
    ihave %Hlpl := ownSlice_len _ _ _ $$ Hlp
    ihave %Hlcl := ownSlice_len _ _ _ $$ Hlc
    obtain ⟨u, lp, rfl⟩ := List.exists_cons_of_ne_nil h1
    obtain ⟨v, lc, rfl⟩ := List.exists_cons_of_ne_nil h2
    have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z c.ListenPeerUrls'.len := by
      simp only [List.length_cons] at Hlpl; word
    have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z c.ListenClientUrls'.len := by
      simp only [List.length_cons] at Hlcl; word
    rw [ite_eq_left hb1]
    ihave ⟨Hu, Hlp⟩ := (ownSlice_elem_acc (sint.Z (W64 0)) u c.ListenPeerUrls' dqu (u :: lp) (by decide) (by rfl)) $$ Hlp
    wp_apply hHostname _ dqu u $$ [Hu] as Hu
    · iframe #; iframe
    rw [ite_eq_left hb1]
    wp_apply hPort _ dqu u $$ [Hu] as Hu
    · iframe #; iframe
    ihave Hlp := Hlp $$ Hu
    rw [show (u :: lp).set (sint.nat (W64 0)) u = u :: lp from rfl]
    wp_apply hPeerHost p (DFrac.own 1) dqu c ap hpl1 $$ [Hc Hap] as ⟨Hc, Hap⟩
    · iframe #; iframe
    rw [decide_eq_false h3]
    wp_auto
    wp_join iprop("Hc" ∷ p ↦ embed.defaultedCluster c dflt ap ∗ "Hap" ∷ c.AdvertisePeerUrls' ↦*{dqu} ap ∗
        "cfg" ∷ cfg_ptr ↦ p) with [Hc Hap cfg defaultInitialCluster] as ⟨Hc, Hap, cfg⟩
    · rw [show embed.defaultedCluster c dflt ap = c by unfold embed.defaultedCluster; rw [if_neg (fun h => h.1 (by assumption))]]
      iframe
    · by_cases hi : c.InitialCluster' = dflt
      · rw [decide_eq_true hi]
        wp_auto
        wp_apply hInitial p (DFrac.own 1) dqu c ap c.Name' hpl1 $$ [Hc Hap] as ⟨Hc, Hap⟩
        · iframe
        rw [show embed.defaultedCluster c dflt ap = { c with InitialCluster' := types.clusterStr (ap.map fun u =>
            (if c.Name' = go!"" then go!"default" else c.Name', embed.urlStr u)) } by
          unfold embed.defaultedCluster; rw [if_pos ⟨by assumption, hi⟩]]
        wp_join_done
      · rw [decide_eq_false hi]
        wp_auto
        rw [show embed.defaultedCluster c dflt ap = c by unfold embed.defaultedCluster; rw [if_neg (fun h => hi h.2)]]
        wp_join_done
    generalize hc2 : embed.defaultedCluster c dflt ap = c2
    have hL : c2.ListenClientUrls' = c.ListenClientUrls' := by rw [← hc2]; rfl
    have hA : c2.AdvertiseClientUrls' = c.AdvertiseClientUrls' := by rw [← hc2]; rfl
    clear hc2
    rw [ite_eq_left hb2]
    ihave ⟨Hu, Hlc⟩ := (ownSlice_elem_acc (sint.Z (W64 0)) v c.ListenClientUrls' dqu (v :: lc) (by decide) (by rfl)) $$ Hlc
    wp_apply hHostname _ dqu v $$ [Hu] as Hu
    · iframe #; iframe
    rw [hL, ite_eq_left hb2]
    wp_apply hPort _ dqu v $$ [Hu] as Hu
    · iframe #; iframe
    ihave Hlc := Hlc $$ Hu
    rw [show (v :: lc).set (sint.nat (W64 0)) v = v :: lc from rfl]
    wp_apply hClientHost p (DFrac.own 1) dqu c2 ac hpl2 $$ [Hc Hac] as ⟨Hc, Hac⟩
    · rw [hA]; iframe #; iframe
    rw [decide_eq_false h4, hA]
    wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
