/-
**`bootstrap`'s contract at every member of a cluster started in one process** (#34, 2026-12-28), from `bootstrap.spec` (proved,
the server's `Link`): `bootPremisesF_of_spec`, what `StartMembers` takes for each member (`memberPre`'s `bootPremiseF`). Until
this date every closed theorem over such a cluster assumed it (`k8s_robust_single_process`'s `Hprem₁`/`Hprem₂`).

* Go's values at the members' URLs (the peers, the contexts, the directory, the ids) are the deployment's
  (`etcd_dist.BootGoD.of_wf`), the cluster being a well-formed deployment (`clusterD_wf`) when its peers' ids are as
  `ClusterBoot` says: `etcd_dist.BootCore`'s facts are of the peers, a permutation of the ids (`clusterD_perm`).
* The other members' peer addresses, which `bootstrap` asks for `/members`, are registered with the raft protocol before any
  member starts (`netHttpOk`, `allocNW`'s): `bootNetOk_of_netHttpOk`.

A defs module: it takes `bootstrap.spec` as a hypothesis and imports no proof. Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ClusterBootDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.BootBridge
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.BootGoD
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNetHttp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section pure
variable [GooseExts]

theorem clusterD_gms (ms : List GMember) (token : GoString) : gmsD (clusterD ms token) = ms := by
  unfold gmsD clusterD
  rw [List.map_map]
  exact (List.map_congr_left (fun m _ => by cases m; rfl)).trans (List.map_id ms)

/-- **The peers Go computes are a permutation of the members' ids**, when the names are distinct (no fact of the ids:
`BootGoD.distPs_perm` takes a well-formed deployment's). -/
theorem clusterD_perm (ms : List GMember) (token : GoString) (hnd : (ms.map (·.Name')).Nodup) :
    (distPs (clusterD ms token)).Perm (clusterD ms token).ids := by
  have hU := BootGoD.distURLs_initOf (clusterD ms token)
  obtain ⟨hU1, hU2⟩ := hU
  rw [clusterD_gms] at hU1 hU2
  have hdom : (distURLs (clusterD ms token)).initMap.domList.Perm (ms.map (·.Name')) := by
    refine (List.perm_ext_iff_of_nodup (GMap.nodup_dom_list _) hnd).2 (fun k => ?_)
    rw [GMap.mem_dom_list]
    exact hU2 k
  unfold distPs bootGo.ps bootGo.members
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  rw [List.map_map]
  refine (hdom.map _).trans (List.Perm.of_eq ?_)
  rw [List.map_map]
  unfold Deployment.ids clusterD
  rw [List.map_map]
  refine List.map_congr_left (fun m hm => ?_)
  simp only [Function.comp_apply, bootGo.memberOf]
  have h1 := hU1
  unfold clusterD at h1
  rw [h1, iuOf_mem ms hnd m hm]
  simp only [List.map_cons, List.map_nil, BootGoD.urlStr_httpURL, BootGoD.memberID_one]

/-- **The cluster is a well-formed deployment** (Go's check of one), when its members are (names, addresses) and its ids
are as `ClusterBoot` says. -/
theorem clusterD_wf (ms : List GMember) (token : GoString) (boot : List LogEntry)
    (hne : ms ≠ []) (hlen : ms.length ≤ 1000) (hnd : (ms.map (·.Name')).Nodup)
    (hnm : ∀ m ∈ ms, typed.nameOk m.Name' = true ∧ m.Name'.length ≤ 200)
    (hand : (ms.flatMap (fun m => [m.Peer', m.Client'])).Nodup)
    (haok : ∀ m ∈ ms, Net.addrOk m.Peer' = true ∧ Net.addrOk m.Client' = true)
    (htok : token ≠ [] ∧ token.length ≤ 255) (Hb : ClusterBoot ms token boot) :
    (clusterD ms token).WellFormed := by
  obtain ⟨Hbf, Hraft⟩ := Hb
  have hp := clusterD_perm ms token hnd
  let t : typed.Deployment := ⟨(clusterD ms token).members, token, ⟨.off, 1, 1, false, 0⟩, [], []⟩
  have hids : t.ids = (clusterD ms token).ids := rfl
  have hadd : t.addrs = ms.flatMap (fun m => [m.Peer', m.Client']) := by
    show (clusterD ms token).members.flatMap Member.addrs ++ _ = _
    simp only [t, List.flatten_nil, List.append_nil, clusterD, List.flatMap_map]
    rfl
  have haok' : ∀ a ∈ t.addrs, Net.addrOk a = true := by
    intro a ha
    rw [hadd, List.mem_flatMap] at ha
    obtain ⟨m, hm, ha⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ha
    rcases ha with rfl | rfl
    · exact (haok m hm).1
    · exact (haok m hm).2
  refine ⟨⟨t, ⟨rfl, rfl, ?_, List.Forall₂.nil, rfl⟩, ?_⟩, fun h => absurd rfl h⟩
  · have h : typed.ServerCfg.Encodes ⟨.off, 1, 1, false, 0⟩
        ⟨[], W64 0, W64 1, W64 1, false, W64 0, W64 0, false, W64 0⟩ := by
      unfold typed.ServerCfg.Encodes; decide
    exact h
  unfold typed.Deployment.WellFormed typed.maxMembers typed.maxLen typed.maxNameLen
  refine ⟨?_, ?_, ?_, haok', by rw [hadd]; exact hand, rfl, by simp [t], ?_, ?_, ?_, by simp [t], htok.1, ?_, ?_,
    by simp [t], by simp [t], by simp [t], by simp [t], ?_, ?_, ?_, htok.2, by simp [t], by simp [t]⟩
  · simpa [t, clusterD] using hne
  · simpa [t, clusterD, List.map_map, Function.comp_def] using hnd
  · intro m hm
    simp only [t, clusterD, List.mem_map] at hm
    obtain ⟨g, hg, rfl⟩ := hm
    exact (hnm g hg).1
  · rw [hids]; exact (hp.map _).nodup_iff.1 Hbf.lowNodup
  · rw [hids]; exact fun id h => Hbf.lowNz id (hp.symm.subset h)
  · rw [hids]; exact Hraft
  · show typed.ServerCfg.Supported ⟨.off, 1, 1, false, 0⟩
    decide
  · show typed.Compatible []
    decide
  · simpa [t, clusterD] using hlen
  · intro m hm
    simp only [t, clusterD, List.mem_map] at hm
    obtain ⟨g, hg, rfl⟩ := hm
    exact (hnm g hg).2
  · intro a ha
    have := addrOk_length_le (haok' a ha)
    omega

/-- A name of an ASCII letters-and-digits prefix, `-` and a decimal number is one a deployment takes. -/
theorem memberAt_nameOk (pfx : GoString) (hp : typed.nameOk pfx = true) (pb cb i : w64) :
    typed.nameOk (memberAt pfx pb cb i).Name' = true := by
  unfold typed.nameOk at hp ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hp ⊢
  refine ⟨by simp [memberAt], fun b hb => ?_⟩
  simp only [memberAt, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact hp.2 b hb
  · simp only [List.mem_singleton] at hb; subst hb; decide
  · have := decStr_digits i b hb; omega

/-- **The cluster `Members(pfx, k, pb, cb)` starts is a well-formed deployment** (`clusterD_wf`), its two port ranges
disjoint and below the ephemeral ones. -/
theorem membersOf_wf (pfx : GoString) (k pb cb : Nat) (token : GoString) (boot : List LogEntry)
    (hk1 : 1 ≤ k) (hk : k ≤ 1000) (hpfx : typed.nameOk pfx = true) (hplen : pfx.length ≤ 134)
    (hpb : 1 ≤ pb) (hpc : pb + 1000 ≤ cb) (hcb : cb + 1000 ≤ 32768)
    (htok : token ≠ [] ∧ token.length ≤ 255)
    (Hb : ClusterBoot (membersOf pfx k (W64 (pb : Int)) (W64 (cb : Int))) token boot) :
    (clusterD (membersOf pfx k (W64 (pb : Int)) (W64 (cb : Int))) token).WellFormed := by
  have hport : ∀ b i : Nat, b < 2 ^ 32 → i < 2 ^ 32 →
      (W64 (b : Int) + W64 (i : Int) : w64).toNat = b + i := by
    intro b i hb hi; simp [W64]; omega
  have hinj : ∀ p q : w64, (go!"127.0.0.1:" ++ decStr p : GoString) = go!"127.0.0.1:" ++ decStr q → p.toNat = q.toNat :=
    fun p q h => congrArg BitVec.toNat (decStr_inj (List.append_cancel_left h))
  have hmem : ∀ m ∈ membersOf pfx k (W64 (pb : Int)) (W64 (cb : Int)),
      ∃ i : Nat, i < k ∧ m = memberAt pfx (W64 (pb : Int)) (W64 (cb : Int)) (W64 (i : Int)) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    exact ⟨i, List.mem_range.1 hi, rfl⟩
  refine clusterD_wf _ token boot ?_ ?_ (membersOf_names_nodup _ _ (by omega) _ _) ?_ ?_ ?_ htok Hb
  · intro h
    have := congrArg List.length h
    rw [membersOf_length] at this; simp at this; omega
  · rw [membersOf_length]; exact hk
  · intro m hm
    obtain ⟨i, -, rfl⟩ := hmem m hm
    exact ⟨memberAt_nameOk pfx hpfx _ _ _, memberAt_name_len pfx hplen _ _ _⟩
  · unfold membersOf
    rw [List.flatMap_map]
    refine List.pairwise_flatMap.2 ⟨fun i hi => ?_, ?_⟩
    · show List.Nodup _
      have hi := List.mem_range.1 hi
      simp only [memberAt, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h
      have := hinj _ _ h
      rw [hport _ _ (by omega) (by omega), hport _ _ (by omega) (by omega)] at this
      omega
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro i j hi hj hne
      have hi := List.mem_range.1 hi
      have hj := List.mem_range.1 hj
      intro a ha b hb hab
      subst hab
      simp only [memberAt, List.mem_cons, List.not_mem_nil, _root_.or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h <;>
        · have := hinj _ _ h
          rw [hport _ _ (by omega) (by omega), hport _ _ (by omega) (by omega)] at this
          omega
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := hmem m hm
    exact ⟨addrOk_loopback _ (by rw [hport _ _ (by omega) (by omega)]; omega)
        (by rw [hport _ _ (by omega) (by omega)]; omega),
      addrOk_loopback _ (by rw [hport _ _ (by omega) (by omega)]; omega)
        (by rw [hport _ _ (by omega) (by omega)]; omega)⟩

end pure

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrap`'s contract at every member of the cluster `ms`** (see the file header): the package initialized, the
program's network ready for each member (`netHttpOk`, at the directory of the members and their ids). -/
theorem bootPremisesF_of_spec [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hb : ∀ [MemStorReg GF], _root_.Perennial.EtcdGrove.bootstrap.spec (GF := GF) (hG := hG))
    (hfips : crypto.fips140.GodebugFips140Off)
    (N : Nat) (ms : List GMember) (token : GoString) (boot : List LogEntry) (γn : NetNames GF)
    (Hd : (clusterD ms token).WellFormed)
    (Hbl : BootLog (distPs (clusterD ms token)) (distCtxs (clusterD ms token)) boot)
    (hdir : γn.dir = etcd_putgetN.dirN ms (clusterD ms token).ids) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ □ (∀ lid : w64, netHttpOk γn lid) ⊢
      [∗list] m; id ∈ ms; (clusterD ms token).ids,
        bootPremiseF (GF := GF) iprop(emp) N (distPs (clusterD ms token)) (LogEntry.toEntries boot 0)
          (distCtxs (clusterD ms token)) (etcd_putgetN.dirN ms (clusterD ms token).ids) token m.Name' (urlsN ms m) id := by
  have Hgo := BootGoD.of_wf Hd
  have Hdok : netDirOk (dirD (clusterD ms token)) := dirD_ok Hd
  have hdD : dirD (clusterD ms token) = etcd_putgetN.dirN ms (clusterD ms token).ids := by
    show etcd_putgetN.dirN (gmsD (clusterD ms token)) _ = _
    rw [clusterD_gms]
  iintro ⟨#Hpkg, #Hnet⟩
  iapply BigSepL2.bigSepL2_intro
  isplit
  · ipureintro; simp [Deployment.ids, clusterD]
  imodintro
  iintro %j %m %id %h1 %h2
  have hmz : (m, id) ∈ (gmsD (clusterD ms token)).zip (clusterD ms token).ids := by
    rw [clusterD_gms]
    exact List.mem_iff_getElem?.2 ⟨j, List.getElem?_zip_eq_some.2 ⟨h1, h2⟩⟩
  obtain ⟨Hidr, HU⟩ := Hgo.go m id hmz
  rw [clusterD_gms, hdD] at HU
  iapply (bootPremise_of_spec hb N (distPs (clusterD ms token)) (LogEntry.toEntries boot 0)
    (distCtxs (clusterD ms token)) (etcd_putgetN.dirN ms (clusterD ms token).ids) token m.Name' (urlsN ms m) id
    hfips Hidr (fun U hu => by
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := HU U hu
      exact ⟨g1, g2, g3, g4, g5, ⟨boot, Hbl, rfl⟩, g6, g7, g8⟩))
  isplitr
  · iexact Hpkg
  imodintro
  iintro %cfg %U %hcu
  obtain ⟨hc, hu⟩ := hcu
  obtain ⟨-, -, -, g4, -⟩ := HU U hu
  have htk : cfg.InitialClusterToken' = token := hc.2.2.1
  iapply (bootNetOk_of_netHttpOk γn cfg U (by rw [htk, hdir]; exact g4.symm) (by rw [hdir, ← hdD]; exact Hdok))
  iapply Hnet

end bridge

end etcdstart
end EtcdGrove
end Perennial
