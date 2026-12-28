/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/DiscoveryOk.lean`: with no discovery
members nothing to show; else the service's cluster's check, the token's, and `used`, a map holding `true` at every
address of the deployment's members and client machines (`usedOk`; also at `""`, of a member without a health
address), looked up at each address of each discovery member. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.DiscoveryOk
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.clusterWellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__DiscoveryService
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.nameOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormedSteps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- `used` holds `true` at every address of `l`. -/
def usedOk (mp : GMap GoString Bool) (l : List GoString) : Prop := ∀ a ∈ l, mp !! a = some true

theorem usedOk_insert {mp : GMap GoString Bool} {l : List GoString} (a : GoString) (h : usedOk mp l) :
    usedOk (<[a := true]> mp) (l ++ [a]) := by
  intro b hb
  by_cases e : b = a
  · subst e; simp
  · rw [lookup_insert_ne mp true (Ne.symm e)]
    rw [List.mem_append, List.mem_singleton] at hb
    exact h b (hb.resolve_right e)

theorem usedOk_mono {mp : GMap GoString Bool} {l l' : List GoString} (h : usedOk mp l) (hs : ∀ a ∈ l', a ∈ l) :
    usedOk mp l' := fun a ha => h a (hs a ha)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

set_option hygiene false in
/-- A check fails: `fmt.Errorf`'s fresh error, not `nil`, is returned. -/
local macro "err_exit" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply (errorf_basic hErrorf) $$ [Hasl] as %e -
  · iframe Hasl
    ipureintro
    refine ⟨by rfl, ?_⟩
    repeat' (first
      | exact argOkP_nil
      | exact argOkP_nilv
      | exact argOkP_string (hG := hG) (sem := sem) _
      | apply argOkP_set
      | apply argOkP_cons)
  (try wp_auto)
  repeat wp_for_post
  iapply HΦ
  ipureintro; intro h; cases h))

theorem DiscoveryOk.wp_proof
    (wp_cluster : etcd_dist.clusterWellFormed.spec (GF := GF) (hG := hG))
    (wp_ds : etcd_dist.Deployment.DiscoveryService.spec (GF := GF) (hG := hG))
    (hNameOk : etcd_dist.nameOk.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) :
    etcd_dist.DiscoveryOk.spec (GF := GF) (hG := hG) := by
  intro v d hfips
  wp_start as #Hd
  wp_auto
  ihave #Hd' := Hd
  iunfold deploymentRepr at Hd'
  icases Hd' with ⟨#Hm, %htok, %hcfg, #Hw, %ss, #Hn, #Hns, #Hds, %hdt⟩
  ihave %Hld := ownSlice_len _ _ _ $$ Hds
  rw [List.length_map] at Hld
  wp_if_destruct
  · iapply HΦ
    ipureintro
    intro _ hne
    exact absurd (List.eq_nil_of_length_eq_zero (by rw [Hld.1, ‹v.Discovery'.len = _›]; rfl)) hne
  wp_apply (wp_ds v d) $$ [] as %v' #Hv'
  · iframe #
  wp_apply (wp_cluster v' d.discoveryService hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei =>
    repeat' (first
      | wp_if_destruct
      | wp_auto)
    iapply HΦ
    ipureintro; intro h; cases h
  | nil =>
  have hcl := Herr rfl
  wp_auto
  wp_apply hNameOk
  rw [htok]
  cases hnm : typed.nameOk d.token
  · simp only [Bool.not_false]
    err_exit
  simp only [Bool.not_true]
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %um Hum
  (try wp_auto)
  ihave %Hlm := ownSlice_len _ _ _ $$ Hm
  rw [List.length_map] at Hlm
  -- the members' addresses
  ihave HI : (∃ (j : Nat) (mv : deployment.Member) (mp : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 j ∗ "m" ∷ m_ptr ↦ mv ∗ "Hum" ∷ um ↦$ mp ∗
      "%Hj" ∷ ⌜j ≤ d.members.length ∧ usedOk mp ((d.members.take j).flatMap Member.addrs)⌝ : IProp GF) $$ [i m Hum]
  · iexists 0, _, ∅
    iframe
    ipureintro
    exact ⟨by omega, fun a h => by simp at h⟩
  wp_for HI
  obtain ⟨Hj1, Hok⟩ := Hj
  wp_if_destruct
  · obtain ⟨hj, h0, hsj, hw⟩ := idx_facts _ _ _ Hlm.1 Hlm.2 Hif Hj1
    simp only [h0, Hif, and_self, ↓reduceIte]
    obtain ⟨mm, hmm⟩ : ∃ mm, d.members[j]? = some mm := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index v.Members' (sint.Z (W64 (j : Int))) (d.members.map Member.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj, List.getElem?_map, hmm]; rfl
    wp_apply wp_mapInsert $$ [Hum] as Hum
    · iframe
    wp_apply wp_mapInsert $$ [Hum] as Hum
    · iframe
    wp_apply wp_mapInsert $$ [Hum] as Hum
    · iframe
    wp_for_post
    iframe
    iexists (j + 1), _, _
    rw [hw]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    refine usedOk_mono (usedOk_insert _ (usedOk_insert _ (usedOk_insert _ Hok))) (fun a ha => ?_)
    rw [List.take_add_one, hmm] at ha
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, Member.addrs, Member.healthAddrs, List.mem_cons] at ha
    simp only [List.mem_append, List.mem_singleton, Member.val]
    rcases ha with ha | ha
    · exact .inl (.inl (.inl ha))
    · split at ha <;> simp_all <;> grind
  have hjl := idx_end _ _ _ Hlm.1 Hlm.2 Hif Hj1
  subst hjl
  rw [List.take_length] at Hok
  ihave %Hln := ownSlice_len _ _ _ $$ Hn
  ihave %Hlns := BigSepL2.bigSepL2_length $$ Hns
  -- the client machines' addresses
  ihave HN : (∃ (j : Nat) (nv : GoSlice) (mp : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 j ∗ "ns" ∷ ns_ptr ↦ nv ∗ "Hum" ∷ um ↦$ mp ∗
      "%Hj" ∷ ⌜j ≤ d.nodes.length ∧
        usedOk mp (d.members.flatMap Member.addrs ++ (d.nodes.take j).flatten)⌝ : IProp GF) $$ [i ns Hum]
  · iexists 0, _, _
    iframe
    ipureintro
    exact ⟨by omega, by simpa using Hok⟩
  wp_for HN
  obtain ⟨Hn1, Hok⟩ := Hj
  wp_if_destruct
  · obtain ⟨hj, h0, hsj, hw⟩ := idx_facts _ _ _ (Hlns ▸ Hln.1) Hln.2 Hif Hn1
    simp only [h0, Hif, and_self, ↓reduceIte]
    obtain ⟨ns, hns⟩ : ∃ ns, d.nodes[j]? = some ns := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨sj, hsj'⟩ : ∃ sj, ss[j]? = some sj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hsj := BigSepL2.bigSepL2_lookup (Φ := fun _ s ns => (s ↦*□ ns : IProp GF)) hsj' hns $$ Hns
    wp_apply (wp_load_slice_index v.Nodes' (sint.Z (W64 (j : Int))) ss DFrac.discard sj h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact hsj'
    ihave %Hsjl := ownSlice_len _ _ _ $$ Hsj
    ihave HK : (∃ (k : Nat) (av : GoString) (mp' : GMap GoString Bool),
        "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hum" ∷ um ↦$ mp' ∗
        "%Hk" ∷ ⌜k ≤ ns.length ∧ usedOk mp' (d.members.flatMap Member.addrs ++
          (d.nodes.take j).flatten ++ ns.take k)⌝ : IProp GF) $$ [i a Hum]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, by simpa using Hok⟩
    wp_for HK
    obtain ⟨Hk1, Hokk⟩ := Hk
    wp_if_destruct
    · obtain ⟨hk, h0k, hsk, hwk⟩ := idx_facts _ _ _ Hsjl.1 Hsjl.2 Hif Hk1
      simp only [h0k, Hif, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ns[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index sj (sint.Z (W64 (k : Int))) ns DFrac.discard x h0k) $$ [] as -
      · iframe #; ipureintro; rw [hsk]; exact hx
      wp_apply wp_mapInsert $$ [Hum] as Hum
      · iframe
      wp_for_post
      iframe
      iexists (k + 1), _, _
      rw [hwk]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [List.take_add_one, hx]
      simpa [List.append_assoc] using usedOk_insert x Hokk
    · have hkl := idx_end _ _ _ Hsjl.1 Hsjl.2 Hif Hk1
      subst hkl
      rw [List.take_length] at Hokk
      wp_for_post
      iframe
      iexists (j + 1), _, _
      rw [hw]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [List.take_add_one, hns]
      simpa [List.append_assoc] using Hokk
  have hjl := idx_end _ _ _ (Hlns ▸ Hln.1) Hln.2 Hif Hn1
  subst hjl
  rw [List.take_length] at Hok
  -- the discovery members' addresses: none in `used`
  ihave HE : (∃ (j : Nat) (mv : deployment.Member),
      "i" ∷ i_ptr ↦ W64 j ∗ "m" ∷ m_ptr ↦ mv ∗
      "%Hj" ∷ ⌜j ≤ d.discovery.length ∧ ∀ a ∈ (d.discovery.take j).flatMap Member.addrs,
        a ∉ d.members.flatMap Member.addrs ++ d.nodes.flatten⌝ : IProp GF) $$ [i m]
  · iexists 0, _
    iframe
    ipureintro
    exact ⟨by omega, fun a h => by simp at h⟩
  wp_for HE
  obtain ⟨He1, He2⟩ := Hj
  wp_if_destruct
  · obtain ⟨hj, h0, hsj, hw⟩ := idx_facts _ _ _ Hld.1 Hld.2 Hif He1
    simp only [h0, Hif, and_self, ↓reduceIte]
    obtain ⟨mm, hmm⟩ : ∃ mm, d.discovery[j]? = some mm := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index v.Discovery' (sint.Z (W64 (j : Int))) (d.discovery.map Member.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj, List.getElem?_map, hmm]; rfl
    wp_apply (wp_map_lookup1 _ _ um _ _) $$ [Hum] as Hum
    · iframe
    have hz : (zero_val Bool) = false := rfl
    have key : ∀ a, (mp !! a).getD false = false → a ∉ d.members.flatMap Member.addrs ++ d.nodes.flatten := by
      intro a h ha
      rw [Hok a ha] at h; cases h
    rw [hz]
    cases hp : (mp !! mm.peer).getD false
    rotate_left
    · (try simp only [Member.val, hp])
      err_exit
    (try simp only [Member.val, hp])
    wp_auto
    wp_apply (wp_map_lookup1 _ _ um _ _) $$ [Hum] as Hum
    · iframe
    rw [hz]
    cases hc : (mp !! mm.client).getD false
    rotate_left
    · (try simp only [hc])
      err_exit
    (try simp only [hc])
    wp_auto
    by_cases hh : mm.health = []
    · simp only [hh]
      wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _
      rw [hw]
      iframe
      ipureintro
      refine ⟨by omega, fun a ha => ?_⟩
      rw [List.take_add_one, hmm, Option.toList_some, List.flatMap_append, List.mem_append] at ha
      rcases ha with ha | ha
      · exact He2 a ha
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Member.addrs, Member.healthAddrs, hh,
          ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact key _ hp
        · exact key _ hc
    · wp_if_destruct
      · exact absurd ‹_› hh
      wp_apply (wp_map_lookup1 _ _ um _ _) $$ [Hum] as Hum
      · iframe
      rw [hz]
      cases hhe : (mp !! mm.health).getD false
      rotate_left
      · (try simp only [hhe])
        err_exit
      (try simp only [hhe])
      wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _
      rw [hw]
      iframe
      ipureintro
      refine ⟨by omega, fun a ha => ?_⟩
      rw [List.take_add_one, hmm, Option.toList_some, List.flatMap_append, List.mem_append] at ha
      rcases ha with ha | ha
      · exact He2 a ha
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Member.addrs, Member.healthAddrs, hh,
          ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact key _ hp
        · exact key _ hc
        · exact key _ hhe
  have hjl := idx_end _ _ _ Hld.1 Hld.2 Hif He1
  subst hjl
  rw [List.take_length] at He2
  (try wp_auto)
  iapply HΦ
  ipureintro
  intro _ _
  exact ⟨hcl, hnm, He2⟩

end proof

end etcd_dist
end EtcdGrove
end Perennial
