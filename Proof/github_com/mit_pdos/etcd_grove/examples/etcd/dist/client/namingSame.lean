/-
Proof of `namingSame.spec`: a scan.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingSame
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem namingSame.wp_proof : namingSame.spec (GF := GF) (hG := hG) := by
  intro gsl g sl us hok
  wp_start as ⟨#Hg, #Hu⟩
  iunfold updsAt at Hg
  icases Hg with ⟨%gs, #Hgs, #Hgv⟩
  iunfold upsAt at Hu
  icases Hu with ⟨%ls, #Hs, #Hus⟩
  ihave %Hglen := BigSepL2.bigSepL2_length $$ Hgv
  ihave %Hgl := ownSlice_len $$ Hgs
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hus
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    ipureintro
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    have := hp.length_le
    rw [List.length_map] at this
    word
  (try wp_auto)
  rename_i i0_ptr
  irename : (i0_ptr ↦ zero_val w64 : IProp GF) => i0
  ihave HI : (∃ (j : w64) (b0 : Loc) (i1 : w64), "i" ∷ i_ptr ↦ j ∗ "up" ∷ up_ptr ↦ b0 ∗ "i0" ∷ i0_ptr ↦ i1 ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧
        (us.take (sint.nat j)).map upMUp = g.take (sint.nat j)⌝ : IProp GF) $$ [i up i0]
  · iexists W64 0, _, _
    iframe
    ipureintro; refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, by assumption⟩
    have Hb2 : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z gsl.len := ⟨Hj.1, by omega⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ls (sint.nat j) as p
    list_elem gs (sint.nat j) as q
    obtain ⟨u, hu⟩ : ∃ u, us[sint.nat j]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact (List.getElem?_eq_some_iff.1 Hp_lookup).1)⟩
    obtain ⟨w, hw⟩ : ∃ w, g[sint.nat j]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hglen]; exact (List.getElem?_eq_some_iff.1 Hq_lookup).1)⟩
    wp_apply wp_load_slice_index sl (sint.Z j) ls DFrac.discard p Hj.1 $$ [Hs] as -
    · iframe #; ipureintro; exact Hp_lookup
    ihave #Hp := BigSepL2.bigSepL2_lookup Hp_lookup hu $$ Hus
    iunfold isUp at Hp
    icases Hp with ⟨%osl, #Hpv, -⟩
    iStructNamed Hpv
    ihave #Hpu := Update
    iStructNamed Hpu
    ihave #Hpe := Endpoint
    iStructNamed Hpe
    ihave #Hq := BigSepL2.bigSepL2_lookup Hq_lookup hw $$ Hgv
    iStructNamedPrefix Hq "g"
    ihave #Hqe := gEndpoint
    iStructNamedPrefix Hqe "e"
    (try wp_auto)
    simp only [Hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index gsl (sint.Z j) gs DFrac.discard q Hj.1 $$ [Hgs] as -
    · iframe #; ipureintro; exact Hq_lookup
    (try wp_auto)
    have hstep : us.map upMUp <+: g → upMUp u = w := by
      rintro ⟨t, ht⟩
      have h2 := congrArg (fun l => l[sint.nat j]?) ht
      replace h2 : (us.map upMUp ++ t)[sint.nat j]? = g[sint.nat j]? := h2
      rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hu).1),
        List.getElem?_map, hu, hw] at h2
      exact Option.some.inj h2
    have hop : (if (upMUp u).del = true then W8 1 else W8 0) = u.op := by
      rcases hok u (List.mem_of_getElem? hu) with h | h <;> simp only [upMUp, h] <;> decide
    by_cases he : upMUp u = w
    · subst he
      have h1 : (upMUp u).key = u.key := rfl
      have h2 : (upMUp u).addr = u.addr := rfl
      simp only [hop, h1, h2]
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, List.take_add_one, hu, hw,
        List.map_append, Hj.2.2]
      rfl
    · have hne : ¬ ((if w.del = true then W8 1 else W8 0) = u.op ∧ w.key = u.key ∧ w.addr = u.addr) := by
        rintro ⟨h1, h2, h3⟩
        apply he
        obtain ⟨wd, wk, wa⟩ := w
        simp only at h1 h2 h3
        subst h2 h3
        unfold upMUp
        rw [← h1]
        cases wd <;> rfl
      have hret : ¬ us.map upMUp <+: g := fun h => he (hstep h)
      repeat' wp_if_destruct
      all_goals first
        | (exact absurd ⟨by assumption, by assumption, by assumption⟩ hne)
        | (wp_for_post
           iapply HΦ
           ipureintro
           simp only [Bool.false_eq_true, false_iff]
           exact hret)
  · iapply HΦ
    ipureintro
    simp only [true_iff]
    have h1 : us.take (sint.nat j) = us := List.take_of_length_le (by rw [← Hlen]; word)
    rw [← h1, Hj.2.2]
    exact List.take_prefix _ _

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
