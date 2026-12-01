/-
Ported from dsverify-lab examples/vr/proof/VsrProof/Proof/ipv4port/Sorter.lean (lab master 915f964; notes/dsv-vr.md):
over any `GF`, on the net extension.
-/
/-
`ByLess` as a `sort.Interface` on parsed members: `Less` is their rank order (the deployment's
`order`, `lessAddr_rank`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.ipv4port
public import Perennial.Proof.sort.SorterBasics

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

attribute [local instance] GooseGlobalGS.gooseInvGS

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions] [vsrCfg : VsrWire.Cfg]

/-- On two members, `Less` is the rank order (the deployment's `order`: the members increase in
`lessAddr`, which is asymmetric). -/
theorem ipv4port.lessAddr_rank (sa sb : GoString) (ha : sa ∈ VsrWire.members)
    (hb : sb ∈ VsrWire.members) :
    ipv4port.lessAddr sa sb = decide (ipv4port.rank sa < ipv4port.rank sb) := by
  have hord : VsrWire.members.Pairwise (fun a b => ipv4port.lessAddr a b = true) :=
    VsrWire.Cfg.cfgWF.order
  unfold ipv4port.rank
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  have ea : VsrWire.members[VsrWire.members.idxOf sa] = sa := List.getElem_idxOf hia
  have eb : VsrWire.members[VsrWire.members.idxOf sb] = sb := List.getElem_idxOf hib
  rcases Nat.lt_trichotomy (VsrWire.members.idxOf sa) (VsrWire.members.idxOf sb) with hl | he | hg
  · rw [decide_eq_true hl]
    have := List.pairwise_iff_getElem.1 hord _ _ hia hib hl
    rwa [ea, eb] at this
  · rw [decide_eq_false (by omega)]
    have : sa = sb := by rw [← ea, ← eb]; simp only [he]
    subst this
    exact ipv4port.lessAddr_irrefl _
  · rw [decide_eq_false (by omega)]
    have := List.pairwise_iff_getElem.1 hord _ _ hib hia hg
    rw [ea, eb] at this
    exact ipv4port.lessAddr_asymm _ _ this

theorem ipv4port.cfgs_swap (l : List ipv4port.IPv4Port) (i j : Nat) (a b : ipv4port.IPv4Port)
    (ha : l[i]? = some a) (hb : l[j]? = some b) :
    ([∗list] v ∈ l, ∃ s : GoString, ⌜s ∈ VsrWire.members⌝ ∗ ipv4port.ipCfg (GF := GF) (hG := hG) v s) ⊢
      [∗list] v ∈ (l.set i b).set j a, ∃ s : GoString, ⌜s ∈ VsrWire.members⌝ ∗ ipv4port.ipCfg v s := by
  iintro #H
  ihave #H2 := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  have hmem : ∃ k' : Nat, l[k']? = some x := by
    simp only [List.getElem?_set] at hx
    split at hx
    · exact ⟨i, by rw [ha]; split at hx <;> simp_all⟩
    · split at hx
      · exact ⟨j, by rw [hb]; simp_all⟩
      · exact ⟨k, hx⟩
  obtain ⟨k', hk'⟩ := hmem
  iapply H2 $$ %k' %x %hk'

theorem ipv4port.ByLess.sorter.wp_proof (wp_Less : ipv4port.IPv4Port.Less.spec (GF := GF) (hG := hG)) :
    ipv4port.ByLess.sorter.spec (GF := GF) (hG := hG) := fun sl => by
  iintro #Hpkg
  iapply sort.isSorter_intro
  isplitr
  · iintro !> %l %Φ !> Hown HΦ
    dsimp only
    rw [method_unfold (t := ipv4port.ByLess.ty)]
    wp_auto
    unfold ipv4port.cfgList
    icases Hown with ⟨Hsl, Hcfg⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    rw [show sl.len = W64 (l.length : Int) by word]
    iapply HΦ
    iframe
  isplitr
  · iintro !> %l %i %j %a %b %Hij %Φ !> Hown HΦ
    dsimp only
    rw [method_unfold (t := ipv4port.ByLess.ty)]
    wp_auto
    unfold ipv4port.cfgList
    icases Hown with ⟨Hsl, #Hcfg⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    obtain ⟨hi, hj, ha, hb⟩ := Hij
    have hib : sint.nat i < l.length := (List.getElem?_eq_some_iff.1 ha).1
    have hjb : sint.nat j < l.length := (List.getElem?_eq_some_iff.1 hb).1
    ihave Ha := BigSepL.bigSepL_lookup ha $$ Hcfg
    ihave Hb := BigSepL.bigSepL_lookup hb $$ Hcfg
    icases Ha with ⟨%sa, %hsa, #Ha⟩
    icases Hb with ⟨%sb, %hsb, #Hb⟩
    rw [show ipv4port.ipCfg (GF := GF) (hG := hG) a sa = ipv4port.ipCfgDef a sa by with_unfolding_all rfl,
      show ipv4port.ipCfg (GF := GF) (hG := hG) b sb = ipv4port.ipCfgDef b sb by with_unfolding_all rfl]
    unfold ipv4port.ipCfgDef
    icases Ha with ⟨%Ha', #Hpa⟩
    icases Hb with ⟨%Hb', #Hpb⟩
    rw [if_pos ⟨hj, by word⟩]
    wp_apply (wp_load_slice_index _ _ _ _ _ hj) $$ [$Hsl] as Hsl
    · ipureintro; exact hb
    rw [if_pos ⟨hi, by word⟩]
    wp_auto
    wp_method_call
    wp_call
    wp_apply (wp_load_slice_index _ _ _ _ _ hi) $$ [$Hsl] as Hsl
    · ipureintro; exact ha
    wp_apply wp_Less a b sa sb $$ [$Hpa $Hpb]
    iapply HΦ
    iframe Hsl
    isplitl []
    · iexact Hcfg
    · ipureintro
      rw [ipv4port.lessAddr_rank sa sb hsa hsb]
      unfold ipv4port.rankLt
      rw [Ha'.2, Hb'.2]
      exact decide_eq_true_iff
  · iintro !> %l %i %j %a %b %Hij %Φ !> Hown HΦ
    dsimp only
    rw [method_unfold (t := ipv4port.ByLess.ty)]
    wp_auto
    unfold ipv4port.cfgList
    icases Hown with ⟨Hsl, #Hcfg⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    obtain ⟨hi, hj, ha, hb⟩ := Hij
    have hib : sint.nat i < l.length := (List.getElem?_eq_some_iff.1 ha).1
    have hjb : sint.nat j < l.length := (List.getElem?_eq_some_iff.1 hb).1
    rw [if_pos ⟨hi, by word⟩]
    wp_auto
    rw [if_pos ⟨hj, by word⟩]
    wp_auto
    rw [if_pos ⟨hj, by word⟩]
    wp_apply (wp_load_slice_index _ _ _ _ _ hj) $$ [$Hsl] as Hsl
    · ipureintro; exact hb
    rw [if_pos ⟨hi, by word⟩]
    wp_apply (wp_load_slice_index _ _ _ _ _ hi) $$ [$Hsl] as Hsl
    · ipureintro; exact ha
    wp_apply wp_store_slice_index $$ [$Hsl] as Hsl
    · ipureintro; word
    wp_apply wp_store_slice_index $$ [$Hsl] as Hsl
    · ipureintro; simp only [List.length_set]; word
    iapply HΦ
    iframe Hsl
    iapply ipv4port.cfgs_swap l _ _ a b ha hb
    iexact Hcfg

end proofs
end Perennial.github_com.tangledbytes.go_vsr.pkg
