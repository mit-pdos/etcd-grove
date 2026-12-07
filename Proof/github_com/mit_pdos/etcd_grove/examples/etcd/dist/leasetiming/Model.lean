/-
Lean-first (no Rocq counterpart).

The proof of `Model`: its four fields. `Partition` is `partition` (`partition.spec`); `Init` is the
empty slice (`absOf [] = ltInit`); `Step` type-asserts its arguments and runs `step`, whose verdict
and state are `ltStep`'s, `ltM`'s step on boxed values (`ltM_step_box`); `Equal` compares the
registers one by one (`regEqual`): equal lists of registers hold one list of pairs, so one state.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Model
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.step
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.regEqual

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine (initSpec stepSpec equalSpec isEqHash stepPost partSpec isModelP)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- Two registers that hold `qa` and `qb` and that `regEqual` finds equal hold one pair. -/
theorem pair_eq_of_regEqual (ra rb : reg) (qa qb : GoString × Reg)
    (ha : ra.key' = qa.1 ∧ ra.cur' = qa.2.cur) (hb : rb.key' = qb.1 ∧ rb.cur' = qb.2.cur)
    (h : ra.key' = rb.key' ∧ ra.cur' = rb.cur' ∧ qa.2.pend = qb.2.pend) : qa = qb := by
  obtain ⟨ka, ⟨ca, pa⟩⟩ := qa
  obtain ⟨kb, ⟨cb, pb⟩⟩ := qb
  simp only at ha hb h
  obtain ⟨h1, h2, h3⟩ := h
  rw [ha.1, hb.1] at h1
  rw [ha.2, hb.2] at h2
  subst h1 h2 h3
  rfl

theorem Model.wp_proof (wp_partition : partition.spec (GF := GF) (hG := hG))
    (wp_step : step.spec (GF := GF) (hG := hG))
    (wp_regEqual : regEqual.spec (GF := GF) (hG := hG)) :
    Model.spec (GF := GF) (hG := hG) := by
  intro ks hks
  wp_start
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold isModelP isEqHash
  simp only
  isplitr
  · ipureintro
    intro h
    have h2 := func_unfold (f := github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition)
      (type_args := [])
    rw [h, go.intoVal_unfold GoFunc] at h2
    unfold github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition.impl at h2
    simp only [func.nil] at h2
    injection h2 with h3 h4
    cases h4
  isplitr
  · -- Partition
    unfold partSpec
    iintro %sl %ops %dq
    iintro !> %Φ' ⟨Hs, Hio, %Hh⟩ HΦ'
    wp_apply wp_partition ks hks sl ops dq $$ [$Hs $Hio] as %r Hr
    · ipureintro; exact Hh
    simp only [ltS]
    iapply HΦ'
    iexact Hr
  isplitr
  · -- Init
    unfold initSpec
    simp only [ltS]
    iintro !> %Φ' _ HΦ'
    wp_auto
    wp_apply wp_slice_literal (V := reg) (l := [])
    isplitr
    · ipureintro; rfl
    iintro %sl0 ⟨Hsl, _⟩
    ipersist Hsl
    wp_auto
    iapply HΦ'
    unfold stRep
    iexists _, [], []
    isplitr
    · ipureintro
      refine ⟨rfl, ?_, Nat.le_refl _, nofun⟩
      funext k; rfl
    isplitr
    · iexact Hsl
    · iapply regsHold_nil
  isplitr
  · -- Step
    iright
    isplitr
    · ipureintro; exact ⟨trivial, nofun⟩
    unfold stepSpec stepPost
    simp only [ltS]
    iintro %k %v %S %i %o
    iintro !> %Φ' ⟨%Hk, #Hrep, %Hio⟩ HΦ'
    ihave #Hrep0 := Hrep
    iunfold stRep at Hrep
    obtain ⟨x, y, rfl, rfl, -⟩ := Hio
    icases Hrep with ⟨%sl, %rs, %ps, ⟨%hv, %hS, %hrl, %hpl⟩, #Hs, #Hrs⟩
    subst hv hS
    wp_auto
    wp_apply wp_step sl rs ps x y k $$ [] as %ok %sl' ⟨%rs', %ps', #Hs', #Hrs', %Hp⟩
    · isplitl []
      · iexact Hs
      isplitl []
      · iexact Hrs
      ipureintro; exact ⟨hrl, hpl, by omega⟩
    obtain ⟨hrl', hpl', hok, hst⟩ := Hp
    (try wp_auto)
    iapply HΦ'
    rw [ltM_step_box (sem := sem) (package_sem := package_sem)]
    isplitl []
    · iexact Hrep0
    isplitl []
    · ipureintro; exact hok
    cases hs : ltStep (absOf ps) x y with
    | none => itrivial
    | some s' =>
      simp only
      unfold stRep
      iexists sl', rs', ps'
      isplitr
      · ipureintro; exact ⟨rfl, (hst s' hs).symm, hrl', hpl'⟩
      isplitl []
      · iexact Hs'
      · iexact Hrs'
  isplitr
  · ipureintro; nofun
  isplitr
  · -- Equal
    unfold equalSpec
    simp only [ltS]
    iintro %ka %kb %v %w %s %t
    iintro !> %Φ' ⟨#Hv, #Hw⟩ HΦ'
    ihave #Hv0 := Hv
    ihave #Hw0 := Hw
    iunfold stRep at Hv Hw
    icases Hv with ⟨%sla, %rsa, %psa, ⟨%hva, %hsa, -, -⟩, #Hsa, #Hcsa⟩
    icases Hw with ⟨%slb, %rsb, %psb, ⟨%hvb, %hsb, -, -⟩, #Hsb, #Hcsb⟩
    subst hva hvb hsa hsb
    iunfold regsHold at Hcsa Hcsb
    ihave %Hla := ownSlice_len $$ Hsa
    ihave %Hlb := ownSlice_len $$ Hsb
    ihave %Hlena := BigSepL2.bigSepL2_length $$ Hcsa
    ihave %Hlenb := BigSepL2.bigSepL2_length $$ Hcsb
    wp_auto
    wp_if_destruct
    · rename_i iu_ptr
      have Heq := Hif; clear Hif
      irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
      ihave HI : (∃ (k j : w64),
          "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ j ∗
          "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sla.len ∧
            psa.take (sint.nat k) = psb.take (sint.nat k)⌝ : IProp GF) $$ [i Hiu]
      · iexists W64 0, _
        iframe
        ipureintro; refine ⟨by word, by word, rfl⟩
      wp_for HI
      by_cases Hif : sint.Z k < sint.Z sla.len
      · (try simp only [decide_eq_true Hif, ↓reduceIte])
        (try simp only [eq_self_iff_true, decide_true, ↓reduceIte])
        wp_pures; cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
        have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sla.len := ⟨Hk.1, Hif⟩
        have Hb2' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z slb.len := by rw [← Heq]; exact Hb'
        simp only [Hb', _root_.and_self, ↓reduceIte]
        list_elem rsa (sint.nat k) as ra
        list_elem psa (sint.nat k) as qa
        list_elem rsb (sint.nat k) as rb
        list_elem psb (sint.nat k) as qb
        wp_apply wp_load_slice_index sla (sint.Z k) rsa _ ra Hk.1 $$ [Hsa] as _
        · isplit
          · iexact Hsa
          · ipureintro; exact Hra_lookup
        simp only [Hb', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sla (sint.Z k) rsa _ ra Hk.1 $$ [Hsa] as _
        · isplit
          · iexact Hsa
          · ipureintro; exact Hra_lookup
        simp only [Hb2', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index slb (sint.Z k) rsb _ rb Hk.1 $$ [Hsb] as _
        · isplit
          · iexact Hsb
          · ipureintro; exact Hrb_lookup
        ihave #Hrega := BigSepL2.bigSepL2_lookup (Φ := fun _ r' q' => regHold (GF := GF) r' q')
          Hra_lookup Hqa_lookup $$ Hcsa
        iunfold regHold at Hrega
        icases Hrega with ⟨%hra, #Hpa⟩
        ihave #Hregb := BigSepL2.bigSepL2_lookup (Φ := fun _ r' q' => regHold (GF := GF) r' q')
          Hrb_lookup Hqb_lookup $$ Hcsb
        iunfold regHold at Hregb
        icases Hregb with ⟨%hrb, #Hpb⟩
        wp_apply wp_regEqual ra rb qa.2.pend qb.2.pend DFrac.discard DFrac.discard $$ [] as %b ⟨-, -, %Hbeq⟩
        · isplitl []
          · iexact Hpa
          · iexact Hpb
        subst Hbeq
        cases hab : decide (ra.key' = rb.key' ∧ ra.cur' = rb.cur' ∧ qa.2.pend = qb.2.pend)
        · -- different: `false`
          wp_auto
          wp_for_post
          iapply HΦ'
          isplitl []
          · iexact Hv0
          isplitl []
          · iexact Hw0
          ipureintro; nofun
        · wp_auto
          wp_for_post
          iframe
          iexists k + W64 1, _
          iframe
          ipureintro
          have hq := pair_eq_of_regEqual ra rb qa qb hra hrb (of_decide_eq_true hab)
          refine ⟨by word, by word, ?_⟩
          rw [show sint.nat (k + W64 1) = sint.nat k + 1 by word, List.take_add_one,
            List.take_add_one, Hk.2.2, Hqa_lookup, Hqb_lookup, hq]
      · -- all equal: `true`, one state
        (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte])
        (try simp only [decide_eq_false false_neq_true, Bool.false_eq_true, ↓reduceIte]); wp_pures
        cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
        have h1 : psa.length = sint.nat k := by rw [← Hlena]; word
        have h2 : psb.length = sint.nat k := by rw [← Hlenb, Hlb.1, ← Heq]; word
        have heq : psa = psb := by
          have := Hk.2.2
          rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
        iapply HΦ'
        isplitl []
        · iexact Hv0
        isplitl []
        · iexact Hw0
        ipureintro
        intro _
        rw [heq]
    · -- different lengths: `false`
      iapply HΦ'
      isplitl []
      · iexact Hv0
      isplitl []
      · iexact Hw0
      ipureintro; nofun
  ileft
  ipureintro; trivial

end proof

end leasetiming
end EtcdGrove
end Perennial
