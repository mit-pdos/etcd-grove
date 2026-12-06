/-
Lean-first (no Rocq counterpart).

The proof of `branchOk`: by induction on the branch's measure (`brMeasure`), its first loop as
`boStepL`'s fold (`branchOkL_unfold`), then the pairs loop (`pairsBad`) joining the items.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.branchOk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.union
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.wset__covers
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.BranchLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem branchOk.wp_proof (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG))
    (wp_union : union.spec (GF := GF) (hG := hG)) (wp_covers : wset.covers.spec (GF := GF) (hG := hG)) :
    branchOk.spec (GF := GF) (hG := hG) := by
  intro x m fr osl ops
  induction hn : brMeasure m (sint.Z fr) ops using Nat.strongRecOn generalizing fr osl ops with
  | _ n IH =>
  wp_start as ⟨#Hin, %Hw, #Hops⟩
  ihave %Hll := ownSlice_len $$ Hops
  wp_auto
  wp_apply wp_slice_literal (V := wset) []
  isplitr
  · ipureintro; rfl
  iintro %is0 ⟨His0, Hic0⟩
  have h00 : (max (max (0 : Int) 0) 0) = 0 := by decide
  simp only [go.arrayLiteralSize, List.foldl, h00]
  wp_auto
  ipersist His0
  irename : (from_ptr ↦ fr : IProp GF) => Hfr
  irename : (in_ptr ↦ x : IProp GF) => Hx
  obtain ⟨F, hF⟩ : ∃ F : Option (List WSetM) → TOp → Option (List WSetM), F = boStepL m (sint.Z fr) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Nat → Option (List WSetM), A = fun j => (ops.take j).foldl F (some []) := ⟨_, rfl⟩
  have hfin : branchOkL m (sint.Z fr) ops = boFin (A ops.length) := by
    rw [branchOkL_unfold, hA, hF]; simp only; rw [List.take_length]
  have hAstep : ∀ j op, ops[j]? = some op → A (j + 1) = F (A j) op := by
    intro j op h; rw [hA]; exact foldl_take_succ F ops _ j op h
  have hAnone : ∀ k, A k = none → A ops.length = none := by
    intro k hk
    have : A ops.length = (ops.drop k).foldl F (A k) := by
      rw [hA]; simp only; rw [List.take_length, ← List.foldl_append, List.take_append_drop]
    rw [this, hk, hF]; exact foldl_boStepL_none _ _ _
  have hAok : ∀ j ims, A j = some ims → ∀ w ∈ ims, WsOk w := by
    intro j ims h; rw [hA, hF] at h; exact foldl_boStepL_ok m (sint.Z fr) _ _ (by intro its h; cases h; simp) ims h
  ihave HJ : (∃ (j : w64) (op0 : TOp) (isl : GoSlice) (ws : List wset) (ims : List WSetM),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ op0 ∗ "items" ∷ items_ptr ↦ isl ∗
      "#Hws" ∷ isl ↦*□ ws ∗ "Hwc" ∷ ownSliceCap wset isl (DFrac.own 1) ∗
      "#Hwo" ∷ ([∗list] w;wm ∈ ws;ims, wsetOwn w wm) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z osl.len ∧ A (sint.nat j) = some ims⌝ : IProp GF)
      $$ [i op items Hic0]
  · iexists W64 0, _, _, [], []
    iframe
    isplit
    · iexact His0
    isplit
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [hA]; rfl
  wp_for HJ
  wp_if_destruct
  · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, by simpa using Hif⟩
    clear Hif
    simp only [Hbj, _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat j) as op
    wp_apply wp_load_slice_index osl (sint.Z j) ops DFrac.discard op Hj.1 $$ [Hops] as -
    · isplit
      · iexact Hops
      · ipureintro; exact Hop_lookup
    have hmem : op ∈ ops := List.mem_of_getElem? Hop_lookup
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z osl.len := by constructor <;> word
    have hst := hAstep _ _ Hop_lookup
    obtain ⟨_, _, hAj⟩ := Hj
    ihave %Hwl := BigSepL2.bigSepL2_length $$ Hwo
    wp_if_destruct
    · have hFj : F (A (sint.nat j)) op = some (ims ++ [⟨[op.Key'], [], []⟩]) := by
        rw [hF, hAj]; simp only [boStepL, Option.bind_some, if_pos Hif]
      wp_apply wp_slice_literal (V := GoString) [op.Key']
      isplitr
      · ipureintro; rfl
      iintro %kl ⟨Hkl, -⟩
      ipersist Hkl
      wp_apply wp_slice_literal (V := wset)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hwc $Hl1] as %isl' ⟨#Hws', Hwc', -⟩
      · iexact Hws
      wp_for_post
      iframe
      iexists j + W64 1, op, isl', _, ims ++ [⟨[op.Key'], [], []⟩]
      iframe
      isplit
      · iexact Hws'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hwo
        · iunfold wsetOwn
          isplit
          · iexact Hkl
          isplit <;> iapply ownSlice_nil
      ipureintro; exact ⟨h2.1, h2.2, by rw [h1, hst, hFj]⟩
    have Hk1 := Hif
    clear Hif
    wp_if_destruct
    · have hFj : F (A (sint.nat j)) op = some (ims ++ [⟨[], [op.Key'], [op.End']⟩]) := by
        rw [hF, hAj]; simp only [boStepL, Option.bind_some, if_neg Hk1, if_pos Hif]
      wp_apply wp_slice_literal (V := GoString) [op.Key']
      isplitr
      · ipureintro; rfl
      iintro %kl ⟨Hkl, -⟩
      ipersist Hkl
      wp_auto
      wp_apply wp_slice_literal (V := GoString) [op.End']
      isplitr
      · ipureintro; rfl
      iintro %el ⟨Hel, -⟩
      ipersist Hel
      wp_apply wp_slice_literal (V := wset)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hwc $Hl1] as %isl' ⟨#Hws', Hwc', -⟩
      · iexact Hws
      wp_for_post
      iframe
      iexists j + W64 1, op, isl', _, ims ++ [⟨[], [op.Key'], [op.End']⟩]
      iframe
      isplit
      · iexact Hws'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hwo
        · iunfold wsetOwn
          isplit
          · iapply ownSlice_nil
          isplit
          · iexact Hkl
          · iexact Hel
      ipureintro; exact ⟨h2.1, h2.2, by rw [h1, hst, hFj]⟩
    have Hk2 := Hif
    clear Hif
    wp_if_destruct
    · obtain ⟨tm, htm⟩ : ∃ tm, tm = nodeTxL m (sint.Z fr) (sint.Z op.Sub') := ⟨_, rfl⟩
      wp_apply wp_nodeTx x m fr op.Sub' as %t' #Ht'
      · isplit
        · iexact Hin
        · ipureintro; exact Hw.2
      rw [← htm]
      iunfold txOwn at Ht'
      icases Ht' with ⟨#Htc, #Htt, #Hte, %Htidx⟩
      have hne : ops ≠ [] := List.ne_nil_of_mem hmem
      have hlt1 : brMeasure m (sint.Z t'.idx') tm.thn < n := by
        rw [Htidx.1, ← hn, htm]; exact brMeasure_lt m (sint.Z fr) _ ops hne _ (Or.inl rfl)
      have hlt2 : brMeasure m (sint.Z t'.idx') tm.els < n := by
        rw [Htidx.1, ← hn, htm]; exact brMeasure_lt m (sint.Z fr) _ ops hne _ (Or.inr rfl)
      wp_apply IH _ hlt1 t'.idx' t'.then' tm.thn rfl as %wt %ok1 ⟨#Hwt, %Hok1⟩
      · isplit
        · iexact Hin
        isplit
        · ipureintro; exact ⟨Hw.1, by rw [Htidx.1]; exact Htidx.2⟩
        · iexact Htt
      wp_apply IH _ hlt2 t'.idx' t'.els' tm.els rfl as %we %ok2 ⟨#Hwe, %Hok2⟩
      · isplit
        · iexact Hin
        isplit
        · ipureintro; exact ⟨Hw.1, by rw [Htidx.1]; exact Htidx.2⟩
        · iexact Hte
      rw [Htidx.1] at Hok1 Hok2
      rw [Htidx.1]
      have hFj : F (A (sint.nat j)) op =
          if (branchOkL m tm.idx tm.thn).2 && (branchOkL m tm.idx tm.els).2 then
            some (ims ++ [unionL (branchOkL m tm.idx tm.thn).1 (branchOkL m tm.idx tm.els).1])
          else none := by
        rw [hF, hAj]; simp only [boStepL, Option.bind_some, if_neg Hk1, if_neg Hk2, if_pos Hif, ← htm]
      cases hb1 : (branchOkL m tm.idx tm.thn).2 <;> cases hb2 : (branchOkL m tm.idx tm.els).2 <;>
        rw [hb1] at Hok1 <;> rw [hb2] at Hok2 <;> subst Hok1 <;> subst Hok2 <;>
        simp only [hb1, hb2, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hFj
      · have hnone : A ops.length = none := hAnone (sint.nat j + 1) (by rw [hst, hFj])
        simp only [Bool.not_false, Bool.not_true]
        wp_auto
        wp_for_post
        iapply HΦ
        rw [hfin, hnone]
        simp only [boFin]
        isplit
        · iapply wsetOwn_zero
        · ipureintro; trivial
      · have hnone : A ops.length = none := hAnone (sint.nat j + 1) (by rw [hst, hFj])
        simp only [Bool.not_false, Bool.not_true]
        wp_auto
        wp_for_post
        iapply HΦ
        rw [hfin, hnone]
        simp only [boFin]
        isplit
        · iapply wsetOwn_zero
        · ipureintro; trivial
      · have hnone : A ops.length = none := hAnone (sint.nat j + 1) (by rw [hst, hFj])
        simp only [Bool.not_false, Bool.not_true]
        wp_auto
        wp_for_post
        iapply HΦ
        rw [hfin, hnone]
        simp only [boFin]
        isplit
        · iapply wsetOwn_zero
        · ipureintro; trivial
      wp_auto
      wp_apply wp_union wt we (branchOkL m tm.idx tm.thn).1 (branchOkL m tm.idx tm.els).1 $$ [] as %wu #Hwu
      · isplit
        · iexact Hwt
        · iexact Hwe
      wp_apply wp_slice_literal (V := wset)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hwc $Hl1] as %isl' ⟨#Hws', Hwc', -⟩
      · iexact Hws
      wp_for_post
      iframe
      iexists j + W64 1, op, isl', _,
        ims ++ [unionL (branchOkL m tm.idx tm.thn).1 (branchOkL m tm.idx tm.els).1]
      iframe
      isplit
      · iexact Hws'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hwo
        · iexact Hwu
      ipureintro; exact ⟨h2.1, h2.2, by rw [h1, hst, hFj]⟩
    have hFj : F (A (sint.nat j)) op = some ims := by
      rw [hF, hAj]; simp only [boStepL, Option.bind_some, if_neg Hk1, if_neg Hk2, if_neg Hif]
    wp_for_post
    iframe
    iexists j + W64 1, op, isl, ws, ims
    iframe
    isplit
    · iexact Hws
    isplit
    · iexact Hwo
    ipureintro; exact ⟨h2.1, h2.2, by rw [h1, hst, hFj]⟩
  have hle : ops.length ≤ sint.nat j := by word
  have hAl : A ops.length = some ims := by
    have h := Hj.2.2
    rw [hA] at h ⊢; simp only at h ⊢
    rw [List.take_of_length_le hle] at h; rw [List.take_length]; exact h
  have hok : ∀ w ∈ ims, WsOk w := hAok _ _ hAl
  rw [hfin, hAl]
  clear Hif
  ihave %Hwl := BigSepL2.bigSepL2_length $$ Hwo
  ihave %Hisl := ownSlice_len $$ Hws
  rename_i ivp
  irename : (ivp ↦ (zero_val w64) : IProp GF) => Hiv
  obtain ⟨N, hN⟩ : ∃ N, N = ims.length := ⟨_, rfl⟩
  have hNl : sint.nat isl.len = N := by rw [hN, ← Hwl]; exact Hisl.1.symm
  clear Hj hle
  ihave HI : (∃ (k iv : w64) (aw : wset),
      "i" ∷ i_ptr ↦ k ∗ "Hiv" ∷ ivp ↦ iv ∗ "all" ∷ all_ptr ↦ aw ∗
      "#Haw" ∷ wsetOwn aw ((ims.take (sint.nat k)).foldl unionL zW) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z isl.len ∧
        (List.range (sint.nat k)).any (fun i => rowBadL ims i N) = false⌝ : IProp GF) $$ [i Hiv all]
  · iexists W64 0, _, _
    iframe
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
    isplit
    · iapply wsetOwn_zero
    · ipureintro; refine ⟨by word, by word, ?_⟩; rfl
  wp_for HI
  wp_if_destruct
  · have Hbk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z isl.len := ⟨Hk.1, by simpa using Hif⟩
    clear Hif
    simp only [Hbk, _root_.and_self, ↓reduceIte]
    have hkN : sint.nat k < N := by word
    have hkI : sint.nat k < ims.length := by rw [← hN]; exact hkN
    have hkW : sint.nat k < ws.length := by rw [Hwl]; exact hkI
    list_elem ws (sint.nat k) as w
    list_elem ims (sint.nat k) as wm
    wp_apply wp_load_slice_index isl (sint.Z k) ws DFrac.discard w Hk.1 $$ [Hws] as -
    · isplit
      · iexact Hws
      · ipureintro; exact Hw_lookup
    ihave #Hwkm := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => wsetOwn (GF := GF) a b) Hw_lookup Hwm_lookup $$ Hwo
    ihave #Hwkp : w.puts' ↦*□ wm.puts $$ [Hwkm]
    · iunfold wsetOwn at Hwkm
      icases Hwkm with ⟨#H1, -, -⟩
      iexact H1
    ihave #Hwe := wset_elem_acc isl ws (sint.Z k) w Hk.1 Hw_lookup $$ Hws
    ihave #Hwp := wset_puts_acc isl ws (sint.Z k) w Hk.1 Hw_lookup $$ Hws
    have hgk : ims.getD (sint.nat k) zW = wm := by simp [List.getD_eq_getElem?_getD, Hwm_lookup]
    irename : (i_ptr ↦ (W64 0) : IProp GF) => Hmc
    irename : (j_ptr ↦ (zero_val w64) : IProp GF) => Hjv
    ihave HM : (∃ (l jv : w64),
        "Hmc" ∷ i_ptr ↦ l ∗ "Hjv" ∷ j_ptr ↦ jv ∗
        "%Hl" ∷ ⌜0 ≤ sint.Z l ∧ sint.Z l ≤ sint.Z isl.len ∧ rowBadL ims (sint.nat k) (sint.nat l) = false⌝ : IProp GF)
        $$ [Hmc Hjv]
    · iexists W64 0, _
      iframe
      ipureintro; refine ⟨by word, by word, ?_⟩; rfl
    wp_for HM
    wp_if_destruct
    · have Hbl : 0 ≤ sint.Z l ∧ sint.Z l < sint.Z isl.len := ⟨Hl.1, by simpa using Hif⟩
      clear Hif
      simp only [Hbl, _root_.and_self, ↓reduceIte]
      have hlN : sint.nat l < N := by word
      have hlI : sint.nat l < ims.length := by rw [← hN]; exact hlN
      have hlW : sint.nat l < ws.length := by rw [Hwl]; exact hlI
      list_elem ws (sint.nat l) as v
      list_elem ims (sint.nat l) as vm
      wp_apply wp_load_slice_index isl (sint.Z l) ws DFrac.discard v Hl.1 $$ [Hws] as -
      · isplit
        · iexact Hws
        · ipureintro; exact Hv_lookup
      have hgl : ims.getD (sint.nat l) zW = vm := by simp [List.getD_eq_getElem?_getD, Hvm_lookup]
      have hl1 : sint.nat (l + W64 1) = sint.nat l + 1 := by word
      have hl2 : 0 ≤ sint.Z (l + W64 1) ∧ sint.Z (l + W64 1) ≤ sint.Z isl.len := by constructor <;> word
      ihave #Hve := wset_elem_acc isl ws (sint.Z l) v Hl.1 Hv_lookup $$ Hws
      ihave #Hvm := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => wsetOwn (GF := GF) a b) Hv_lookup Hvm_lookup $$ Hwo
      have hvok : WsOk vm := hok vm (List.mem_of_getElem? Hvm_lookup)
      have hRl := Hl.2.2
      wp_if_destruct
      · subst Hif
        wp_for_post
        iframe
        iexists k + W64 1, _
        iframe
        ipureintro
        refine ⟨hl2.1, hl2.2, ?_⟩
        rw [hl1, rowBadL, rangeAny_succ, ← rowBadL, hRl]; simp
      have hkl : sint.nat k ≠ sint.nat l := by intro h; apply Hif; word
      clear Hif
      simp only [Hbk, _root_.and_self, ↓reduceIte]
      wp_auto
      ihave %Hpl := ownSlice_len $$ Hwkp
      irename : (i_ptr ↦ (W64 0) : IProp GF) => Hpc
      irename : (p_ptr ↦ (zero_val GoString) : IProp GF) => Hp
      ihave HP : (∃ (q : w64) (pv : GoString), "Hpc" ∷ i_ptr ↦ q ∗ "Hp" ∷ p_ptr ↦ pv ∗
          "%Hq" ∷ ⌜0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z w.puts'.len ∧
            (wm.puts.take (sint.nat q)).any (coversL vm) = false⌝ : IProp GF) $$ [Hpc Hp]
      · iexists W64 0, _
        iframe
        ipureintro; refine ⟨by word, by word, ?_⟩; rfl
      wp_for HP
      wp_if_destruct
      · have Hbq : 0 ≤ sint.Z q ∧ sint.Z q < sint.Z w.puts'.len := ⟨Hq.1, by simpa using Hif⟩
        clear Hif
        simp only [Hbq, _root_.and_self, ↓reduceIte]
        list_elem wm.puts (sint.nat q) as pk
        wp_apply wp_load_slice_index w.puts' (sint.Z q) wm.puts DFrac.discard pk Hq.1 $$ [Hwkp] as -
        · isplit
          · iexact Hwkp
          · ipureintro; exact Hpk_lookup
        simp only [Hbl, _root_.and_self, ↓reduceIte]
        wp_auto
        wp_method_call
        wp_auto
        wp_apply wp_covers v vm pk $$ []
        · isplit
          · iexact Hvm
          · ipureintro; exact hvok
        cases Hc : coversL vm pk
        · wp_auto
          wp_for_post
          iframe
          iexists q + W64 1, pk
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [show sint.nat (q + W64 1) = sint.nat q + 1 by word, List.take_add_one, Hpk_lookup]
          simp [List.any_append, Hq.2.2, Hc]
        · wp_auto
          wp_for_post
          wp_for_post
          wp_for_post
          have hpb : pairsBad ims = true :=
            pairsBad_of ims _ _ (sint.nat q) pk hkI hlI hkl (by rw [hgk]; exact Hpk_lookup) (by rw [hgl]; exact Hc)
          iapply HΦ
          simp only [boFin, hpb, ↓reduceIte]
          isplit
          · iapply wsetOwn_zero
          · ipureintro; trivial
      · have hq : wm.puts.length ≤ sint.nat q := by word
        have hq2 := Hq.2.2
        rw [List.take_of_length_le hq] at hq2
        wp_for_post
        iframe
        iexists l + W64 1, _
        iframe
        ipureintro
        refine ⟨hl2.1, hl2.2, ?_⟩
        rw [hl1, rowBadL, rangeAny_succ, ← rowBadL, hRl, hgk, hgl, hq2]; simp
    · have hlN : sint.nat l = N := by word
      have hrow : rowBadL ims (sint.nat k) N = false := by rw [← hlN]; exact Hl.2.2
      simp only [Hbk, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_apply wp_union aw w ((ims.take (sint.nat k)).foldl unionL zW) wm $$ [] as %aw' #Haw'
      · isplit
        · iexact Haw
        · iexact Hwkm
      wp_for_post
      iframe
      iexists k + W64 1, k, aw'
      iframe
      have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
      rw [hk1, List.take_add_one, Hwm_lookup]
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      isplit
      · iexact Haw'
      · ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [rangeAny_succ, Hk.2.2, hrow]
  · have hkN : sint.nat k = N := by word
    have hpb : pairsBad ims = false := by
      have h := Hk.2.2; rw [hkN] at h; rw [pairsBad_eq, ← hN]; exact h
    iapply HΦ
    simp only [boFin, hpb, Bool.false_eq_true, ↓reduceIte]
    rw [hkN, hN, List.take_length]
    isplit
    · iexact Haw
    · ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
