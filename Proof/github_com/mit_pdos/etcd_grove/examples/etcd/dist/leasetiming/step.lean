/-
Lean-first (no Rocq counterpart).

The proof of `step`: `lookup`'s register holds the state's register of the key (`regsHold_lookup`);
each case is `regStep`'s, and `setReg` of the new register holds `setRegP`'s registers
(`regsHold_setReg`), whose state is `setR`'s (`absOf_setRegP`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.step
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.lookup
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.without

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- `ltStep` when the key's register steps to `R'`. -/
theorem ltStep_some (s : LtSt) (x : Input) (y : Output) (R' : Reg)
    (h : regStep (s x.Key') x y = some R') : ltStep s x y = some (setR s x.Key' R') := by
  simp [ltStep, h]

/-- `step`'s ending `return true, setReg(st, r)`, when the key's register steps to `R'`, which `r`
holds. -/
theorem wp_setReg_step (wp_setReg : setReg.spec (GF := GF) (hG := hG)) (sl : GoSlice)
    (rs : List reg) (ps : List (GoString × Reg)) (x : Input) (y : Output) (n : Nat) (r : reg)
    (R' : Reg) (hrl : rs.length ≤ n) (hpl : ∀ p ∈ ps, p.2.pend.length ≤ n) (hn : n + 1 < 2 ^ 63)
    (hR' : R'.pend.length ≤ n + 1)
    (hstep : ltStep (absOf ps) x y = some (setR (absOf ps) x.Key' R')) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
        sl ↦*□ rs ∗ regsHold rs ps ∗ regHold r (x.Key', R') }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg)) (Val #sl))
        (Val #r))
    {{ (out : GoSlice), RET #out;
        ∃ (rs' : List reg) (ps' : List (GoString × Reg)), out ↦* rs' ∗ regsHold rs' ps' ∗
        ⌜rs'.length ≤ n + 1 ∧ (∀ p ∈ ps', p.2.pend.length ≤ n + 1) ∧
          true = (ltStep (absOf ps) x y).isSome ∧
          ∀ s', ltStep (absOf ps) x y = some s' → absOf ps' = s'⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hs, #Hrs, #Hr⟩ HΦ
  wp_apply wp_setReg sl rs DFrac.discard r $$ [Hs] as %out ⟨-, Hout, -⟩
  · isplitl []
    · iexact Hs
    · ipureintro; omega
  ihave #Hn := regsHold_setReg rs ps r x.Key' R' $$ [Hrs Hr]
  · isplitl []
    · iexact Hrs
    · iexact Hr
  iapply HΦ
  iexists _, _
  isplitl [Hout]
  · iexact Hout
  isplitl []
  · iexact Hn
  ipureintro
  refine ⟨by have := setRegL_length rs r; omega,
    setRegP_pend ps x.Key' R' (n + 1) (fun p hp => by have := hpl p hp; omega) hR', by rw [hstep]; rfl,
    fun s' hs' => ?_⟩
  rw [hstep] at hs'
  rw [absOf_setRegP]
  exact Option.some.inj hs'

set_option hygiene false in
/-- `step`'s `return true, st`, when the key's register steps to itself. -/
local macro "ret_same" : tactic => `(tactic| (
  (try wp_auto)
  iapply HΦ
  iexists rs, ps
  isplitl []
  · iexact Hs
  isplitl []
  · iexact Hrs
  ipureintro
  exact ⟨by omega, fun p hp => by have := hpl p hp; omega, by rw [hsame h]; rfl,
    fun s' hs' => by rw [hsame h] at hs'; exact Option.some.inj hs'⟩))

theorem step.wp_proof (wp_lookup : lookup.spec (GF := GF) (hG := hG))
    (wp_setReg : setReg.spec (GF := GF) (hG := hG))
    (wp_without : without.spec (GF := GF) (hG := hG)) :
    step.spec (GF := GF) (hG := hG) := by
  intro sl rs ps x y n
  wp_start as ⟨#Hs, #Hrs, %Hb⟩
  ihave %Hl := ownSlice_len $$ Hs
  obtain ⟨hrl, hpl, hn⟩ := Hb
  have hR := absOf_pend ps x.Key' n hpl
  wp_auto
  wp_apply wp_lookup sl rs DFrac.discard x.Key' $$ [Hs] as %r ⟨-, %Hr⟩
  · iexact Hs
  subst Hr
  ihave ⟨%hrk, #Hpend⟩ := regsHold_lookup rs x.Key' ps $$ Hrs
  generalize lookupL rs x.Key' = r at hrk ⊢
  generalize hRdef : absOf ps x.Key' = R at hrk hR ⊢
  have hst : ∀ R', regStep R x y = some R' → ltStep (absOf ps) x y = some (setR (absOf ps) x.Key' R') :=
    fun R' h => ltStep_some _ x y R' (by rw [hRdef]; exact h)
  -- returning `st` unchanged, when the register steps to itself
  have hsame : regStep R x y = some R → ltStep (absOf ps) x y = some (absOf ps) := by
    intro h; rw [hst R h, ← hRdef, setR_self]
  ihave %Hpl := ownSlice_len $$ Hpend
  wp_if_destruct
  · -- `KGet`
    have hk0 := Hif
    cases hu : y.Unknown'
    · wp_auto
      wp_if_destruct
      · -- the value read is `cur`
        have h : regStep R x y = some R := by simp [regStep, hk0, hu, Hif, hrk.2]
        ret_same
      · have hne : ¬ y.Val' = R.cur := by rw [← hrk.2]; exact Hif
        wp_apply wp_without r.pend' R.pend DFrac.discard y.Val' $$ [Hpend] as %rest %found ⟨-, Hrest, -, %Hfound⟩
        · iexact Hpend
        subst Hfound
        cases hw : (withoutL y.Val' R.pend).2
        · -- not pending: refused
          wp_auto
          have h : regStep R x y = none := by simp [regStep, hk0, hu, hne, hw]
          iapply HΦ
          iexists rs, ps
          isplitl []
          · iexact Hs
          isplitl []
          · iexact Hrs
          ipureintro
          refine ⟨by omega, fun p hp => by have := hpl p hp; omega, ?_, ?_⟩
          · simp [ltStep, hRdef, h]
          · intro s' hs'; simp [ltStep, hRdef, h] at hs'
        · -- a pending write takes effect
          wp_auto
          ipersist Hrest
          have h : regStep R x y = some ⟨y.Val', (withoutL y.Val' R.pend).1⟩ := by
            simp [regStep, hk0, hu, hne, hw]
          ihave #Hr' : regHold ⟨r.key', y.Val', rest⟩ (x.Key', ⟨y.Val', (withoutL y.Val' R.pend).1⟩) $$ [Hrest]
          · iunfold regHold
            isplitr
            · ipureintro; exact ⟨hrk.1, rfl⟩
            · iexact Hrest
          wp_apply +noauto (wp_setReg_step wp_setReg sl rs ps x y n _ _ hrl hpl hn
            (by have := withoutL_length y.Val' R.pend; simp only; omega) (hst _ h)) $$ []
            as %out ⟨%rs', %ps', Hout, #Hn, %Hp⟩
          · isplitl []
            · iexact Hs
            isplitl []
            · iexact Hrs
            · iexact Hr'
          ipersist Hout
          (try wp_auto)
          iapply HΦ
          iexists rs', ps'
          isplitl []
          · iexact Hout
          isplitl []
          · iexact Hn
          ipureintro; exact Hp
    · -- unknown
      wp_auto
      have h : regStep R x y = some R := by simp [regStep, hk0, hu]
      ret_same
  · have hk0 := Hif
    wp_if_destruct
    · -- `KPut`
      have hk1 := Hif
      have hk01 : ¬ x.Kind' = W64 0 := hk0
      cases hu : y.Unknown'
      · wp_auto
        wp_if_destruct
        · -- applied
          have h : regStep R x y = some ⟨x.Val', R.pend⟩ := by
            simp [regStep, hk01, hk1, hu, Hif]
          ihave #Hr' : regHold ⟨r.key', x.Val', r.pend'⟩ (x.Key', ⟨x.Val', R.pend⟩) $$ []
          · iunfold regHold
            isplitr
            · ipureintro; exact ⟨hrk.1, rfl⟩
            · iexact Hpend
          wp_apply +noauto (wp_setReg_step wp_setReg sl rs ps x y n _ _ hrl hpl hn
            (by simp only; omega) (hst _ h)) $$ []
            as %out ⟨%rs', %ps', Hout, #Hn, %Hp⟩
          · isplitl []
            · iexact Hs
            isplitl []
            · iexact Hrs
            · iexact Hr'
          ipersist Hout
          (try wp_auto)
          iapply HΦ
          iexists rs', ps'
          isplitl []
          · iexact Hout
          isplitl []
          · iexact Hn
          ipureintro; exact Hp
        · -- refused, or another event
          have h : regStep R x y = some R := by
            rw [regStep, if_neg hk01, if_pos hk1, hu]; simp only [Bool.false_eq_true, ↓reduceIte, Hif]
          ret_same
      · -- unknown outcome: pending
        (try wp_auto)
        have hlen : sint.Z r.pend'.len + 1 < 2 ^ 63 := by
          have : (R.pend.length : Int) = sint.Z r.pend'.len := by rw [Hpl.1]; word
          omega
        wp_apply wp_slice_make3 (V := GoString) (W64 0) (r.pend'.len + W64 1) ⟨by word, by word⟩
          as %p0 ⟨Hp0, Hp0cap, -⟩
        rw [List.replicate_zero]
        (try wp_auto)
        wp_apply wp_slice_append $$ [$Hp0 $Hp0cap $Hpend] as %p1 ⟨Hp1, Hp1cap, -⟩
        (try wp_auto)
        wp_apply wp_slice_literal (l := [x.Val'])
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl1, _⟩
        wp_apply wp_slice_append $$ [$Hp1 $Hp1cap $Hl1] as %p2 ⟨Hp2, -, -⟩
        (try wp_auto)
        ipersist Hp2
        simp only [List.nil_append] at *
        have h : regStep R x y = some ⟨R.cur, R.pend ++ [x.Val']⟩ := by
          simp [regStep, hk01, hk1, hu]
        ihave #Hr' : regHold ⟨r.key', r.cur', p2⟩ (x.Key', ⟨R.cur, R.pend ++ [x.Val']⟩) $$ []
        · iunfold regHold
          isplitr
          · ipureintro; exact ⟨hrk.1, hrk.2⟩
          · iexact Hp2
        wp_apply +noauto (wp_setReg_step wp_setReg sl rs ps x y n _ _ hrl hpl hn
          (by simp only [List.length_append, List.length_singleton]; omega) (hst _ h)) $$ []
          as %out ⟨%rs', %ps', Hout, #Hn, %Hp⟩
        · isplitl []
          · iexact Hs
          isplitl []
          · iexact Hrs
          · iexact Hr'
        ipersist Hout
        (try wp_auto)
        iapply HΦ
        iexists rs', ps'
        isplitl []
        · iexact Hout
        isplitl []
        · iexact Hn
        ipureintro; exact Hp
    · -- another operation
      have h : regStep R x y = some R := by rw [regStep, if_neg hk0, if_neg Hif]
      ret_same

end proof

end leasetiming
end EtcdGrove
end Perennial
