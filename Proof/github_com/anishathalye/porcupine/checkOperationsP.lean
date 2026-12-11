/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/anishathalye/porcupine/checkOperationsP.lean`: `checkOperations.lean`'s
for a model with a `Partition` (`isModelP`): the parts `partSpec` returns, each one's entries by
`makeEntries` (the loop: the first `j` slots of `l` hold the entries of the first `j` parts, the
rest are `nil`), then `checkParallel`, whose `Illegal` says some part is not linearizable, so
neither is the history (`partSpec`).
-/
module

public import Spec.github_com.anishathalye.porcupine.checkOperationsP
public import Spec.github_com.anishathalye.porcupine.checkParallel
public import Spec.github_com.anishathalye.porcupine.makeEntries
public import Spec.github_com.anishathalye.porcupine.fillDefaultP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace porcupine

open Iris Iris.BI Iris.ProofMode github_com.anishathalye.porcupine
  github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.anishathalye.porcupine.Assumptions]

/-- The `k`-th slot of `l` once filled: the entries of the `k`-th part. -/
def doneSlot {σ : Type} (S : ModelSpec GF σ) (parts : List (List Operation)) (k : Nat)
    (e : GoSlice) : IProp GF :=
  iprop(∃ (p : List Operation) (es : List entry),
    ⌜parts[k]? = some p ∧ EntriesFor (histOf p) es ∧ HistOk p⌝ ∗ e ↦*□ es ∗ opsIoOk S p)

instance doneSlot_persistent {σ : Type} (S : ModelSpec GF σ) (parts : List (List Operation))
    (k : Nat) (e : GoSlice) : Persistent (doneSlot S parts k e) := by
  unfold doneSlot; infer_instance

theorem checkOperations.wp_proofP
    (wp_fillDefault : fillDefault.specP (GF := GF) (hG := hG))
    (wp_makeEntries : makeEntries.spec (GF := GF) (hG := hG))
    (wp_checkParallel : checkParallel.spec (GF := GF) (hG := hG)) :
    checkOperations.specP (GF := GF) (hG := hG) := by
  intro σ S m sl ops dq verbose dur
  wp_start as ⟨#Hcci, #Hm, Hsl, #Hio, %Hops⟩
  wp_auto
  wp_apply wp_fillDefault σ S m $$ [$Hm] as %m' ⟨#Hmf, #Hpart⟩
  iunfold partSpec at Hpart
  wp_apply Hpart $$ [$Hsl $Hio] as %psl ⟨%psls, %parts, Hpsl, Hsl, %Hpp, Hparts⟩
  · ipureintro; exact Hops
  obtain ⟨Hplen, HpOk, HpLin, HpLen32⟩ := Hpp
  ihave %Hpsllen := ownSlice_len _ _ _ $$ Hpsl
  wp_apply wp_slice_make2 (V := GoSlice) psl.len as %lsl ⟨Hlsl, -⟩
  · ipureintro; word
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  have Hn : sint.nat psl.len = psls.length := Hpsllen.1.symm
  ihave HI : (∃ (j gv : w64) (sh : GoSlice) (done : List GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ gv ∗ "subhistory" ∷ subhistory_ptr ↦ sh ∗
      "Hlsl" ∷ lsl ↦* (done ++ List.replicate (psls.length - done.length) (zero_val GoSlice)) ∗
      "Hpsl" ∷ psl ↦* psls ∗
      "Hparts" ∷ ([∗list] i ↦ s ∈ psls, ∃ p, ⌜parts[i]? = some p⌝ ∗ s ↦* p ∗ opsIoOk S p) ∗
      "%Hj" ∷ ⌜sint.Z j = done.length ∧ done.length ≤ psls.length⌝ ∗
      "#Hdone" ∷ ([∗list] k ↦ e ∈ done, doneSlot S parts k e) : IProp GF)
    $$ [i gi subhistory Hlsl Hpsl Hparts]
  · iexists W64 0, zero_val w64, zero_val GoSlice, []
    rw [Hn]
    iframe
    isplitr
    · ipureintro; simp
    · iapply BigSepL.bigSepL_nil.2; iempintro
  wp_for HI
  wp_if_destruct
  · -- a part left: its entries
    have hif : sint.Z j < sint.Z psl.len := by
      revert Hif; by_cases h : sint.Z j < sint.Z psl.len <;> simp [h]
    have hlt : done.length < psls.length := by obtain ⟨h1, h2⟩ := Hpsllen; word
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z psl.len := ⟨by word, hif⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    obtain ⟨s, hs⟩ : ∃ s, psls[done.length]? = some s :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    wp_apply wp_load_slice_index psl (sint.Z j) psls _ s hb.1 $$ [Hpsl] as Hpsl
    · iframe; ipureintro; rw [show (sint.Z j).toNat = done.length by word]; exact hs
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF)
        (Φ := fun i s => iprop(∃ p, ⌜parts[i]? = some p⌝ ∗ s ↦* p ∗ opsIoOk S p)) hs).1 $$ Hparts with ⟨⟨%p, %Hp, Hs, #Hpio⟩, Hparts⟩
    have HpH : HistOk p := HpOk p (List.mem_of_getElem? Hp)
    wp_apply wp_makeEntries s p (DFrac.own 1) HpH $$ [$Hs] as %esl ⟨%es, Hesl, %Hes, Hs⟩
    ipersist Hesl
    ihave Hparts := Hparts $$ %s [Hs]
    · iexists p; iframe; iframe #; ipureintro; exact Hp
    have hset : psls.set done.length s = psls := by
      apply List.ext_getElem?; intro n
      rw [List.getElem?_set]
      split
      · rename_i h; subst h; rw [hs]
      · rfl
    rw [hset]
    ihave %Hllen := ownSlice_len _ _ _ $$ Hlsl
    have hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z lsl.len := ⟨by word, by simp at Hllen; have := Hj.1; word⟩
    simp only [hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index lsl (sint.Z j) _ esl $$ [Hlsl] as Hlsl
    · iframe; ipureintro; simp; omega
    have hj1 : sint.Z (j + W64 1) = done.length + 1 := by
      obtain ⟨hj0, -⟩ := Hj; obtain ⟨hp1, hp2⟩ := Hpsllen; word
    wp_for_post
    iframe
    iexists j + W64 1, j, s, done ++ [esl]
    have hset : (done ++ List.replicate (psls.length - done.length) (zero_val GoSlice)).set
        (sint.Z j).toNat esl =
        (done ++ [esl]) ++ List.replicate (psls.length - (done ++ [esl]).length) (zero_val GoSlice) := by
      rw [show (sint.Z j).toNat = done.length by omega, List.set_append_right _ _ (by omega),
        Nat.sub_self, show psls.length - done.length = (psls.length - (done.length + 1)) + 1 by omega,
        List.replicate_succ, List.set_cons_zero]
      simp
    rw [hset]
    iframe
    isplitr
    · ipureintro; simp only [List.length_append, List.length_singleton]; exact ⟨by rw [hj1]; push_cast; rfl, by omega⟩
    · iapply BigSepL.bigSepL_snoc.2
      iframe #
      unfold doneSlot
      iexists p, es
      iframe #
      ipureintro; exact ⟨Hp, Hes, HpH⟩
  · -- every part's entries: the check
    have hif : ¬ sint.Z j < sint.Z psl.len := by
      revert Hif; by_cases h : sint.Z j < sint.Z psl.len <;> simp [h]
    have hdone : done.length = psls.length := by obtain ⟨h1, h2⟩ := Hpsllen; word
    rw [hdone, Nat.sub_self, List.replicate_zero, List.append_nil]
    ipersist Hlsl
    wp_apply wp_checkParallel σ S m' lsl done (parts.map histOf) verbose dur
        (by simp; omega) (by simp; omega) $$ [] as %r %info ⟨%Hr, -⟩
    · iframe #
      iapply BigSepL.bigSepL_mono ?_ $$ Hdone
      intro k e _
      iintro #H
      iunfold doneSlot at H
      icases H with ⟨%p, %es, %Hk, #He, #Hpio⟩
      iexists histOf p, es
      have hh : (histOf p).length < (2 : Int) ^ 60 := by
        have := Hk.2.2.1; simp only [histOf, List.length_map]; omega
      iframe #
      isplitr
      · ipureintro; exact ⟨by simp [Hk.1], Hk.2.1, hh⟩
      · have Hhio : histIoOk S (histOf p) = opsIoOk S p := by
          simp only [histIoOk, histOf, opsIoOk, BigSepL.bigSepL_map]; rfl
        rw [Hhio]; iexact Hpio
    iapply HΦ
    ipureintro
    rcases Hr with ⟨rfl, -⟩ | ⟨rfl, Hn⟩ | ⟨rfl, Hd⟩
    · left; rfl
    · right; left
      refine ⟨rfl, fun Hl => Hn ?_⟩
      intro h hh
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
      exact HpLin Hl p hp
    · right; right; exact ⟨rfl, Hd⟩

end proof

end porcupine
end EtcdGrove
end Perennial
