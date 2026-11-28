/-
Proof of `Spec/.../mvcc/generation__walk.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.generation__walk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.generation.walk.wp_proof : mvcc.generation.walk.spec (GF := GF) (hG := hG) := by
  intro LP g gv gm dq f p R Q
  wp_start as ⟨Hgv, Hgm, #Hf, HR⟩
  iunfold mvcc.ownGen at Hgm
  icases Hgm with ⟨%Hfields, %rls, %Hrls, %HrlP, Hrevs, Hcap⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hrevs
  rw [mvcc.rls_length Hrls] at Hlen
  icases mvcc.gen_split _ _ _ $$ Hgv with ⟨Hver, Hcreated, Hrevsf, %Hg⟩
  wp_auto
  -- `slice.forRange` has its own counter (`i_ptr`); the Go `i` (`igo`) is assigned `$key`
  rename_i igo
  irename : (igo ↦ zero_val w64 : IProp GF) => Higo
  ihave IH : iprop(∃ (n k : w64),
      "i" ∷ i_ptr ↦ n ∗
      "Higo" ∷ igo ↦ k ∗
      "HR" ∷ R ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ gm.revs.length ∧
        ∀ (j : Nat) (hj : j < gm.revs.length), gm.revs.length - sint.nat n ≤ j →
          p (gm.revs[j]'hj) = true⌝) $$ [i Higo HR]
  · iexists W64 0, _
    iframe i Higo HR
    ipureintro
    refine ⟨by word, by word, ?_⟩
    intro j hj h
    rw [show sint.nat (W64 0) = 0 by rfl] at h
    omega
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < gm.revs.length := by word
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z gv.revs'.len := ⟨Hn.1, Hif⟩
    simp only [Hbnd, and_self, ↓reduceIte]
    -- the range value (unused): the element at `n`
    obtain ⟨e, He⟩ : ∃ e, gm.revs[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have He' : (List.map mvcc.revVal gm.revs)[(sint.Z n).toNat]? = some (mvcc.revVal e) := by
      rw [List.getElem?_map]; show (gm.revs[sint.nat n]?).map _ = _; rw [He]; rfl
    obtain ⟨rl0, Hrl0, -⟩ := mvcc.rls_get Hrls He'
    wp_apply wp_load_slice_index gv.revs' (sint.Z n) _ dq rl0 Hn.1 $$ [Hrevs] as Hrevs
    · iframe; ipureintro; exact Hrl0
    -- `g.revs[l-i-1]`: the element at `len - n - 1`
    have Hj : sint.Z (gv.revs'.len - n - W64 1) = (gm.revs.length - sint.nat n - 1 : Nat) := by word
    have Hbnd2 : 0 ≤ sint.Z (gv.revs'.len - n - W64 1) ∧
        sint.Z (gv.revs'.len - n - W64 1) < sint.Z gv.revs'.len := by word
    simp only [Hbnd2, and_self, ↓reduceIte]
    have Hjlt : gm.revs.length - sint.nat n - 1 < gm.revs.length := by omega
    obtain ⟨e1, He1⟩ : ∃ e1, gm.revs[gm.revs.length - sint.nat n - 1]? = some e1 :=
      ⟨_, List.getElem?_eq_getElem Hjlt⟩
    have He1' : (List.map mvcc.revVal gm.revs)[(sint.Z (gv.revs'.len - n - W64 1)).toNat]? =
        some (mvcc.revVal e1) := by
      rw [Hj, List.getElem?_map]; show (gm.revs[gm.revs.length - sint.nat n - 1]?).map _ = _
      rw [He1]; rfl
    obtain ⟨rl1, Hrl1, Hrl1v⟩ := mvcc.rls_get Hrls He1'
    icases ownSlice_elem_acc (sint.Z (gv.revs'.len - n - W64 1)) _ gv.revs' dq _ Hbnd2.1 Hrl1 $$ Hrevs
      with ⟨Hel, Hback⟩
    icases mvcc.rl_split1 _ _ _ $$ Hel with ⟨HR1, HL1, %Hlnn⟩
    wp_auto
    ihave Hel := mvcc.rl_combine1 _ _ dq Hlnn $$ [HR1 HL1]
    · iframe HR1 HL1
    ispecialize Hback $$ %_ Hel
    rw [mvcc.set_same Hrl1, Hrl1v]
    irename Hback => Hrevs
    iunfold mvcc.walkFnSpecR at Hf
    ihave #Hfr := Hf $$ %(mvcc.revVal e1)
    wp_apply Hfr $$ [$HR] as HR
    rcases Bool.eq_false_or_eq_true (p e1) with hp | hp
    rotate_left
    · -- `f` returned false: this is the position
      simp only [mvcc.revOf_revVal, hp, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have Hw : mvcc.genWalk gm.revs p = ((gm.revs.length - sint.nat n - 1 : Nat) : Int) := by
        apply mvcc.genWalk_eq_some _ Hjlt
        · rw [(List.getElem?_eq_some_iff.1 He1).2]; exact hp
        · intro k hk hgt
          exact Hn.2.2 k hk (by omega)
      wp_for_post
      have Hpost : mvcc.walkPost (GF := GF) gm.revs p R Q = Q e1 := by
        unfold mvcc.walkPost
        rw [Hw]; simp only [show ((gm.revs.length - sint.nat n - 1 : Nat) : Int) ≠ -1 by omega, ↓reduceIte]
        congr 1
        rw [show ((gm.revs.length - sint.nat n - 1 : Nat) : Int).toNat =
          gm.revs.length - sint.nat n - 1 by omega, List.getD_eq_getElem?_getD, He1]; rfl
      rw [show W64 (mvcc.genWalk gm.revs p) = gv.revs'.len - n - W64 1 by rw [Hw]; word, Hpost]
      iapply HΦ
      isplitl [Hver Hcreated Hrevsf]
      · iapply mvcc.gen_combine _ _ _ Hg; iframe Hver Hcreated Hrevsf
      iframe HR
      iunfold mvcc.ownGen
      iframe Hrevs Hcap
      ipureintro; exact ⟨Hfields, Hrls, HrlP⟩
    · -- `f` returned true: on to the next
      simp only [mvcc.revOf_revVal, hp, ↓reduceIte]
      wp_auto
      wp_for_post
      iframe
      iexists n + W64 1, n
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro j hj hle
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word] at hle
      by_cases hjn : j = gm.revs.length - sint.nat n - 1
      · subst hjn
        rw [(List.getElem?_eq_some_iff.1 He1).2]; exact hp
      · exact Hn.2.2 j hj (by omega)
  · -- the loop is done: every revision passed
    have Hall : ∀ r ∈ gm.revs, p r = true := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
      exact Hn.2.2 j hj (by word)
    have Hpost : mvcc.walkPost (GF := GF) gm.revs p R Q = R := by
      unfold mvcc.walkPost; rw [mvcc.genWalk_eq_none Hall]; rfl
    rw [mvcc.genWalk_eq_none Hall, ← mvcc.genWalk_eq_none (p := p) Hall, Hpost,
      mvcc.genWalk_eq_none Hall]
    iapply HΦ
    isplitl [Hver Hcreated Hrevsf]
    · iapply mvcc.gen_combine _ _ _ Hg; iframe Hver Hcreated Hrevsf
    iframe HR
    iunfold mvcc.ownGen
    iframe Hrevs Hcap
    ipureintro; exact ⟨Hfields, Hrls, HrlP⟩

end proof

end EtcdGrove
end Perennial
