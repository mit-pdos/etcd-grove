/-
The proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/compactor/CheckLog.lean`. Lean-first.

The samples loop keeps `MonoFrom last (drop i samples) stopped`; the rest is `LogOk`'s conjuncts, with
`ParseInt` reading `FormatInt(c, 10)` back.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.CheckLog
public import Spec.strconv.ParseInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI

theorem MonoFrom_drop (a : Int) (rs : List w64) (s : w64) (n : Nat) (r : w64) (hr : rs[n]? = some r)
    (h : MonoFrom a (rs.drop n) s) : a ≤ sint.Z r ∧ MonoFrom (sint.Z r) (rs.drop (n + 1)) s := by
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 hr).1] at h
  have hr' := (List.getElem?_eq_some_iff.1 hr).2
  rw [hr'] at h
  exact h

theorem MonoFrom_end (a : Int) (rs : List w64) (s : w64) (h : MonoFrom a (rs.drop rs.length) s) :
    a ≤ sint.Z s := by
  rw [List.drop_length] at h
  exact h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

theorem CheckLog.wp_proof
    (wp_ParseInt : EtcdGrove.strconv.ParseInt.spec (GF := GF) (hG := hG)) :
    CheckLog.spec (GF := GF) (hG := hG) := by
  intro v m hok
  wp_start as ⟨Hlt, #Hlog⟩
  iunfold logAt at Hlog
  icases Hlog with ⟨#Hsl, %Hv⟩
  obtain ⟨hst, hg1, hr1, hhk, hval, hg2, hr2⟩ := Hv
  obtain ⟨hmono, hget1, hkey⟩ := hok
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  (try wp_auto)
  ihave IH : (∃ (n lst rv : w64), "i" ∷ i_ptr ↦ n ∗ "last" ∷ last_ptr ↦ lst ∗ "r" ∷ r_ptr ↦ rv ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.Samples'.len ∧
        MonoFrom (sint.Z lst) (m.samples.drop (sint.nat n)) m.stopped⌝ : IProp GF) $$ [i last r]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨by decide, by word, ?_⟩
    have h0 : sint.Z (zero_val w64) = 0 := by decide
    have h1 : sint.nat (W64 0) = 0 := by decide
    rw [h0, h1, List.drop_zero]; exact hmono
  wp_for IH
  wp_if_destruct
  · obtain ⟨hn0, hnl, hm⟩ := Hn
    have hs : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    have hlt : (sint.Z n).toNat < m.samples.length := by
      rw [Hlen.1]; show (sint.Z n).toNat < (sint.Z v.Samples'.len).toNat; omega
    have hr : m.samples[(sint.Z n).toNat]? = some m.samples[(sint.Z n).toNat] :=
      List.getElem?_eq_getElem hlt
    have hb : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z v.Samples'.len := ⟨hn0, Hif⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index v.Samples' (sint.Z n) m.samples DFrac.discard _ hn0 $$ [Hsl] as -
    · iframe Hsl; ipureintro; exact hr
    (try wp_auto)
    have hm' := MonoFrom_drop _ _ _ _ _ hr hm
    have hnot : ¬ (sint.Z m.samples[(sint.Z n).toNat] < sint.Z lst) := by omega
    simp only [hnot, decide_false]
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    have hs' : sint.nat (n + W64 1) = (sint.Z n).toNat + 1 := by
      show (sint.Z (n + W64 1)).toNat = _; rw [hs]; omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hs']; exact hm'.2
  · obtain ⟨hn0, hnl, hm⟩ := Hn
    have hneq : sint.nat n = m.samples.length := by
      rw [Hlen.1]; show (sint.Z n).toNat = (sint.Z v.Samples'.len).toNat; omega
    rw [hneq] at hm
    have hm2 : sint.Z lst ≤ sint.Z m.stopped := MonoFrom_end _ _ _ hm
    have hnot : ¬ (sint.Z v.Stopped' < sint.Z lst) := by rw [hst]; omega
    simp only [hnot, decide_false]
    (try wp_auto)
    cases hgv : v.Get1'
    · (try wp_auto)
      iapply HΦ; iframe Hlt
    (try wp_auto)
    have hg : m.get1 = true := by rw [← hg1]; exact hgv
    have hnot2 : ¬ (sint.Z v.Rev1' < sint.Z v.Stopped') := by
      rw [hst, hr1]; have := hget1 hg; omega
    simp only [hnot2, decide_false]
    (try wp_auto)
    cases hkv : v.HasKey'
    · (try wp_auto)
      iapply HΦ; iframe Hlt
    obtain ⟨c, hc, hc2⟩ := hkey (by rw [← hhk]; exact hkv)
    (try wp_auto)
    rw [hval, hc]
    ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
    · iPkgInit
    wp_apply (wp_ParseInt (fmtInt c (W64 10)) (W64 10) (W64 64) (by word) (by word) (by word) (by word))
      as %pv %err2 %Hp
    obtain ⟨rfl, rfl⟩ := Hp c rfl rfl rfl
    (try wp_auto)
    cases hg2v : v.Get2'
    · (try wp_auto)
      iapply HΦ; iframe Hlt
    have hnot3 : ¬ (sint.Z v.Rev2' < sint.Z pv) := by
      rw [hr2]; have := hc2 (by rw [← hg2]; exact hg2v); omega
    (try wp_auto)
    simp only [hnot3, decide_false]
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end k8s_compactor
end EtcdGrove
end Perennial
