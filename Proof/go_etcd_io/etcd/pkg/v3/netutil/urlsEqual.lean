/-
The proof of `netutil.urlsEqual(ctx, lg, a, b)` (`pkg/netutil/netutil.go:147-179`) on two slices of the same list of at
most one URL: the length check, `sort.Sort` of each (at most one element: `sort.Sort.specShort`), the comparison loop
(`urlsHostNormalizedEqual` of each pair, true), `(true, nil)`. Lean-first (m1-adv, 2026-12-11).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.urlsEqual
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.urlsHostNormalizedEqual
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__Len
public import Spec.sort.Sort

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

theorem netutil.urlsEqual.wp_proof
    (hSort : sort.«Sort».specShort (GF := GF) (hG := hG))
    (hLen : types.URLs.Len.spec (GF := GF) (hG := hG))
    (hEq : netutil.urlsHostNormalizedEqual.spec (GF := GF) (hG := hG)) :
    netutil.urlsEqual.spec (GF := GF) (hG := hG) := by
  intro ctx lg sa sb uvs hlen hhost
  wp_start as ⟨Ha, Hb⟩
  ihave #Hsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave %Hal := ownSlice_len _ _ _ $$ Ha
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hab : sa.len = sb.len := by
    obtain ⟨h1, h3⟩ := Hal; obtain ⟨h2, h4⟩ := Hbl
    word
  wp_auto
  wp_if_destruct
  all_goals try (exfalso; exact Hif hab)
  -- `sort.Sort(types.URLs(a))`, `sort.Sort(types.URLs(b))`: at most one element
  have hn : sint.Z (W64 (uvs.length : Int)) ≤ 1 := by word
  wp_apply (hSort ⟨go_etcd_io.etcd.client.pkg.v3.types.URLs.ty, #sa⟩ iprop(sa ↦* uvs)
      (W64 uvs.length) hn) $$ [Ha] as Ha
  · iframe #
    isplitl []
    · iintro !> %Φ' !> Hs HΦ'
      wp_apply hLen $$ [Hs] as Hs
      · iframe #; iexact Hs
      iapply HΦ' $$ Hs
    iexact Ha
  wp_apply (hSort ⟨go_etcd_io.etcd.client.pkg.v3.types.URLs.ty, #sb⟩ iprop(sb ↦* uvs)
      (W64 uvs.length) hn) $$ [Hb] as Hb
  · iframe #
    isplitl []
    · iintro !> %Φ' !> Hs HΦ'
      wp_apply hLen $$ [Hs] as Hs
      · iframe #; iexact Hs
      iapply HΦ' $$ Hs
    iexact Hb
  (try wp_auto)
  -- `for i := range a { if !urlsHostNormalizedEqual(a[i], b[i]) { needResolve = true; break } }`
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HF : (∃ (k iv : w64),
      "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "needResolve" ∷ needResolve_ptr ↦ false ∗
      "Ha" ∷ sa ↦* uvs ∗ "Hb" ∷ sb ↦* uvs ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sa.len⌝ : IProp GF)
    $$ [i Hiu needResolve Ha Hb]
  · iexists W64 0, _
    iframe
    ipureintro
    exact ⟨by decide, Hal.2⟩
  wp_for HF
  obtain ⟨Hk1, Hk2⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sa.len := ⟨Hk1, Hif⟩
    have Hbb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sb.len := by rw [← hab]; exact Hb
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem uvs (sint.nat k) as u
    wp_apply (wp_load_slice_index sa (sint.Z k) uvs (DFrac.own 1) u Hk1) $$ [Ha] as Ha
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    (try simp only [Hb, _root_.and_self, ↓reduceIte])
    wp_apply (wp_load_slice_index sa (sint.Z k) uvs (DFrac.own 1) u Hk1) $$ [Ha] as Ha
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    (try simp only [Hbb, _root_.and_self, ↓reduceIte])
    wp_apply (wp_load_slice_index sb (sint.Z k) uvs (DFrac.own 1) u Hk1) $$ [Hb] as Hb
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    wp_apply (hEq u (hhost u (List.mem_of_getElem? Hu_lookup)))
    (try wp_auto)
    wp_for_post
    iframe
    iexists k + W64 1, k
    iframe
    ipureintro
    constructor <;> word
  · (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
