/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/osfs/envagree/Check.lean`: a non-empty
`os.Getenv("ETCD_NAME")` is listed by `os.Environ` as "ETCD_NAME=" and the value (`envOf_mem_envList`),
which the loop would have found.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.osfs.envagree
public import Spec.github_com.mit_pdos.etcd_grove.examples.osfs.envagree.Check
public import Spec.os.Environ
public import Spec.os.Getenv
public import Proof.os.PkgInit
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode github_com.mit_pdos.etcd_grove.examples.osfs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : envagree.Assumptions]

theorem envagree.Check.wp_proof
    (wp_Environ : os.Environ.spec (GF := GF) (hG := hG))
    (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG)) :
    envagree.Check.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX
  iintro %Φ ⟨#Hos, #Hstr⟩ HΦ
  wp_func_call
  wp_call
  ihave #Htl := os.testlog_of_isPkgInit $$ Hos
  try wp_auto
  wp_apply wp_Environ as %sl ⟨Hsl, -⟩
  have hmem := @envOf_mem_envList (Fs.fsEnviron (L := hG.goose_localGS)) go!"ETCD_NAME"
  generalize envList (Fs.fsEnviron (L := hG.goose_localGS)) = xs at hmem
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave IH : iprop(∃ (n : w64) (v : GoString), "i" ∷ i_ptr ↦ n ∗ "e" ∷ e_ptr ↦ v ∗ "Hsl" ∷ sl ↦* xs ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ xs.length ∧
        ∀ (k : Nat) (x : GoString), k < sint.nat n → xs[k]? = some x → ¬ go!"ETCD_" <+: x⌝) $$ [i e Hsl]
  · iexists W64 0, _
    iframe
    ipureintro
    exact ⟨by decide, by simp, fun k x hk => absurd hk (by simp)⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < xs.length := by word
    obtain ⟨e, He⟩ : ∃ e, xs[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
    simp only [show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨Hn.1, Hif⟩, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) xs _ e Hn.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact He
    try wp_auto
    wp_apply strings.wp_HasPrefix $$ [$Hstr]
    wp_if_destruct
    · wp_for_post
      iapply HΦ; itrivial
    · wp_for_post
      iframe
      iexists n + W64 1, e
      iframe
      ipureintro
      have h1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      refine ⟨by word, by word, fun k x hk hx => ?_⟩
      rw [h1] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact Hn.2.2 k x hk hx
      · rw [He] at hx; cases hx; assumption
  · have hall : ∀ x ∈ xs, ¬ go!"ETCD_" <+: x := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      exact Hn.2.2 k _ (by word) (List.getElem?_eq_getElem hk)
    wp_apply wp_Getenv $$ [$Htl]
    wp_if_destruct
    · iapply HΦ; itrivial
    · exact absurd (List.prefix_append_of_prefix (by decide)) (hall _ (hmem ‹_›))

end proof

end EtcdGrove
end Perennial
