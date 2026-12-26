/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/etcdEnvSet.lean`. The loop has seen no entry that starts with `ETCD_`; a variable that
is not empty has its entry `name=value` in the list (`envOf_mem_envList`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.etcdEnvSet
public import Spec.os.Environ
public import Perennial.Spec.strings.HasPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem etcdEnvSet.wp_proof
    (wp_Environ : os.Environ.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG)) :
    etcdEnvSet.spec (GF := GF) (hG := hG) := by
  intro _ _ _
  have hE := @wp_Environ ‹_› ‹_› ‹_›
  wp_start
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply hE as %sl ⟨Hsl, -, -⟩
  have hclean : (∀ x ∈ envList (Fs.fsEnviron (L := hG.goose_localGS)), ¬ go!"ETCD_" <+: x) →
      Fs.EnvIs (L := hG.goose_localGS) (fun e => ∀ n : GoString, go!"ETCD_" <+: n → e n = []) := by
    intro h
    refine Fs.envIs_of ?_
    intro n hn
    apply Classical.byContradiction
    intro hne
    exact h _ (envOf_mem_envList (l := Fs.fsEnviron (L := hG.goose_localGS)) hne) (hn.trans (List.prefix_append _ _))
  generalize envList (Fs.fsEnviron (L := hG.goose_localGS)) = env at hclean ⊢
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  ihave HI : ∃ (i : w64) (e0 : GoString), "i" ∷ i_ptr ↦ i ∗ "e" ∷ e_ptr ↦ e0 ∗ "Hsl" ∷ sl ↦* env ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧ ∀ x ∈ env.take (sint.nat i), ¬ go!"ETCD_" <+: x⌝ $$ [i e Hsl]
  · iexists (W64 0), _
    iframe
    ipureintro
    exact ⟨by decide, Hsl.2, by intro x hx; exact absurd hx (by rw [show sint.nat (W64 0) = 0 from rfl]; simp)⟩
  wp_for HI
  have hni : (sint.nat i : Int) = sint.Z i := by word
  wp_if_destruct
  rotate_left
  · iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iunfold etcdEnvClean
    ipureintro
    apply hclean
    intro x hx
    exact Hi.2.2 x (by rw [List.take_of_length_le (by word)]; exact hx)
  obtain ⟨x, hx⟩ : ∃ x, env[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem (by word)⟩
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index sl (sint.Z i) env _ x (by word) $$ [Hsl] as Hsl
  · iframe Hsl
    ipureintro; exact hx
  wp_apply wp_HasPrefix
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    simp only [↓reduceIte]
    itrivial
  · wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one, hx]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact Hi.2.2 y hy
    · rw [show y = x by simpa using hy]; exact Hif

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
