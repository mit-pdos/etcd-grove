/-
Lean-first (no Rocq counterpart).

The proof of `Gen` (`Spec/.../dist/leasetiming/Gen.lean`): `clampTTL` bounds `m`, `nk` and `w` are `max 1 nkeys` and
`max 0 maxWait` as unsigned numbers below `2^63`; the closure reads them (read-only once it is built), and `uniform`'s
bounds give the kind, the key index, the TTL and the wait their ranges.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.uniform
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL
public import Spec.strconv.Itoa
public import Perennial.Proof.github_com.goose_lang.primitive.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

set_option maxHeartbeats 1600000 in
theorem Gen.wp_proof (wp_uniform : uniform.spec (GF := GF) (hG := hG))
    (wp_clampTTL : clampTTL.spec (GF := GF) (hG := hG))
    (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG)) :
    Gen.spec (GF := GF) (hG := hG) := by
  intro pfx nkeys caches maxTTL maxWait
  wp_start as #Hpk
  ihave #Psc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  iapply wp_fupd
  (try wp_auto)
  wp_apply wp_clampTTL maxTTL as %m %Hm
  (try wp_auto)
  wp_if_destruct
  focus
    (try wp_auto)
    ihave nk : (∃ nkv : w64, nk_ptr ↦ nkv ∗
        ⌜uint.Z nkv = max 1 (sint.Z nkeys)⌝ : IProp GF) $$ [nk]
    · iexists _; iframe nk; ipureintro; word
  rotate_left
  focus
    (try wp_auto)
    ihave nk : (∃ nkv : w64, nk_ptr ↦ nkv ∗
        ⌜uint.Z nkv = max 1 (sint.Z nkeys)⌝ : IProp GF) $$ [nk]
    · iexists _; iframe nk; ipureintro; word
  rotate_left
  all_goals icases nk with ⟨%nkv, nk, %Hnk⟩
  all_goals wp_if_destruct
  all_goals (try wp_auto)
  all_goals ihave w : (∃ wv : w64, w_ptr ↦ wv ∗
        ⌜uint.Z wv = max 0 (sint.Z maxWait)⌝ : IProp GF) $$ [w]
  all_goals try (iexists _; iframe w; ipureintro; word)
  all_goals icases w with ⟨%wv, w, %Hw⟩
  all_goals (try wp_auto)
  all_goals ipersist caches
  all_goals ipersist pfx
  all_goals ipersist m
  all_goals ipersist nk
  all_goals ipersist w
  all_goals imodintro
  all_goals iapply HΦ
  all_goals iunfold perclient.genSpecId
  all_goals iintro %c
  all_goals imodintro
  all_goals iintro %Φ' %Hc HΦ'
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_auto)
  all_goals wp_apply wp_uniform _ (by word) as %k %Hk
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals wp_apply wp_uniform nkv (by word) as %i %Hi
  all_goals (try wp_auto)
  all_goals wp_apply wp_Itoa as %ks %Hks
  all_goals (try wp_auto)
  all_goals wp_apply wp_Itoa as %cs %Hcs
  all_goals (try wp_auto)
  all_goals wp_apply github_com.goose_lang.primitive.wp_RandomUint64 as %rnd _
  all_goals (try wp_auto)
  all_goals wp_apply wp_Itoa as %rs %Hrs
  all_goals (try wp_auto)
  all_goals wp_apply wp_uniform m (by word) as %t %Ht
  all_goals (try wp_auto)
  all_goals wp_apply wp_uniform (wv + W64 1) (by word) as %wt %Hwt
  all_goals (try wp_auto)
  all_goals iapply HΦ'
  all_goals imodintro
  all_goals unfold genOk
  all_goals ipureintro
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals unfold genIn kindOk
  all_goals refine ⟨?_, ⟨i, by word, by word, by simp only [Hks]⟩, ?_, by word, by word, by word, by word⟩
  all_goals try (have h1 : cs.length ≤ 66 := by rw [Hcs]; exact fmtInt_length_le _ _
                 have h2 : rs.length ≤ 66 := by rw [Hrs]; exact fmtInt_length_le _ _
                 first | omega | (simp only [List.length_append]; omega) | (simp; omega))
  all_goals simp only [decide_eq_true_eq]
  all_goals split
  all_goals word

end proof

end leasetiming
end EtcdGrove
end Perennial
