/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/RunKV.lean`. Lean-first; N7-kv;
etcd-grove#100.

`OP` splits into `Orch`'s precondition and the raw read's (`hsplit`); `ready()`; `Orch` (never `Illegal`);
`outsideNamespace(eps)`, which returns `(0, true)` or `(_, false)`, so the check `ok && n != 0` is false;
then `ended`/`checked`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKV
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrchWith
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.outsideNamespace
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : client.Assumptions]

theorem RunKV.wp_proof [π : NetProtoGS] (OP : List GoString → List GoString → w64 → IProp GF)
    (OPo : List GoString → w64 → IProp GF)
    (hsplit : ∀ epsL ns ops, OP epsL ns ops ⊢ OPo ns ops ∗ kvRawRead epsL)
    (hOrch : Orch.specWith (GF := GF) (hG := hG) OPo)
    (hOut : etcd_dist_client.outsideNamespace.spec (GF := GF) (hG := hG))
    (wp_checked : etcd_dist_client.checked.spec (GF := GF) (hG := hG))
    (wp_ended : etcd_dist_client.ended.spec (GF := GF) (hG := hG)) :
    RunKV.spec (GF := GF) (hG := hG) OP := by
  intro eps nodes epsL ns ops ready
  wp_start as ⟨#Heps, #Hnodes, #Hready, HOP⟩
  icases hsplit epsL ns ops $$ HOP with ⟨HOP, Hrd⟩
  iunfold kvRawRead at Hrd
  icases Hrd with ⟨Hlt, %Hp, #Hsh⟩
  obtain ⟨hV, htb, hpl, hAs⟩ := Hp
  wp_auto
  iunfold readySpec at Hready
  wp_apply Hready
  wp_apply (hOrch nodes ns ops) $$ [HOP] as %r %hr
  · iframe #
    iframe
  wp_if_destruct
  · exact absurd rfl hr
  wp_apply (hOut eps epsL hV htb hpl hAs) $$ [Hlt] as %n %ok ⟨Hlt, %Hn⟩
  · iframe Hlt
    iframe #
  cases ok
  all_goals (try (have hn0 := Hn rfl; subst hn0))
  all_goals (
    (try wp_pures); (try wp_auto); (try wp_pures); (try wp_auto)
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    (try wp_if_destruct)
    all_goals (wp_func_call; wp_call; wp_auto
               iapply HΦ; ipureintro; trivial))

end proof

end etcd_dist
end EtcdGrove
end Perennial
