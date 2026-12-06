/-
The proof of `decNode` (`Spec/.../dist/kvremote/decNode.lean`): the three slices' decodings, in order, chained through `decPost_elim`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decCmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTOps

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]

theorem decNode.wp_proof (wp_decCmps : decCmps.spec (GF := GF) (hG := hG)) (wp_decTOps : decTOps.spec (GF := GF) (hG := hG)) :
    decNode.spec (GF := GF) (hG := hG) := by
  intro d bs ok
  wp_start as Hd
  try wp_auto
  wp_apply +noauto wp_decCmps d bs ok $$ [Hd] as %o1 %ys1 ⟨Ho1, Hd⟩
  · iframe
  ipersist Ho1
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  wp_apply +noauto wp_decTOps d r1 ok1 $$ [Hd] as %o2 %ys2 ⟨Ho2, Hd⟩
  · iframe
  ipersist Ho2
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  wp_apply +noauto wp_decTOps d r2 ok2 $$ [Hd] as %o3 %ys3 ⟨Ho3, Hd⟩
  · iframe
  ipersist Ho3
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
  try wp_auto
  have hpost : ok3 = true → ok = true ∧ bs = nodeBytes ⟨ys1, ys2, ys3⟩ ++ r3 := by
    intro h
    obtain ⟨h3a, h3b⟩ := H3 h
    obtain ⟨h2a, h2b⟩ := H2 h3a
    obtain ⟨h1a, h1b⟩ := H1 h2a
    refine ⟨h1a, ?_⟩
    subst h1b h2b h3b
    simp only [nodeBytes, List.append_assoc]
  ispecialize HΦ $$ %_ %(⟨ys1, ys2, ys3⟩ : EtcdGrove.etcd_txnlin.NodeM)
  iapply HΦ
  isplitl []
  · iunfold EtcdGrove.etcd_txnlin.nodeOwn
    isplit
    · iexact Ho1
    isplit
    · iexact Ho2
    · iexact Ho3
  iapply decPost_intro _ _ r3 _ ok3 _ _ hpost
  iexact Hd

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
