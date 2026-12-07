/-
The proof of `encNode` (`Spec/.../dist/kvremote/encNode.lean`): the three slices' encodings, in order.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encCmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTOps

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

theorem encNode.wp_proof (wp_encCmps : encCmps.spec (GF := GF) (hG := hG)) (wp_encTOps : encTOps.spec (GF := GF) (hG := hG)) :
    encNode.spec (GF := GF) (hG := hG) := by
  intro e bs x m
  wp_start as ⟨He, #Hn⟩
  iunfold EtcdGrove.etcd_txnlin.nodeOwn at Hn
  icases Hn with ⟨#Hc, #Ht, #Hl⟩
  try wp_auto
  wp_apply wp_encCmps _ _ x.Cmps' m.cmps DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hc
  try wp_auto
  wp_apply wp_encTOps _ _ x.Then' m.thn DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Ht
  try wp_auto
  wp_apply wp_encTOps _ _ x.Else' m.els DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hl
  try wp_auto
  iapply HΦ
  simp only [nodeBytes, ← List.append_assoc]
  iexact He

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
