/-
Lean-first (no Rocq counterpart).

The proof of `Gen`: `genFrom` of `RandomUint64` and `Full()`'s sizes, its input boxed.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.genFrom
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Full
public import Perennial.Proof.github_com.goose_lang.primitive.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem Gen.wp_proof (wp_Full : Full.spec (GF := GF) (hG := hG))
    (wp_genFrom : genFrom.spec (GF := GF) (hG := hG)) :
    Gen.spec (GF := GF) (hG := hG) := by
  unfold Gen.spec lintest.genSpec
  iintro #Hpkg %id
  wp_start as _
  wp_auto
  wp_apply wp_Full
  wp_apply wp_genFrom (functions github_com.goose_lang.primitive.RandomUint64 []) $$ [] as %x %m ⟨#Hx, %Hm⟩
  · imodintro
    unfold rndSpec
    iintro !> %Φ' - HΦ'
    iapply github_com.goose_lang.primitive.wp_RandomUint64 $$ [] HΦ'
    itrivial
  iapply HΦ
  imodintro
  unfold genInOk
  iexists x, m
  isplitr
  · ipureintro; exact ⟨rfl, Hm⟩
  · iexact Hx

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
