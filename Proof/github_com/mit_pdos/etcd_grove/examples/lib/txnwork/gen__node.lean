/-
Lean-first (no Rocq counterpart).

The proof of `gen.node`: by induction on a bound of its budget, over the bodies of `GenRec.lean`
(`op` and `ops` at budgets below the bound).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__node
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenRec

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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem gen.node.wp_proof (wp_key : gen.key.spec (GF := GF) (hG := hG))
    (wp_end : gen.«end».spec (GF := GF) (hG := hG)) (wp_ign : gen.ign.spec (GF := GF) (hG := hG))
    (wp_opt : gen.opt.spec (GF := GF) (hG := hG)) (wp_left : gen.left.spec (GF := GF) (hG := hG))
    (wp_upTo : gen.upTo.spec (GF := GF) (hG := hG)) (wp_cmp : gen.cmp.spec (GF := GF) (hG := hG))
    (wp_opCount : opCount.spec (GF := GF) (hG := hG)) :
    gen.node.spec (GF := GF) (hG := hG) := by
  have hQ : ∀ m : Nat, ∀ g bud ns b, sint.Z b < (m : Int) → gen.nodeT (GF := GF) (hG := hG) g bud ns b := by
    intro m
    induction m with
    | zero =>
      intro g bud ns b hb
      wp_start as ⟨_, %h⟩
      exfalso; omega
    | succ m ih =>
      intro g bud ns b hb
      exact gen.node_body wp_left wp_upTo wp_cmp wp_opCount m
        (gen.ops_body m (gen.op_body wp_key wp_end wp_ign wp_opt m ih)) g bud ns b (by omega)
  intro g bud ns b
  by_cases hb : sint.Z b < ((129 : Nat) : Int)
  · exact hQ 129 g bud ns b hb
  · wp_start as ⟨_, %h⟩
    exfalso; omega

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
