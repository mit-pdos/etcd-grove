/-
Lean-first (no Rocq counterpart).

The proof of `gen.op`: `GenRec.lean`'s body, over `node`'s spec.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__op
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

theorem gen.op.wp_proof (wp_key : gen.key.spec (GF := GF) (hG := hG))
    (wp_end : gen.«end».spec (GF := GF) (hG := hG)) (wp_ign : gen.ign.spec (GF := GF) (hG := hG))
    (wp_opt : gen.opt.spec (GF := GF) (hG := hG)) (wp_node : gen.node.spec (GF := GF) (hG := hG)) :
    gen.op.spec (GF := GF) (hG := hG) := by
  intro g bud ns nb
  by_cases hb : sint.Z nb < 129
  · exact gen.op_body wp_key wp_end wp_ign wp_opt 129 (fun g bud ns b _ => wp_node g bud ns b) g bud ns nb hb
  · wp_start as ⟨_, %h⟩
    exfalso; omega

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
