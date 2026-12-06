/-
Lean-first (no Rocq counterpart).

The proof of `gen.ops`: `GenRec.lean`'s body, over `op`'s spec.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__ops
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__op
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

theorem gen.ops.wp_proof (wp_op : gen.op.spec (GF := GF) (hG := hG)) :
    gen.ops.spec (GF := GF) (hG := hG) := by
  intro g bud ns n nb
  by_cases hb : sint.Z nb < 129
  · exact gen.ops_body 129 (fun g bud ns b _ => wp_op g bud ns b) g bud ns n nb (fun _ => hb)
  · wp_start as ⟨_, %h⟩
    exfalso; omega

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
