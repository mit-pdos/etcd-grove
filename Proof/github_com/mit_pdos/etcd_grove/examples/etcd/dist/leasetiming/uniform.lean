/-
Lean-first (no Rocq counterpart).

The proof of `uniform`: the remainder of a random number by a nonzero `n`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.uniform

@[expose] public section

set_option linter.iris.style.nameCheck false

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

theorem uniform.wp_proof : uniform.spec (GF := GF) (hG := hG) := by
  intro n hn
  wp_start
  wp_auto
  wp_apply github_com.goose_lang.primitive.wp_RandomUint64 as %r _
  rw [if_neg hn]
  wp_auto
  iapply HΦ
  ipureintro
  have hu : (r % n).toNat < n.toNat := by
    rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by word)
  word

end proof

end leasetiming
end EtcdGrove
end Perennial
