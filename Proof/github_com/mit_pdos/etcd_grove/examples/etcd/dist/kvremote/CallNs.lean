/- Lean-first (no Rocq counterpart).

The proof of `Call` through the namespace wrapper (`Call_ns.spec`, etcd-grove#100): `call`'s (`call_ns.spec`),
its input unboxed and its output boxed (txnwork's `Call.wp_proof`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallNs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallsNs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem Call_ns.wp_proof (wp_call : call_ns.spec (GF := GF) (hG := hG)) :
    Call_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ R x m Q hAs hg
  wp_start as ⟨Hlt, #Hin, #Hkc, #Hsn, Hupd⟩
  wp_auto
  wp_apply wp_call cl γ R x m Q hAs hg $$ [$Hlt Hupd] as %y ⟨Hlt, Hy⟩
  · iframe Hupd; iframe #
  iapply HΦ
  iframe Hlt
  iexists y
  iframe Hy
  ipureintro; rfl

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
