/-
Lean-first (no Rocq counterpart).

The proof of `vrOf`: the key-value's fields.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.vrOf

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

theorem vrOf.wp_proof : vrOf.spec (GF := GF) (hG := hG) := by
  intro p v
  wp_start as #Hkv
  iunfold txn.kvIs at Hkv
  icases Hkv with ⟨%kSl, %vSl, #HkF, #HkS, #HcF, #HmF, #HvF, #HvalF, #HvS, -, -⟩
  (try wp_auto)
  wp_apply wp_bytes_to_string vSl v.value DFrac.discard $$ [HvS] as -
  · iframe #
  (try wp_auto)
  simp only [kvOfE]
  iapply HΦ
  ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
