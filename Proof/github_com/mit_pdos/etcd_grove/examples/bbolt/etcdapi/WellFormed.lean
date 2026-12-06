/- Lean-first (no Rocq counterpart).

The proof of `WellFormed`: `scw.AddrOk` of the server's address.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WellFormed
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem WellFormed.wp_proof
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start
  wp_auto
  wp_apply (wp_AddrOk d.Server')
  iapply HΦ
  ipureintro
  simp

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
