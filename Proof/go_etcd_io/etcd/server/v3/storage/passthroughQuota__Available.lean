/-
`storage.passthroughQuota.Available`'s proof (`server/storage/quota.go`; #89 step 1, 2026-12-10): its body
returns a constant.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.passthroughQuota__Available

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

theorem storage.passthroughQuota.Available.wp_proof :
    storage.passthroughQuota.Available.spec (GF := GF) (hG := hG) := by
  intro q v
  wp_start as -
  try wp_auto
  iapply HΦ; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
