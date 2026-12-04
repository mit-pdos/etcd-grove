/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/LeaseInternalResponse__PbModelIsInit.lean`: the constant.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelIsInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

theorem LeaseInternalResponse.PbModelIsInit.wp_proof : LeaseInternalResponse.PbModelIsInit.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
