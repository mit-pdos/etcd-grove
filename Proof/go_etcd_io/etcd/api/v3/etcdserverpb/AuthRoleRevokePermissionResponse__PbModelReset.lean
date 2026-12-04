/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleRevokePermissionResponse__PbModelReset.lean`: the store of the
zero struct.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelReset

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem AuthRoleRevokePermissionResponse.PbModelReset.wp_proof : AuthRoleRevokePermissionResponse.PbModelReset.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as Hl
  iunfold authRoleRevokePermissionRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
