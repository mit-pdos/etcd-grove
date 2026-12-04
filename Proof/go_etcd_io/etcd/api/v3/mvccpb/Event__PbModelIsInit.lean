/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/Event__PbModelIsInit.lean` (#37 S4.3 batch G; `PutResponse`'s, the enum `Type` added): the constant.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelIsInit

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

theorem mvccpb.Event.PbModelIsInit.wp_proof : mvccpb.Event.PbModelIsInit.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
