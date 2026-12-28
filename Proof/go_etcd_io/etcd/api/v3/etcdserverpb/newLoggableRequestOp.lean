/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/newLoggableRequestOp.lean`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.newLoggableRequestOp

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem newLoggableRequestOp.wp_proof :
    newLoggableRequestOp.spec (GF := GF) (hG := hG) := by
  intro op
  wp_start as -
  iapply wp_fupd
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ $$ «$r0»

end proof

end EtcdGrove
end Perennial
