/-
`clientv3.WithFilterPut()` (`client/v3/op.go`, translated since #101 item 11, 2026-12-21; a watch option:
it discards PUT events from the watcher). Lean-first (no Rocq counterpart); see `InvOp.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

/-- `WithFilterPut()` (the option's model; I-W: the watch request's options) -/
def withFilterPutM (o : OpFull) : OpFull := { o with base := { o.base with filterPut := true } }

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `WithFilterPut()`: an option dropping the watch's PUT events (`op.filterPut = true`). -/
abbrev WithFilterPut.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.WithFilterPut)) (Val #()))
  {{ (f : GoFunc), RET #f; optSpec f withFilterPutM }}

end spec

end EtcdGrove
end Perennial
