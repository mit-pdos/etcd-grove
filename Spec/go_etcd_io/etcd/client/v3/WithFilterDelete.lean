/-
`clientv3.WithFilterDelete()` (`client/v3/op.go`, translated since #101 item 11, 2026-12-21; a watch option:
it discards DELETE events from the watcher). Lean-first (no Rocq counterpart); see `InvOp.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

/-- `WithFilterDelete()` (the option's model; I-W: the watch request's options) -/
def withFilterDeleteM (o : OpFull) : OpFull := { o with base := { o.base with filterDelete := true } }

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `WithFilterDelete()`: an option dropping the watch's DELETE events (`op.filterDelete = true`). -/
abbrev WithFilterDelete.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.WithFilterDelete)) (Val #()))
  {{ (f : GoFunc), RET #f; optSpec f withFilterDeleteM }}

end spec

end EtcdGrove
end Perennial
