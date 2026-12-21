/-
`clientv3.WithFragment()` (`client/v3/op.go`, translated since #101 item 11, 2026-12-21; a watch option:
it lets the server split a large watch response). Lean-first (no Rocq counterpart); see `InvOp.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

/-- `WithFragment()` (the option's model; I-W: the watch request's options) -/
def withFragmentM (o : OpFull) : OpFull := { o with base := { o.base with fragment := true } }

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `WithFragment()`: an option letting the server fragment the watch's responses (`op.fragment = true`). -/
abbrev WithFragment.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.WithFragment)) (Val #()))
  {{ (f : GoFunc), RET #f; optSpec f withFragmentM }}

end spec

end EtcdGrove
end Perennial
