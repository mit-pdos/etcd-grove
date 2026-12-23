/-
`clientv3.WithMinCreateRev(rev)` (`client/v3/op.go`, used by the gRPC proxy). Lean-first (no Rocq
counterpart); see `InvOp.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- Lower bound on the creation revision of the keys returned by a range. -/
def withMinCreateRevM (rev : w64) (o : OpFull) : OpFull :=
  { o with base := { o.base with minCreateRev := rev } }

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `WithMinCreateRev(rev)`: an option setting the minimum create revision filter to `rev`. -/
abbrev WithMinCreateRev.spec : Prop :=
  ∀ (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.WithMinCreateRev)) (Val #rev))
  {{ (f : GoFunc), RET #f; optSpec f (withMinCreateRevM rev) }}

end spec

end EtcdGrove
end Perennial
