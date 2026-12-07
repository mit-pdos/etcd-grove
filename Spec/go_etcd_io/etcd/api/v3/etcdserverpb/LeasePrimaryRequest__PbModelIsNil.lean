/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
`(*etcdserverpb.LeasePrimaryRequest).PbModelIsNil()` (#37 S4.3, by the S4.1 recipe): whether the receiver is nil. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeasePrimaryRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev LeasePrimaryRequest.PbModelIsNil.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty @!! go!"PbModelIsNil")) (Val #()))
  {{ RET #(decide (l = null)); True }}

end spec

end EtcdGrove
end Perennial
