/-
`(*etcdserverpb.MemberRemoveResponse).PbModelIsNil()` (#37 S4.3 batch H, 2026-12-04, `LeaseLeasesResponse`'s files with `Member` elements, by the S4.1 recipe): whether the receiver is nil. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveResponse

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
abbrev MemberRemoveResponse.PbModelIsNil.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberRemoveResponse.ty @!! go!"PbModelIsNil")) (Val #()))
  {{ RET #(decide (l = null)); True }}

end spec

end EtcdGrove
end Perennial
