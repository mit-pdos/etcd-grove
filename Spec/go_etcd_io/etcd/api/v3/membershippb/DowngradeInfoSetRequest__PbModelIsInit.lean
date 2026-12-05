/-
`(*membershippb.DowngradeInfoSetRequest).PbModelIsInit()` (#37 IRR step 1, 2026-12-04, `DowngradeRequest`'s with a `bool` for its enum): `true` (a proto3 message has no required
field). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequest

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
abbrev DowngradeInfoSetRequest.PbModelIsInit.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty @!! go!"PbModelIsInit")) (Val #()))
  {{ RET #true; True }}

end spec

end EtcdGrove
end Perennial
