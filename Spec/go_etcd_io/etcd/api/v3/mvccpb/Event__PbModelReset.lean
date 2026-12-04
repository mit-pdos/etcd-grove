/-
`(*mvccpb.Event).PbModelReset()` (#37 S4.3 batch G; `proto.Reset`): `*m = Event{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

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
abbrev mvccpb.Event.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ eventAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val mvccpb.Event) }}

end spec

end EtcdGrove
end Perennial
