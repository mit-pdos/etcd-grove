/-
`(*raftpb.HardState).PbModelIsNil()` (the protobuf model's nil check, `pbmodel_gen.go`; #37): whether
the receiver is the nil pointer, on any pointer. What the protobuf model's `modelEmptyBytes` calls after
an empty `Marshal` (a nil `*T` is not a valid message, so its empty encoding is the nil slice). As
`raftpb.Entry`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.InvPbCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- See the file header. -/
abbrev raftpb.HardState.PbModelIsNil.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelIsNil")) (Val #()))
  {{ RET #(decide (l = null)); True }}

end spec

end EtcdGrove
end Perennial
