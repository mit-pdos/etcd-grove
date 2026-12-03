/-
`(*raftpb.ConfState).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d): the message reset, then `bs` decoded into it. It succeeds (a nil
error) iff `Wire.lean`'s decoder reads `bs` (`csDecodeC bs = some c`), leaving the message holding
exactly `c` (`CSC`, raft's wire content of a conf state), owned whole (`csDecSt l c`: the lists with
their capacities, `AutoLeave`'s presence, the unknown fields as the decoder leaves them, `ufWire` by
`csDecodeC_uf`; `raftpb.ConfState` has no registered instance, whose `decC` this would be); otherwise
it returns a non-nil error and the message is left in some state, of which nothing is claimed. `b` is
only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfStateDec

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
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev raftpb.ConfState.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : raftpb.ConfState) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match csDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some c => ⌜err = GoInterface.nil⌝ ∗ csDecSt (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
