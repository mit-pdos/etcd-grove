/-
`(*raftpb.Message).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d): the message reset, then `bs` decoded into it. It succeeds (a nil
error) iff `Wire.lean`'s decoder reads `bs` (`msgDecodeC bs = some t`), leaving the message as the
registered `pbMessageC`'s decoded object (its `decC`, `msgPtsCC l (own 1) (own 1) true c`: the scalars
at their presences, the entries slice with its capacity, each entry frozen at its content, the snapshot
owned at its content, `Context` frozen, the responses' pointers, the unknown fields at every level
`ufWire`) at a content `c` whose own fields are exactly `t`'s (`c.f = t.f`) and with as many responses
(their objects not claimed: `msgPtsCC` pins them as pointers only); otherwise it returns a non-nil
error and the message is left in some state, of which nothing is claimed. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgDec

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
abbrev raftpb.Message.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : raftpb.Message) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match msgDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some t => ⌜err = GoInterface.nil⌝ ∗ ∃ c : MsgC,
          msgPtsCC (GF := GF) l (DFrac.own 1) (DFrac.own 1) true c ∗
          ⌜c.f = t.f ∧ c.resps.length = t.resps.length⌝ }}

end spec

end EtcdGrove
end Perennial
