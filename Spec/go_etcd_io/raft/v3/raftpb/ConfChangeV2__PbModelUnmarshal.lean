/-
`(*raftpb.ConfChangeV2).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d): the message reset, then `bs` decoded into it. It succeeds (a nil
error) iff `Wire.lean`'s decoder reads `bs` (`cc2DecodeC bs = some c`; read through the getters,
`cc2DecodeRaw bs`: `cc2DecodeRaw_eq`), leaving the message holding exactly `c`, owned whole (`cc2DecSt l c`:
the set fields with their presence, bytes never nil when present, the unknown fields as the decoder
leaves them, `ufWire` by `cc2DecodeC_uf`; `raftpb.ConfChangeV2` has no registered instance, whose `decC` this
would be); otherwise it returns a non-nil error and the message is left owned in some decoding
state (since 2026-12-03: what `proto.Unmarshal`'s callers get back). `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeDec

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
abbrev raftpb.ConfChangeV2.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : raftpb.ConfChangeV2) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match cc2DecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝ ∗ ∃ c', cc2DecSt (GF := GF) l c'
      | some c => ⌜err = GoInterface.nil⌝ ∗ cc2DecSt (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
