/-
`(*raftpb.Entry).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d): the entry reset, then `bs` decoded into it. It succeeds (a nil error)
iff `Wire.lean`'s decoder reads `bs` (`entDecodeC bs = some c`; read through the getters,
`entDecodeRaw bs`: `entDecodeRaw_eq`; as a model, `entDecode bs`: `entDecode_eq`), leaving the entry
the decoded object of the registered instance holding exactly `c` (`pbEntryC`'s `decC`,
`entPtsCC l (DFrac.own 1) c`: the set fields with their presence, `Data` never nil when present, the
unknown fields as the decoder leaves them, the hidden fields in the `protobuf` invariant); otherwise it
returns a non-nil error and the entry is left in some state, of which nothing is claimed. `b` is only
read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryDec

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
abbrev raftpb.Entry.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : raftpb.Entry) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Entry.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match entDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some c => ⌜err = GoInterface.nil⌝ ∗ entPtsCC (GF := GF) l (DFrac.own 1) c }}

end spec

end EtcdGrove
end Perennial
