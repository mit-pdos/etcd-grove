/-
`(*raftpb.ConfChangeV2).PbModelDecode(b, depth)` (the protobuf model's decoder, `pbmodel_gen.go`,
protobuf-go's `unmarshalPointer`; #37 stage S3d) on a `ConfChangeV2` being decoded holding `c` (`cc2DecSt`):
with `depth` 0 it fails; otherwise it succeeds iff `Wire.lean`'s decoder reads `bs`
(`cc2DecodeInto c bs`, merging into `c`), leaving the message holding exactly what that returns. On
an error the message is left in some state. `b` is only read. Lean-first.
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
abbrev raftpb.ConfChangeV2.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : CC2C) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ cc2DecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelDecode")) (Val #b))
      (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', cc2DecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match cc2DecodeInto (uint.nat (depth - W64 1)) c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
