/-
`(*raftpb.ConfState).PbModelDecode(b, depth)` (the protobuf model's decoder, `pbmodel_gen.go`,
protobuf-go's `unmarshalPointer`; #37 stage S3d) on a `ConfState` being decoded holding `c` (`csDecSt`):
for lists and input together shorter than `2^63` (`csLen c + bs.length`, as `PbModelDecodeField`'s):
with `depth` 0 it fails; otherwise it succeeds iff `Wire.lean`'s decoder reads `bs`
(`csDecodeInto c bs`, merging into `c`), leaving the message holding exactly what that returns. On
an error the message is left in some state. `b` is only read. Lean-first.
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
abbrev raftpb.ConfState.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : CSC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  csLen c + bs.length < 2 ^ 63 →
  {{ csDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelDecode")) (Val #b))
      (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', csDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match csDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
