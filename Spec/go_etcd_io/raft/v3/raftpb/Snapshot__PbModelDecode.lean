/-
`(*raftpb.Snapshot).PbModelDecode(b, depth)` (the protobuf model's decoder, `pbmodel_gen.go`,
protobuf-go's `unmarshalPointer`; #37 stage S3d) on a `Snapshot` being decoded holding `c` (`snapDecSt`):
for its nested conf state's lists and the input together shorter than `2^63` (`snapLen c + bs.length`: `ConfState.PbModelDecode`'s bound): with `depth` 0 it fails; otherwise it succeeds iff `Wire.lean`'s decoder reads `bs`
(`snapDecodeInto (depth - 1) c bs`, merging into `c`, its metadata at depth `depth - 1`), leaving the message holding exactly
what that returns. On an error the message is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbSnapDec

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
abbrev raftpb.Snapshot.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : SnapC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  snapLen c + bs.length < 2 ^ 63 →
  {{ snapDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"PbModelDecode")) (Val #b))
      (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', snapDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match snapDecodeInto (uint.nat (depth - W64 1)) c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
