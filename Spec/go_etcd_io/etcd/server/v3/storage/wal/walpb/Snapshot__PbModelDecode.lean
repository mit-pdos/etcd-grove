/-
`(*walpb.Snapshot).PbModelDecode(b, depth)` (the protobuf model's decoder, `pbmodel_gen.go`,
protobuf-go's `unmarshalPointer`; #37 stage S3d) on a `walpb.Snapshot` being decoded holding `c`
(`wsnapDecSt`): for its conf state's lists and the input together shorter than `2^63` (`wsnapLen c +
bs.length`): with `depth` 0 it fails; otherwise it succeeds iff `Wire.lean`'s decoder reads `bs`
(`wsnapDecodeInto (depth - 1) c bs`, merging into `c`, its conf state at depth `depth - 1`), leaving the
message holding exactly what that returns. On an error the message is left in some state. `b` is only
read. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotDec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  wsnapLen c + bs.length < 2 ^ 63 →
  {{ wsnapDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"PbModelDecode")) (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', wsnapDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match wsnapDecodeInto (uint.nat (depth - W64 1)) c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
