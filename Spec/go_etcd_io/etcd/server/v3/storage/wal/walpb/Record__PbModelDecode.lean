/-
`(*walpb.Record).PbModelDecode(b, depth)` (the protobuf model's decoder, `pbmodel_gen.go`,
protobuf-go's `unmarshalPointer`; #37 stage S3c) on a record being decoded holding `c` (`recDecSt`):
with `depth` 0 it fails; otherwise it succeeds iff `Wire.lean`'s decoder reads `bs`
(`WalEnc.recDecodeInto c bs`, merging into `c`), leaving the record holding exactly what that
returns. On an error the record is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDec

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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : RecC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ recDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty @!! go!"PbModelDecode")) (Val #b))
      (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', recDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match recDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
