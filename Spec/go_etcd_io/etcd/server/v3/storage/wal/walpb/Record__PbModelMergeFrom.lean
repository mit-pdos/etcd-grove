/-
`(*walpb.Record).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs
it, `pbmodel_gen.go`; #37 stage S3c) into a record being decoded holding `c` (`recDecSt`): a nil `src`
changes nothing; a frozen `src` holding `cs` (`recRoC`) is merged in (`WalEnc.recMergeC`: each field
set in `src` overwrites, `Data` copied into a fresh non-nil slice, `src`'s unknown fields appended).
`src` is only read. Lean-first.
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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : RecC) (src : Loc) (cs : RecC),
  {{ recDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ recRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); recDecSt l (if src = null then c else recMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
