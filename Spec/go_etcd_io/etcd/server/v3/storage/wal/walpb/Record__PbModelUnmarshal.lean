/-
`(*walpb.Record).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3c): the record reset, then `bs` decoded into it. It succeeds (a nil
error) iff `Wire.lean`'s decoder reads `bs` (`WalEnc.recDecodeC bs = some c`; read through the
getters, `recDecodeRaw bs`: `recDecodeRaw_eq`), leaving the record owned whole and holding exactly
`c` (`recOwnC`: the set fields with their presence, `Data` never nil when present, the unknown fields
as the decoder leaves them); otherwise it returns a fresh `*pbcodec.Error` (`&pbcodec.Error{Msg: "cannot
parse invalid wire-format data"}`, owned; a leaf error: its method set is `Error` only, no `Unwrap` or
`Is`; since 2026-12-03, so that `proto.UnmarshalWalRecordE` can show it is not `io.EOF`: ledger
2026-12-02, "`proto.UnmarshalWalRecordE.spec` is not provable as stated") and the record is left in some
state, of which nothing is claimed. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDec
public import Net.GeneratedProof.models_lab.pbcodec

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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record) (b : GoSlice) (dq : DFrac)
    (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match recDecodeC bs with
      | none => ∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)
      | some c => ⌜err = GoInterface.nil⌝ ∗ recOwnC (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
