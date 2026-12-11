/-
`proto.Unmarshal(b, rec)` into a blank `*walpb.Record` (the registered instance's `blank`,
`PbRecord.lean`), the form the decoder needs (decoder.go:125): it returns `nil` and the record is
the canonical decoding of `b` (`recDecode`, the codec's `decRec`), owned (`ownRec`, its `Data` a
fresh slice); or it returns an error, and then `b` is no record's encoding (`UFail`: the weaker
model of W3a, 2026-11-13; the record is not given back) and the codec's decoder fails on it too
(`walCodec.decRec bs = none`, since 2026-12-10, F12 (D1); ledger, "the error arm gains `walCodec.decRec bs =
none`": one decoder, one answer per byte string, as in Go; without it the model's `recDecode` could accept
non-canonical bytes `Unmarshal` refused). `b` is read, not kept.
Proved over the protobuf model's code (`Unmarshal`, `modelUnmarshal`, `modelOf`) and
`walpb.Record.PbModelUnmarshal` (#37 stage S3c2; until 2026-12-02 derived from the trust-boundary
`proto.UnmarshalPb.spec`): `Proof/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean`.
W3a of `notes/wal-fsext-plan.md`; Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Codec
public import Proof.go_etcd_io.raft.v3.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncDecoder

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev proto.UnmarshalWalRecord.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
      (pbRecordC (GF := GF)).data.blank l }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      ((∃ r, ⌜err = GoInterface.nil ∧ walCodec.decRec bs = some r⌝ ∗ ownRec l r) ∨
       ⌜err ≠ GoInterface.nil ∧ UFail walCodec bs ∧ walCodec.decRec bs = none⌝) }}

end spec

end EtcdGrove
end Perennial
