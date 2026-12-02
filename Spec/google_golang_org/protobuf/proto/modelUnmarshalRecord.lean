/-
`o.modelUnmarshal(b, m)` (the protobuf model's `UnmarshalOptions.Unmarshal`,
`models/protobuf-go/proto/model.go`) with the default options (`RecursionLimit` 0 or 10000, nothing
else set: what `proto.Unmarshal` passes) into a `*walpb.Record` at `l` holding anything: `modelOf`
dispatches to `PbModelUnmarshal`, whose post it is: the record decoded from `b` (`recDecodeC`), owned
whole, and `nil`; or, when `b` does not decode, its fresh `*pbcodec.Error` (since 2026-12-03). #37 stage
S3c2; Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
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
abbrev proto.modelUnmarshalRecord.spec : Prop :=
  ∀ (o : google_golang_org.protobuf.proto.UnmarshalOptions) (l : Loc)
    (v : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record) (b : GoSlice) (dq : DFrac) (bs : List w8),
  o.Merge' = false → o.AllowPartial' = false → o.DiscardUnknown' = false →
  o.Resolver' = GoInterface.nil → o.NoLazyDecoding' = false →
  (o.RecursionLimit' = W64 0 ∨ o.RecursionLimit' = W64 10000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ l ↦ v ∗ b ↦*{dq} bs }}
    (App (App (Val (o @!! google_golang_org.protobuf.proto.UnmarshalOptions.ty
      @!! go!"modelUnmarshal")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match recDecodeC bs with
      | none => ∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)
      | some c => ⌜err = GoInterface.nil⌝ ∗ recOwnC (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
