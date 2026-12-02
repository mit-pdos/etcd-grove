/-
`o.modelMarshal(b, x)`, `o` holding `{UseCachedSize: true}` (`cachedSizeOpts`), `x` a frozen
`*walpb.Record` holding exactly `c` (`recRoC`) as the methods' interface (`modelOf`'s result): the
protobuf model's `MarshalOptions.marshal` (`models/protobuf-go/proto/model.go`). The size pass reads
the cache (`PbModelSize(true)`: any size, a stale one included), the buffer is grown by a fresh
`make` and a copy when that size does not fit (`growcap`), the append pass appends `recEnc c`
(`PbModelAppend`), the required-field check passes (`PbModelIsInit`). The result is `b ++ recEnc c`,
in `b`'s array with `b`'s capacity, or in a fresh one with `b`'s array given back (its contents not
claimed): `proto.MarshalAppendCachedRecord.spec`'s post. #37 stage S3c2; Lean-first.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedRecord
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecord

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
abbrev proto.modelMarshalCachedRecord.spec : Prop :=
  ∀ (l : Loc) (c : RecC) (b : GoSlice) (xs : List w8), xs.length + recSize c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ recRoC (GF := GF) l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (cachedSizeOpts @!! google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"modelMarshal")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l)))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      b' ↦* (xs ++ recEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
        ∃ ys : List w8, b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
