/-
`proto.Marshal` of an `mvccpb.KeyValue`, as mvcc's backend stores its key-values (`Model.lean`'s `kvEncode`): proved
over the protobuf model's code and the type's generated codec (an axiom until 2026-12-28). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Model
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `proto.Marshal(kv)` of the `*mvccpb.KeyValue` at `p` holding the model's key-value `kv`
(its key and value slices read at any fraction) and no unknown fields (`unknownFields' = nil`)
returns a fresh slice of the encoding of `kv` and `nil`; the message keeps its program fields (its
size cache and its `state`, which `ProtoReflect` stores the message info in, as it likes). **No
unknown fields** (2026-12-05, `notes/axiom-review/warn-request-size-frame.md`, F2; the ledger's entry
of that date): protobuf-go appends the unknown bytes after the known fields
(`internal/impl/encode.go`, `marshalAppendPointer`), so with any the output is not `kvEncode kv`;
until then the spec admitted any `unknownFields'`, and kept `state'` unchanged though the
generated `ProtoReflect` stores the message info in a fresh message's `state`. Both callers
marshal a fresh literal. **The encoding's
length** (stage S1b of `notes/bbolt-integration-plan.md`, 2026-11-17; the ledger's entry of that
date; a fact of protobuf's wire format, true): at most the key's and the value's bytes and `128`
more. `KeyValue` has six fields (`key` 1, `create_revision` 2, `mod_revision` 3, `version` 4,
`value` 5, `lease` 6), each encoded, when present, as a one-byte tag and a varint of at most 10
bytes (the four `int64`s, the two lengths), then for the two byte fields their bytes: at most 66
bytes of framing. **The size premise** (2026-12-28, as `proto.MarshalUser.spec`'s): the computed size is the length of a
`make`, and Go's `make` panics from `2^48` on; the axiom until then had no size premise, and so claimed a result at
lengths the code does not reach. Both callers' keys and values are at most `etcdKeyMax` bytes. -/
abbrev proto.Marshal.spec : Prop :=
  ∀ (p : Loc) (x : mvccpb.KeyValue) (kv : EtcdKv) (dqk dqv : DFrac), (mvcc.kvEncode kv).length < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      p ↦ x ∗ x.Key' ↦*{dqk} kv.key ∗ x.Value' ↦*{dqv} kv.value ∗
      ⌜x.CreateRevision' = kv.createRev ∧ x.ModRevision' = kv.modRev ∧
        x.Version' = kv.version ∧ x.Lease' = kv.lease ∧ x.unknownFields' = slice.nil⌝ }}
    (App (Val (@! proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType mvccpb.KeyValue.ty) #p)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      (∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32),
        p ↦ ({ x with state' := st, sizeCache' := sc } : mvccpb.KeyValue)) ∗
      x.Key' ↦*{dqk} kv.key ∗ x.Value' ↦*{dqv} kv.value ∗
      d ↦* mvcc.kvEncode kv ∗ ownSliceCap w8 d (DFrac.own 1) ∗
      ⌜(mvcc.kvEncode kv).length ≤ kv.key.length + kv.value.length + 128⌝ }}

end spec

end EtcdGrove
end Perennial
