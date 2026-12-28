/-
`proto.Unmarshal` of a stored `mvccpb.KeyValue` (`Model.lean`'s `kvEncode`), as mvcc's reads decode it: proved over the
protobuf model's code and the type's generated codec (an axiom until 2026-12-28). Lean-first.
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

/-- `proto.Unmarshal(b, kv)` of the encoding of the model's key-value `kv` into the
`*mvccpb.KeyValue` at `p` (whatever it held) sets its key, revisions, version, value and lease
(the key and value as fresh read-only slices; its `state` and size cache as it likes) and
returns `nil`. **Its unknown fields are `nil`** (T1-nil, 2026-12-05, #81 route R-W; coordinator-E
7431144090, 7431743772; the ledger's entry of that date; until then any `uf`, unowned): `Unmarshal`
resets the message (`*x = KeyValue{}`), and protobuf-go v1.36.12 appends to the unknown fields only a
record its schema does not decode, which `kvEncode kv` (fixed by `proto.Marshal.spec` to protobuf-go's
encoding of a `KeyValue` with no unknown fields) never holds (`notes/axiom-review/t1-nil-unmarshal-kv.md`). -/
abbrev proto.Unmarshal.spec : Prop :=
  ∀ (b : GoSlice) (kv : EtcdKv) (p : Loc) (x : mvccpb.KeyValue) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      b ↦*{dq} mvcc.kvEncode kv ∗ p ↦ x }}
    (App (App (Val (@! proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType mvccpb.KeyValue.ty) #p)))
  {{ RET #(GoInterface.nil); b ↦*{dq} mvcc.kvEncode kv ∗
      ∃ (ks vs : GoSlice) (st : internal.impl.MessageState) (sc : w32),
        p ↦ ({
          state' := st, Key' := ks, CreateRevision' := kv.createRev, ModRevision' := kv.modRev,
          Version' := kv.version, Value' := vs, Lease' := kv.lease, unknownFields' := slice.nil,
          sizeCache' := sc } : mvccpb.KeyValue) ∗
        ks ↦*□ kv.key ∗ vs ↦*□ kv.value }}

end spec

end EtcdGrove
end Perennial
