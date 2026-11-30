/-
**`pbutil.MustUnmarshalMessage(m, d)` of the WAL's metadata** (`openWALFromSnapshot`, `bootstrap.go:859-860` at the
etcd fork `fc5c79be47b2`: `var metadata etcdserverpb.Metadata; pbutil.MustUnmarshalMessage(&metadata,
wmetadata)`). Bootstrap restart S2 (2026-11-30). Lean-first.

**PROPOSED, not proved: a hypothesis** of `openWALFromSnapshot`'s proof, with no axiom (approval asked; the server's
`Link.lean` is unchanged). The counterpart of `MustMarshalMessage.specMeta` (`bootstrapNewWAL`'s, also a
hypothesis), for the same reason: `etcdserverpb.Metadata` is not a registered protobuf type (`pbModelOf`,
`Proof/google_golang_org/protobuf/proto/InvProto.lean`), so the generic `MustUnmarshalMessagePb.spec` does not
apply; registering it needs a trusted schema and decoder for the message.

Why it holds of Go: `MustUnmarshalMessage(um, data)` is `if err := um.Unmarshal(data); err != nil {
panic(err) }` (`pkg/pbutil/pbutil.go`), here protobuf-go's `proto.Unmarshal` into a `*Metadata` whose two fields
are `optional uint64 NodeID = 1; optional uint64 ClusterID = 2;` (`api/etcdserverpb/etcdserver.proto`). The
bytes `walMetaEnc id cid` (`storage/WalRecs.lean`) are field 1 then field 2, each a varint (`optVarintField`),
exactly what `Marshal` writes for `&Metadata{NodeID: &id, ClusterID: &cid}` (`specMeta`'s post): they decode
without error (no panic), `Unmarshal` first resets the message, then sets each field to a fresh `*uint64`
holding the decoded value (`id`, `cid`), and keeps no unknown field. The message's hidden fields (`state`,
`sizeCache`, `unknownFields`) are whatever `Unmarshal` leaves: the struct is given back owned, at some value
whose two pointer fields point, owned, to `id` and `cid`. The bytes are only read.

The struct starts as the zero value (`var metadata`, the only use). A caller with any other start state is
not covered (`Unmarshal`'s reset makes the result the same, but nothing needs it).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import GeneratedProof.go_etcd_io.etcd.api.v3.etcdserverpb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage.specMeta : Prop :=
  ∀ (l : Loc) (d : GoSlice) (dq : DFrac) (id cid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗
      l ↦ (zero_val go_etcd_io.etcd.api.v3.etcdserverpb.Metadata) ∗ d ↦*{dq} walMetaEnc id cid }}
    (App (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.Metadata.ty) #l))) (Val #d))
  {{ RET #(); d ↦*{dq} walMetaEnc id cid ∗
      ∃ m : go_etcd_io.etcd.api.v3.etcdserverpb.Metadata, l ↦ m ∗ m.NodeID' ↦ id ∗ m.ClusterID' ↦ cid }}

end spec

end EtcdGrove
end Perennial
