/-
`marshalWALMetadata(nodeID, clusterID)` (`walmetadata.go`, the etcd fork's `d60ae0595`): the bytes
`proto.Marshal` writes for `&etcdserverpb.Metadata{NodeID: &nodeID, ClusterID: &clusterID}`, which
`bootstrapNewWAL` passes to `wal.Create` (#50 7294142029; it replaces the hypothesis
`pbutil.MustMarshalMessage.specMeta`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`marshalWALMetadata(id, cid)`**: a fresh, owned slice holding `walMetaEnc id cid` (field 1's tag and
`id`'s varint, then field 2's and `cid`'s). Why it is true of Go: `make([]byte, 0, 22)`, then
`append(b, 0x08)`, `walMetaAppendVarint(b, nodeID)`, `append(b, 0x10)`, `walMetaAppendVarint(b,
clusterID)`; `0x08` and `0x10` are the one-byte varints of the tags `1*8` and `2*8`. -/
abbrev marshalWALMetadata.spec : Prop :=
  ∀ (id cid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (Val (@! marshalWALMetadata)) (Val #id)) (Val #cid))
  {{ (d : GoSlice), RET #d; d ↦* walMetaEnc id cid ∗ ownSliceCap w8 d (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
