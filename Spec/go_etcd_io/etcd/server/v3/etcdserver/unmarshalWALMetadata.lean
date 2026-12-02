/-
`unmarshalWALMetadata(b)` (`walmetadata.go`, the etcd fork's `d60ae0595`): `proto.Unmarshal` into an
`etcdserverpb.Metadata`, returning `GetNodeID()` and `GetClusterID()`, which `openWALFromSnapshot` calls on
the metadata `ReadAll` read at a restart (#50 7294142029; for the restart's proof, in place of a hypothesis on
`pbutil.MustUnmarshalMessage` of `Metadata`). Lean-first.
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

/-- **`unmarshalWALMetadata(b)` of what `marshalWALMetadata` wrote** (`walMetaEnc id cid`, which the WAL's
`Create` records and `ReadAll` gives back): `id` and `cid`, only reading `b`. Why it is true of Go: the
loop reads field 1's tag (number 1, wire type 0) and `id`'s varint, then field 2's and `cid`'s, and
stops at the end with no group open. -/
abbrev unmarshalWALMetadata.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (id cid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      b ↦*{dq} walMetaEnc id cid }}
    (App (Val (@! unmarshalWALMetadata)) (Val #b))
  {{ RET (PairV #id #cid); b ↦*{dq} walMetaEnc id cid }}

end spec

end EtcdGrove
end Perennial
