/-
`pbutil.MustUnmarshalMessage(um, data)` (`pkg/v3/pbutil`). Lean-first (no Rocq counterpart). A
case per message type the verified code unmarshals: a raft
`ConfChange` (the apply thread, `InvRaftpb.lean`) and an `InternalRaftRequest` (the apply
package's `apply.Apply`, `apply/InvRequest.lean`). Stated over the two message packages'
assumptions only (not a caller's), so that the server and the apply package both use it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftpb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_etcd_io.raft.v3 go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- **`MustUnmarshalMessage(&cc, data)` of a raft `ConfChange`** (the bytes `bs` of a committed
conf-change entry, the encoding of a `ConfChange`: `isConfChangeEncoding`, which `entriesFrom`
states): it does not panic, and `cc` holds some change (raft's `ownConfChange`, owned: its cells, its
context bytes read-only, its hidden fields in the `protobuf` invariant, as raft's `proto.Unmarshal`
hands a decoded message out), whose content is what raft's decoder makes of the bytes (`ccDecodeV1
bs = some m`; the apply loop's premise `entryWaitOk` names its id). -/
abbrev pbutil.MustUnmarshalMessage.specCC : Prop :=
  ∀ (cc : Loc) (v : raftpb.ConfChange) (d : GoSlice) (bs : List w8) (dq : DFrac),
  isConfChangeEncoding bs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ cc ↦ v ∗ d ↦*{dq} bs }}
    (App (App (Val (@! pbutil.MustUnmarshalMessage))
      (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfChange.ty) #cc))) (Val #d))
  {{ RET #(); (∃ m : ConfChangeM, ownConfChange cc (DFrac.own 1) m ∗ ⌜ccDecodeV1 bs = some m⌝) ∗
      d ↦*{dq} bs }}

/-- **`MustUnmarshalMessage(&raftReq, data)` of an `InternalRaftRequest`** (the bytes of a committed
normal entry, at most `2 ^ 27` of them, which decode to `rq`: `apply.irrDecodeLe`; the length bounds the auth
requests' fields, `auth.reqFieldMax`, B2 2026-12-23): it does not panic, and the struct holds `rq`
(`internalRaftRequestFullIs`, every exported field read-only from then on; kvscw-r1a, 2026-12-06: until then
`internalRaftRequestIs`, without `CompactionRequest.Physical`, `DowngradeVersionTestRequest.Ver` and the presence-only
sub-messages' `unknownFields`), its unknown fields at every level read-only and well-formed
(`apply.irrUfIs`: as the decoder leaves them, with the transaction's nesting within its depth bound; #81 F7). -/
abbrev pbutil.MustUnmarshalMessage.specIRR : Prop :=
  ∀ (p : Loc) (x : etcdserverpb.InternalRaftRequest) (d : GoSlice) (bs : List w8) (dq : DFrac)
    (rq : apply.IRRModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ p ↦ x ∗ d ↦*{dq} bs ∗
      ⌜apply.irrDecodeLe bs rq⌝ }}
    (App (App (Val (@! pbutil.MustUnmarshalMessage))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #p)))
      (Val #d))
  {{ RET #(); apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq ∗ d ↦*{dq} bs }}

/-- **`MustUnmarshalMessage(um, data)`**, a case per message type the verified code unmarshals: a
raft `ConfChange` (`specCC`) and an `InternalRaftRequest` (`specIRR`). It panics unless the bytes
decode, so each case takes the bytes' decoding as a premise (the caller's: the entry's proposer
marshalled it). -/
abbrev pbutil.MustUnmarshalMessage.spec : Prop :=
  pbutil.MustUnmarshalMessage.specCC (GF := GF) (hG := hG) ∧
    pbutil.MustUnmarshalMessage.specIRR (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
