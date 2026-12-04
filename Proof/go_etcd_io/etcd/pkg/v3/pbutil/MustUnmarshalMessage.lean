/-
`pbutil.MustUnmarshalMessage`: a raft `ConfChange` (`specCC`) proved over `proto.Unmarshal` at
`ConfChange` (`proto.UnmarshalConfChange`, proved over raft's instance); an `InternalRaftRequest`
(`specIRR`) the trust boundary.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage
public import Spec.google_golang_org.protobuf.proto.UnmarshalConfChange

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- **The `InternalRaftRequest` case: the trust boundary.** -/
axiom pbutil.MustUnmarshalMessage.wp_proofIRR : pbutil.MustUnmarshalMessage.specIRR (GF := GF) (hG := hG)

/-- **The `ConfChange` case**: `MustUnmarshalMessage`'s body over `proto.Unmarshal` at `ConfChange`,
which returns `nil` on the bytes of a conf-change entry (`isConfChangeEncoding`). -/
theorem pbutil.MustUnmarshalMessage.wp_proofCC [go_etcd_io.raft.v3.Assumptions]
    [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
    (wp_Unmarshal : proto.UnmarshalConfChange.spec (GF := GF) (hG := hG)) :
    pbutil.MustUnmarshalMessage.specCC (GF := GF) (hG := hG) := by
  intro cc v d bs dq hcc
  wp_start as ⟨Hcc, Hd⟩
  wp_auto
  wp_apply (wp_Unmarshal d bs dq cc v) $$ [$Hd $Hcc] as %err ⟨Hd, Hr⟩
  unfold isConfChangeEncoding at hcc
  cases hm : ccDecodeV1 bs with
  | none => rw [hm] at hcc; cases hcc
  | some m =>
    icases Hr with ⟨%he, Hown⟩
    subst he
    wp_auto
    iapply HΦ
    iframe Hd
    iexists m
    iframe Hown
    ipureintro; rfl

/-- **`MustUnmarshalMessage`**, both cases. -/
theorem pbutil.MustUnmarshalMessage.wp_proof [go_etcd_io.raft.v3.Assumptions]
    [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
    (wp_Unmarshal : proto.UnmarshalConfChange.spec (GF := GF) (hG := hG)) :
    pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG) :=
  ⟨pbutil.MustUnmarshalMessage.wp_proofCC wp_Unmarshal, pbutil.MustUnmarshalMessage.wp_proofIRR⟩

end proof

end EtcdGrove
end Perennial
