/- Snapshot message models shared by the registry and the codec proofs.
No transport or codec implementation proofs are needed for the registry. -/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

def snapshotRequestEnc (c : SnapshotReqC) (bs : List w8) : Prop :=
  c.uf = [] ∧ bs = snapshotReqEnc c

abbrev pbSnapshotRequestT : StreamMsgT GF where
  ty := etcdserverpb.SnapshotRequest.ty
  M := SnapshotReqC
  cnt := .ofInjective (fun c => Pos.Countable.encode c.uf)
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)
  tree := snapshotReqTree
  send l c := iprop(snapshotReqOwnC l c ∗ ⌜c.uf = []⌝)
  wireLen := snapshotReqSize
  recv := snapshotReqOwnC
  own := snapshotReqAny
  enc := some snapshotRequestEnc

@[instance_reducible] def snapshotHeaderCountable : Pos.Countable HdrC :=
  .ofInjective (fun h => Pos.Countable.encode
    (h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId, h.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

@[instance_reducible] def snapshotResponseCountable : Pos.Countable SnapshotRespC := by
  letI := snapshotHeaderCountable
  exact .ofInjective (fun c => Pos.Countable.encode
    (c.header, c.remainingBytes, c.blob, c.version, c.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-- Version is a proto3 string. Blob and the unknown fields are bytes. -/
def snapshotFrameOk (c : SnapshotRespC) : Prop :=
  models_lab.pbcodec.utf8Valid c.version = true ∧ snapshotRespSize c < grpcMsgMax

def snapshotRespSend (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(snapshotRespRoC l c ∗ ⌜snapshotFrameOk c⌝)

instance snapshotRespSend_persistent (l : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespSend (GF := GF) l c) := by
  unfold snapshotRespSend; infer_instance

def snapshotRespRecv (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(snapshotRespOwnC l c ∗ ⌜snapshotFrameOk c⌝)

def snapshotRepEnc (c : SnapshotRespC) (bs : List w8) : Prop :=
  snapshotFrameOk c ∧ snapshotRespUfValid c ∧ bs = snapshotRespEnc c

/-- The message is the entire wire content, including header presence and
the unknown fields at both levels. The wire length is exact. -/
abbrev pbSnapshotResponseS : StreamMsg GF where
  ty := etcdserverpb.SnapshotResponse.ty
  M := SnapshotRespC
  cnt := snapshotResponseCountable
  tree := snapshotRespTree
  send := snapshotRespSend
  wireLen := snapshotRespSize
  recv := snapshotRespRecv
  own := snapshotRespAny

/-- The response tree omits unknown fields at both levels. The sender
constructs fresh literals, so the decoder can retain its full content model. -/
abbrev pbSnapshotResponseT : StreamMsgT GF :=
  { pbSnapshotResponseS with
    enc := some snapshotRepEnc
    send := fun l c => iprop(snapshotRespSend l c ∗
      ⌜c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []⌝) }

end Perennial.EtcdGrove
