/-
**The schemas of QuePaxa's `Consensus` gRPC messages** (#37 S4, 2026-12-04, pb37-h-qpx): the level schemas
(`FieldSchema`, `UfWire.lean`) of the six messages of `replica/src/consensus.proto` (proto3) and of the
nested messages they reach, for their wire contents (`Pb<T>Wire.lean`), as `PbSchemaEtcd.lean`'s for etcd's
(no arm in `pbSchemaOf`: `pbMsg` of these types claims `ufWire []`, and each wire content states its unknown
fields' validity at its schema here). Written by hand, as `client.ClientBatch`'s `cbSchema`
(`etc/gen-pbschema.py` has no QuePaxa target: QuePaxa is a Go module of its own); checked against the
registered descriptors by `TestConsensusSchemas` (`examples/dsverify/quepaxa/examples/raxospb/
consensus_schema_test.go`). Every field number is below 16 (one-byte tags); no repeated scalar but
`string`s (length-delimited only: no packed form). Pure: no Go type.
-/
module

public import Proof.google_golang_org.protobuf.proto.UfWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb

/-- `Empty`: no field. -/
def qpEmptySchema : FieldSchema := []

/-- `DecideRequest`: 1 `ids` (repeated string). -/
def qpDecReqSchema : FieldSchema := [(1, [2])]

/-- `Decisions.DecidedSlot`: 1 `index` (int64), 2 `ids` (repeated string), 3 `proposer` (int64). -/
def qpDecSlotSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [0])]

/-- `Decisions`: 5 `decidedSlots` (repeated `Decisions.DecidedSlot`). -/
def qpDecsSchema : FieldSchema := [(5, [2])]

/-- `DecideResponse.ClientBatch.SingleMessage`: 1 `message` (string). -/
def qpDrSingleSchema : FieldSchema := [(1, [2])]

/-- `DecideResponse.ClientBatch`: 1 `sender` (int64), 2 `messages` (repeated `SingleMessage`), 3 `id`
(string). -/
def qpDrBatchSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2])]

/-- `DecideResponse`: 1 `client_batches` (repeated `DecideResponse.ClientBatch`). -/
def qpDecRespSchema : FieldSchema := [(1, [2])]

/-- `RecorderResponse.Proposal`: 1 `priority`, 2 `proposer_id`, 3 `thread_id` (int64), 4 `ids` (repeated
string). -/
def qpRrPropSchema : FieldSchema := [(1, [0]), (2, [0]), (3, [0]), (4, [2])]

/-- `RecorderResponse`: 1 `S` (int64), 2 `F`, 3 `M` (`RecorderResponse.Proposal`), 4
`ClientBatchesNotFound` (bool). -/
def qpRrSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2]), (4, [0])]

/-- `ProposerMessage.ClientBatch.SingleMessage`: 1 `message` (string). -/
def qpPmSingleSchema : FieldSchema := [(1, [2])]

/-- `ProposerMessage.ClientBatch`: 1 `sender` (int64), 2 `messages` (repeated `SingleMessage`), 3 `id`
(string). -/
def qpPmBatchSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2])]

/-- `ProposerMessage.Proposal`: 1 `priority`, 2 `proposer_id`, 3 `thread_id` (int64), 4 `ids` (repeated
string), 5 `client_batches` (repeated `ProposerMessage.ClientBatch`). -/
def qpPmPropSchema : FieldSchema := [(1, [0]), (2, [0]), (3, [0]), (4, [2]), (5, [2])]

/-- `ProposerMessage.DecidedSlot`: 1 `index` (int64), 2 `ids` (repeated string), 3 `proposer` (int64). -/
def qpPmSlotSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [0])]

/-- `ProposerMessage`: 1 `sender`, 2 `index` (int64), 3 `P` (`ProposerMessage.Proposal`), 4 `S` (int64), 5
`decidedSlots` (repeated `ProposerMessage.DecidedSlot`). -/
def qpPmSchema : FieldSchema := [(1, [0]), (2, [0]), (3, [2]), (4, [0]), (5, [2])]

/-- `ufWire` at any schema implies it at the empty one (every record routed; `PbRespHeader.lean`'s
`ufWire_nilSchema`, whose module imports etcd's translation). -/
theorem qpUfWire_nilSchema {s : FieldSchema} {uf : List w8} (h : ufWire s uf) : ufWire [] uf := by
  induction h with
  | nil => exact .nil
  | cons num wt tag v rest ht hv _ _ ih =>
    exact .cons num wt tag v rest ht hv (fun p hp => by simp at hp) ih

end QpxPb
end EtcdGrove
end Perennial
