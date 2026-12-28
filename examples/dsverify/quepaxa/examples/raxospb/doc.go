// Package raxospb holds only tests: the evidence for the Lean wire models of QuePaxa's protobuf
// messages (notes/quepaxa-plain-plan.md §8 step 1, §9 axioms 1-8), checked against protobuf-go
// (v1.36.12, raxos's go.mod) and grpc-go's proto codec (v1.84.0):
//
//   - clientbatch_test.go: client.ClientBatch, which QuePaxa's proxies and clients send with
//     proto.Marshal/proto.Unmarshal (clientwrapper.go), against the Lean cbEnc, cbSchema and
//     cbSingleSchema (QuePaxa/Proof/raxos/proto/client/PbClientBatch.lean; until 2026-12-03 the
//     axioms cbEncC_ok and pbClientBatchC_reg, now a theorem and deleted: PbCodecOk is proved);
//   - clientbatch_adv_test.go: the same with adversarial unknown fields at both levels;
//   - consensus_schema_test.go: the hand-written Lean schemas of the Consensus messages and their nested
//     messages (QuePaxa/Proof/raxos/replica/src/PbConsensusSchema.lean, #37 S4) against the descriptors;
//   - consensus_test.go: the six messages of the Consensus gRPC service, against the Lean enc* of
//     QuePaxa/Proof/raxos/Msg.lean (each instance's wireLen in
//     QuePaxa/Proof/raxos/replica/src/*Codec.lean; until 2026-12-28 the axioms pb*T_reqReg and
//     pb*T_repReg, now proved: a cross-check).
//
// Nothing here is translated (goose's package list for the project does not name it).
package raxospb
