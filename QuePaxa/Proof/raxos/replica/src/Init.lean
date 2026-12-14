/-
Package initialization of `raxos.replica.src`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`srcState`, `Base.lean`): `Consensus_ServiceDesc` holds, read-only for good,
the descriptor of service `Consensus` (its three methods with their generated handlers, no
streams (an empty slice, read-only), its `HandlerType` the typed nil `(*ConsensusServer)(nil)`). Its initializer allocates
and sets the translated gRPC service descriptor (a `grpc.ServiceDesc` literal), initializes its
imports and runs the trusted initializers of protoc-gen-go's descriptor tables and `init` (models
in `TrustedCode/` that do nothing).
-/
module

public import QuePaxa.Proof.raxos.replica.src.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.fmt.Link
public import Proof.github_com.go_redis.redis.v8.Init
public import Perennial.Proof.io.Link
public import Perennial.Proof.log.Link
public import Perennial.Proof.math.rand.Link
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Proof.bufio.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.status.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.google_golang_org.protobuf.runtime.protoimpl.Init
public import Proof.models_lab.pbcodec.Init
public import Proof.net.Init
public import Proof.os.Init
public import QuePaxa.Proof.raxos.common.Init
public import QuePaxa.Proof.raxos.configuration.Init
public import QuePaxa.Proof.raxos.proto.Init
public import QuePaxa.Proof.raxos.proto.client.Init
public import QuePaxa.Proof.gopkg_in.yaml_v2.Init
public import Proof.encoding.gob.Init

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

end Perennial
