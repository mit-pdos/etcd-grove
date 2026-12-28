/-
Package initialization of `github_com.grpc_ecosystem.grpc_gateway.v2.runtime`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its variables and runs their translated initializers:
`DefaultContextTimeout`, `malformedHTTPHeaders` (a map literal), `convFromType` (a map from kinds to the
conversion functions' `reflect.ValueOf`), the two errors, `currentQueryParser` and `defaultMarshaler` (a literal of
literals of constants). Goose `[[skip]]`s the others (`runtime.toml` says why).
-/
module

public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.encoding.base64.Init
public import Proof.encoding.json.Init
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule.Init
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Init
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.google_golang_org.genproto.googleapis.api.httpbody.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.grpclog.Init
public import Proof.google_golang_org.grpc.health.grpc_health_v1.Init
public import Proof.google_golang_org.grpc.metadata.Init
public import Proof.google_golang_org.grpc.status.Init
public import Proof.google_golang_org.protobuf.encoding.protojson.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.google_golang_org.protobuf.types.known.emptypb.Init
public import Proof.google_golang_org.protobuf.types.known.fieldmaskpb.Init
public import Proof.google_golang_org.protobuf.types.known.timestamppb.Init
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.Init
public import Proof.net.http.Init
public import Proof.net.textproto.Init
public import Proof.net.url.Init
public import Proof.regexp.Init
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.errors.NewVar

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
