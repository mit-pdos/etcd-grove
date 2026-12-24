/-
Package initialization of `go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer compiles the paths of the services' HTTP
routes (`runtime.MustPattern(runtime.NewPattern(1, ops, pool, ""))`, proved over the gateway's code) and
stores the forwarding functions (`runtime.ForwardResponseMessage`, not called).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.io.Link
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Init
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Init
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.grpclog.Init
public import Proof.google_golang_org.grpc.metadata.Init
public import Proof.google_golang_org.grpc.status.Init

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
