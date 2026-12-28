/-
Package initialization of `go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`electionDescs`, `v3election/Base.lean`): its service descriptor `Election_ServiceDesc`,
read-only, with its methods and streams exactly. Its initializer allocates and sets the descriptor (a translated
`grpc.ServiceDesc` literal) and runs its existing file descriptor registration model.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Base
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.google_golang_org.protobuf.runtime.protoimpl.Init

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
