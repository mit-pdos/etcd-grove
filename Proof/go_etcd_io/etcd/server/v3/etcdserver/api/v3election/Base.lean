/-
Package initialization for the Election service's server `server/v3/etcdserver/api/v3election`
and its messages `v3electionpb` (the auth plan's A3c, 2026-10-24; `notes/decisions.md`, "A3c of
the auth plan: Lock and Election"): `v3electionpb`'s is its service descriptor (`electionDescs`); `v3election`'s is that
`ErrMissingLeaderKey` holds a fixed non-nil error (`errors.New`, `election.go`), which `Proclaim`
and `Resign` return for a request without a leader. Proved from `initialize'` (`Init.lean`). Lean-first (no
Rocq counterpart).
-/
module

public import Code.go_etcd_io.etcd.server.v3.etcdserver.api.v3election
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutex
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`v3electionpb`'s fact: its `ServiceDesc`** (`Election_ServiceDesc`, a generated literal, never written; real start-up P10,
2026-12-25, `True` until then): its service name, handler type, methods and streams exactly, with their generated
handlers and stream kinds. What `RegisterElectionServer` registers. -/
abbrev go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.electionDescs : IProp GF :=
  open go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb in
  iprop(∃ (mds : List google_golang_org.grpc.MethodDesc) (sds : List google_golang_org.grpc.StreamDesc),
    go_etcd_io.etcd.cache.v3.pbDescIs (globalAddr Election_ServiceDesc) go!"v3electionpb.Election"
      (interface.mkOk (go.GoType.PointerType ElectionServer.ty) #(null : Loc)) mds sds ∗
    ⌜mds.map (fun md => (md.MethodName', (#md.Handler' : val))) =
        [(go!"Campaign", @! _Election_Campaign_Handler),
         (go!"Proclaim", @! _Election_Proclaim_Handler),
         (go!"Leader", @! _Election_Leader_Handler),
         (go!"Resign", @! _Election_Resign_Handler)] ∧
      sds.map (fun sd => (sd.StreamName', (#sd.Handler' : val), sd.ServerStreams', sd.ClientStreams')) =
        [(go!"Observe", @! _Election_Observe_Handler, true, false)]⌝)

instance v3electionpb_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb :=
  define_is_pkg_init go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.electionDescs
instance v3electionpb_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb :=
  build_get_is_pkg_init_wf

/-- `v3electionpb`'s package fact. -/
theorem go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.electionDescs_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb ⊢
      go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.electionDescs := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb

namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3election

/-- The package's fact: `ErrMissingLeaderKey` holds a fixed non-nil error (`election.go`). -/
def v3electionInit : IProp GF :=
  iprop(∃ e : GoInterfaceOk, globalAddr ErrMissingLeaderKey ↦□ GoInterface.ok e)

instance v3electionInit_persistent : Persistent (v3electionInit (GF := GF)) := by
  unfold v3electionInit; infer_instance

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election :=
  define_is_pkg_init v3electionInit
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.api.v3election

end init

end Perennial
