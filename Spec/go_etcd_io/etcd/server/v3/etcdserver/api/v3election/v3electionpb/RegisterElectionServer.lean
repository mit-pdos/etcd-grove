/-
`v3electionpb.RegisterElectionServer(gs, srv)` (`server/etcdserver/api/v3election/v3electionpb`, generated; real start-up P10). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Registered

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api.v3election

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Assumptions]

/-- `RegisterElectionServer(gs, srv)` on a server being built that has no `v3electionpb.Election` service yet, with a service value of
the right method set (`electionSrvOk`: Go's type checker's fact), registers the service: its methods and streams
(`electionRegs`, `electionSRegs`), exactly the descriptor's. Nothing is asked of the service value's methods: registering
does not call them, and what a server serves is what its service table says (`grpcServes`), which need not name
them (`grpcServes_append`). -/
abbrev v3electionpb.RegisterElectionServer.spec : Prop :=
  ∀ (gs : Loc) (srv : GoInterface) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb ∗
      grpcSrvNew (GF := GF) gs ics sics svcs regs sregs ∗ ⌜go!"v3electionpb.Election" ∉ svcs⌝ ∗ ⌜v3electionpb.electionSrvOk srv⌝ }}
    (App (App (Val (@! v3electionpb.RegisterElectionServer))
      (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs : GoInterface))) (Val #srv))
  {{ RET #(); grpcSrvNew gs ics sics (svcs ++ [go!"v3electionpb.Election"]) (regs ++ v3electionpb.electionRegs srv)
      (sregs ++ v3electionpb.electionSRegs srv) }}

end spec

end EtcdGrove
end Perennial
