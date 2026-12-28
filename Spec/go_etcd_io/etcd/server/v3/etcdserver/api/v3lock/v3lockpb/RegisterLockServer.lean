/-
`v3lockpb.RegisterLockServer(gs, srv)` (`server/etcdserver/api/v3lock/v3lockpb`, generated; real start-up P10). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.Registered

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.Assumptions]

/-- `RegisterLockServer(gs, srv)` on a server being built that has no `v3lockpb.Lock` service yet, with a service value of
the right method set (`lockSrvOk`: Go's type checker's fact), registers the service: its methods and streams
(`lockRegs`, `lockSRegs`), exactly the descriptor's. Nothing is asked of the service value's methods: registering
does not call them, and what a server serves is what its service table says (`grpcServes`), which need not name
them (`grpcServes_append`). -/
abbrev v3lockpb.RegisterLockServer.spec : Prop :=
  ∀ (gs : Loc) (srv : GoInterface) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb ∗
      grpcSrvNew (GF := GF) gs ics sics svcs regs sregs ∗ ⌜go!"v3lockpb.Lock" ∉ svcs⌝ ∗ ⌜v3lockpb.lockSrvOk srv⌝ }}
    (App (App (Val (@! v3lockpb.RegisterLockServer))
      (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs : GoInterface))) (Val #srv))
  {{ RET #(); grpcSrvNew gs ics sics (svcs ++ [go!"v3lockpb.Lock"]) (regs ++ v3lockpb.lockRegs srv)
      (sregs ++ v3lockpb.lockSRegs srv) }}

end spec

end EtcdGrove
end Perennial
