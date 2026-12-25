/-
Package initialization for the Lock service's server `server/v3/etcdserver/api/v3lock` and its
messages `v3lockpb` (the auth plan's A3c, 2026-10-24; `notes/decisions.md`, "A3c of the auth plan:
Lock and Election"): `v3lockpb`'s is its service descriptor (`lockDescs`),
`v3lock` has none (`True`). Proved from `initialize'` (`Init.lean`). Lean-first (no
Rocq counterpart).
-/
module

public import Code.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock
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

/-- **`v3lockpb`'s fact: its `ServiceDesc`** (`Lock_ServiceDesc`, a generated literal, never written; real start-up P10,
2026-12-25, `True` until then): its service name, handler type, methods and streams exactly, with their generated
handlers and stream kinds. What `RegisterLockServer` registers. -/
abbrev go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.lockDescs : IProp GF :=
  open go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb in
  iprop(∃ (mds : List google_golang_org.grpc.MethodDesc) (sds : List google_golang_org.grpc.StreamDesc),
    go_etcd_io.etcd.cache.v3.pbDescIs (globalAddr Lock_ServiceDesc) go!"v3lockpb.Lock"
      (interface.mkOk (go.GoType.PointerType LockServer.ty) #(null : Loc)) mds sds ∗
    ⌜mds.map (fun md => (md.MethodName', (#md.Handler' : val))) =
        [(go!"Lock", @! _Lock_Lock_Handler),
         (go!"Unlock", @! _Lock_Unlock_Handler)] ∧
      sds.map (fun sd => (sd.StreamName', (#sd.Handler' : val), sd.ServerStreams', sd.ClientStreams')) =
        []⌝)

instance v3lockpb_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb :=
  define_is_pkg_init go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.lockDescs
instance v3lockpb_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb :=
  build_get_is_pkg_init_wf

/-- `v3lockpb`'s package fact. -/
theorem go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.lockDescs_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb ⊢
      go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.lockDescs := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb

instance v3lock_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock :=
  define_is_pkg_init iprop(True)
instance v3lock_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock :=
  build_get_is_pkg_init_wf

end init

end Perennial
