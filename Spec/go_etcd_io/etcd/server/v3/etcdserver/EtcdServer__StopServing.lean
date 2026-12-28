/-
Spec of `(s *EtcdServer) StopServing(f func())` (package `go.etcd.io/etcd/server/v3/etcdserver`, `drain.go`): the
server's stop runs `f`, which stops a front end, and waits for it. Lean-first (no Rocq counterpart; #102 item 6,
2026-12-27).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.StopServing(f)`**, any goroutine, with a reader slot of `wgMu` and its level-5 token, of a function `f` that
runs once the server is stopping (`goStopped`): in a goroutine the server's stop waits for (`goRunning`, on its token
but level 0), or, if the server is stopping already, in the caller. On a server that is never stopped `f` never runs, and
its triple follows from the caller's evidence (`goStopped_never`). So this says nothing of what `f` does: a member that
serves gRPC gives up its right to stop, and `grpc.Server.Stop` is not reached. -/
abbrev EtcdServer.StopServing.spec : Prop :=
  ∀ (s : Loc) (γ : GoNames) (f : GoFunc) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvWgReaderAt s γ ∗ levelTok 5 ∗ P ∗ {{ P ∗ goStopped γ }} (App (Val #f) (Val #())) {{ RET #(); True }} }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"StopServing")) (Val #f))
  {{ RET #(); srvWgReaderAt s γ ∗ levelTok 5 }}

end spec

end EtcdGrove
end Perennial
