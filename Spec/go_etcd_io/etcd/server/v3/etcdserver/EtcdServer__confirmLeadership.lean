/-
`s.confirmLeadership()` (`server.go`), the read-index half of `ensureLeadership`, which
etcd-io/etcd#22850 moved into its own function so that `revokeExpiredLeases` confirms leadership
with the cluster without `ensureLeadership`'s `isActive` shortcut (pr-nocrash/etcd-22850). Lean-first
(no Rocq counterpart); vocabulary `LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.confirmLeadership()`**, any goroutine, with the request side's and the read side's server
facts (as `ensureLeadership.spec`), a reader slot of the logger's lock (`srvLgReader`: `Logger()`) and
one of the read loop's (`srvReadReader`: `LinearizableReadNotify`'s), which it returns: a boolean.

It logs (`s.Logger()`), waits for a linearizable read (`s.read.LinearizableReadNotify` on
`context.WithTimeout(s.ctx, s.Cfg.ReqTimeout())`) and compares raft's `Status().Lead` with the member's
id. It writes nothing the model sees. Unlike `ensureLeadership` it reads no tick, so it takes no
level of a thread token. -/
abbrev EtcdServer.confirmLeadership.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM E.authOn s E ρ ∗ isServerReadM E.authOn s E γr ∗ srvLgReader s ∗
      srvReadReader s γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"confirmLeadership")) (Val #()))
  {{ (b : Bool), RET #b; srvLgReader s ∗ srvReadReader s γr }}

end spec

end EtcdGrove
end Perennial
