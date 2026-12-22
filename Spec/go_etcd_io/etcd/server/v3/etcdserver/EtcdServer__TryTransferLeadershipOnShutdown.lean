/-
`s.TryTransferLeadershipOnShutdown()` (`server.go:1347-1377`), the first half of the graceful stop
(`EtcdServer.Stop`). Lean-first (no Rocq counterpart); #102 item 6 (2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-- **`s.TryTransferLeadershipOnShutdown()`**, with the request side's and the read side's server facts
(`isServerReqM`, `isServerReadM`, as `MoveLeader`), a reader slot of the logger's lock and one of the
transport's peer table (`longestConnected`'s `ActiveSince`), both given back: `nil`, or a non-nil error
the server reports (`applyErrIs`): `errors.ErrUnhealthy`'s value (no voter is connected), or one of
`MoveLeader`'s two (`ErrBadLeaderTransferee`: the chosen member is gone or a learner by then;
`ErrTimeoutLeaderTransfer`: the server's context or the request timeout ended first).

**What it does not say.** `nil` is also the answer of a member that is not the leader and of a
single-voter cluster, for which nothing is tried; and of a transfer it says only what `MoveLeader`'s
`nil` does. So no answer says who leads, or that this member does not.

**Who supplies the slots.** `Stop`, its only caller but for etcd's tests, passes on its own caller's. The
transport's (`srvTrReader`) is for that caller to borrow, inside a `srvLeadTimeReader`, from `srvRevokeBuilt`
with level 2 of its thread token (`srvRevokeBuilt_innerBorrow`; `EtcdServer__Stop.lean`'s header); `Start`
returns none by itself. -/
abbrev EtcdServer.TryTransferLeadershipOnShutdown.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvLgReader s ∗ srvTrReader s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"TryTransferLeadershipOnShutdown")) (Val #()))
  {{ (err : GoInterface), RET #err; srvLgReader s ∗ srvTrReader s ∗
      (⌜err = GoInterface.nil⌝ ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
        (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrUnhealthy ↦□ err ∨
         globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrBadLeaderTransferee ↦□ err ∨
         globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutLeaderTransfer ↦□ err))) }}

end spec

end EtcdGrove
end Perennial
