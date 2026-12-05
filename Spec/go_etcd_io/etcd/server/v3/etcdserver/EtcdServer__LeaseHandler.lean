/-
`s.LeaseHandler()` (`server.go:643-649`): the peer mux's `/leases` and `/leases/internal` handler,
`leasehttp.NewHandler(s.lessor, s.ApplyWaitCommit)`. Lean-first (no Rocq counterpart); #85
(2026-12-05, `notes/newpeerhandler-assembly.md` §5 item 3), for `etcdhttp.newPeerHandler`'s proof. Not
linked: the handler's `ServeHTTP` is not linked yet (its two `sorry`s).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs

@[expose] public section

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

/-- **`s.LeaseHandler()`**, at a server whose lessor is the lessor of `γl` (`srvLessorRd`, with its
reader pool: `NewHandler`'s premises; a deployment's lessor is never nil, so Go's `nil` branch is not
taken) and whose read side is set up (`isServerReadM`: `ApplyWaitCommit`'s premise), with at most
`2^29` live threads (`NewHandler`'s `2^30 - 1`, at the next power of two below it, as a leading instance
binder: `notes/bounds-plan.md`, B1): a handler `Handle` accepts (`handlerRegOk`, a non-nil pointer) that, on any
network whose protocol at `a` admits its answers (`leaseProtoOk`), handles what the mux routes to
`/leases` and to `/leases/internal`, borrowing a level-0 token per request. -/
abbrev EtcdServer.LeaseHandler.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] (s : Loc) (on : Bool) (E : apply.AEnv GF) (γr : ReadNames) (γl : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ isServerReadM on s E γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseHandler")) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (pats : List GoString),
        ⌜leasehttp.leaseProtoOk (H.proto a)⌝ -∗
        http.handlerFor H a (levelTok 0) pats go!"/leases" h ∗
        http.handlerFor H a (levelTok 0) pats go!"/leases/internal" h }}

end spec

end EtcdGrove
end Perennial
