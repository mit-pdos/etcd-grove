/-
`(*EtcdServer).RaftHandler()` (`server.go`): its body, `s.r.transport.Handler()`. Lean-first (no
Rocq counterpart); D21 stage M5 (2026-10-19, the user's (A)), an axiom over the names-only
transport until rafthttp stage 6d (2026-10-24), which translated it and proved it over rafthttp's
`Transport.Handler`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream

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

/-- **`s.RaftHandler()`** on member `id`'s server in the network `γn` (`srvNetMember`, which
`NewServer` gives, with its transport `τ`), for an address `a` the member owns (one of its peer
URLs' hosts): a handler of `a` for the raft protocol (`raftProto`, `http.handlerOk`), each request
it serves borrowing `srvServeRes γn τ`, and one `Handle` accepts (`http.handlerRegOk`) (an `R` of the transport's and one of its reader tokens).
`s.r.transport` is `τ.t`, frozen with every other member added as a peer: its `Handler()`
(`rafthttp.Transport.Handler`). For a run whose `httpmuxgo121` GODEBUG setting is not `"1"`
(`net.http.godebugHttpmuxgo121`, #85 7401319480: `http.mux_handlerOk_spec`'s hypothesis). -/
abbrev EtcdServer.RaftHandler.spec : Prop :=
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (a : GoString),
  (netRh γn).owner a = id →
  -- (#90 R2 (iv-b), interim) the transport mux's `404` may answer a `POST /leases` (`Transport.Handler.spec`),
  -- unless `lr`: then a handler only of what the mux of `/` and `/leases` routes to `/`
  -- (#90 R2) the mux's dispatch under the peer mux, a premise so that `lr = false` callers rest on no `http.mux_handlerFor`
  ∀ lr : Bool, (lr = false → raftNfVac (netRh γn)) →
  (lr = true → http.mux_handlerFor_spec (raftHttpNet (netRh γn))) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvNetMember γn s id τ }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RaftHandler")) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
      (bif lr then http.handlerFor (raftHttpNet (netRh γn)) a (srvServeRes γn τ) [go!"/", go!"/leases"] go!"/" h
      else http.handlerOk (raftHttpNet (netRh γn)) a (srvServeRes γn τ) h) }}

end spec

end EtcdGrove
end Perennial
