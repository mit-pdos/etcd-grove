/-
`(*Transport).Handler()` (`transport.go`; rafthttp stage 6c, its statement over the transport's
state in 6d, 2026-10-24). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`t.Handler()`** on a frozen transport whose recorded peers cover every other member of the
network (a static cluster's, all added before the freeze), of the member owning the address `a`:
a handler of `a` for the raft protocol (`raftProto`), lending each invocation an `R` and one of
the lock's reader tokens. A mux of the pipeline handler (`/raft`), the stream handler
(`/raft/stream/`), the snapshot handler (`/raft/snapshot`, the snapshot stream's axiom) and the
prober's (`/raft/probing`): a handler `Handle` accepts (`http.handlerRegOk`: the mux, a non-nil pointer). For a run whose `httpmuxgo121` GODEBUG setting is not `"1"`
(`net.http.godebugHttpmuxgo121`, #85 7401319480: `http.mux_handlerOk_spec`'s hypothesis). (#90 R2 (iv-b), interim)
Over a network whose not-found evidence is vacuous (`raftNfVac`): the mux's own `404` may answer a `POST /leases`.
(#90 R2) With `lr` (the transport mux under a peer mux that routes `/leases` elsewhere, `http.mux_handlerFor`), no
such premise: a handler only of what the mux of `/` and `/leases` routes to `/`, never a `/leases` request;
that mux's dispatch (`http.mux_handlerFor_spec`) is then a premise, so that `lr = false` callers rest on no
`http.mux_handlerFor`. -/
abbrev rafthttp.Transport.Handler.spec : Prop :=
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (γn : NetNames GF) (t : Loc) (c : TrN GF) (a : GoString),
  (netRh γn).owner a = c.lid → (∀ f, (netRh γn).member f → f ≠ c.lid → f ∈ c.L) →
  ∀ lr : Bool, (lr = false → raftNfVac (netRh γn)) →
  (lr = true → http.mux_handlerFor_spec (raftHttpNet (netRh γn))) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      trState γn t c }}
    (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Handler")) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
      (bif lr then http.handlerFor (raftHttpNet (netRh γn)) a iprop(c.R ∗ transportTok γn t c)
        [go!"/", go!"/leases"] go!"/" h
      else http.handlerOk (raftHttpNet (netRh γn)) a iprop(c.R ∗ transportTok γn t c) h) }}

end spec

end EtcdGrove
end Perennial
