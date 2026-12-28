/-
The trust boundary: `v3rpc.logUnaryRequestStats` (`v3rpc/interceptor.go`, names-only; unit
P3b): zap's logger (`Core().Enabled`, `Debug`, `Warn`), grpc's `peer.FromContext`, protobuf's
`proto.Size` and the messages' stringers (`pb.NewLoggablePutRequest`, `NewLoggableTxnRequest`).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `v3rpc.logUnaryRequestStats.implOk`, of that body, with the model witness
`v3rpc.logUnaryRequestStats.implOk_witness`, and `v3rpc.logUnaryRequestStats.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `v3rpc.logUnaryRequestStats.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/logUnaryRequestStats.lean`) of a body `impl` in place of the table entry. -/
abbrev v3rpc.logUnaryRequestStats.implSpec (impl : val) : Prop :=
  ∀ (ctx : GoInterfaceOk) (lg : Loc) (warn : w64) (info : Loc) (start : time.Time)
    (req resp : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      zapLoggerOk lg ∗ srvInfoIs info ∗ peer.peerCtxOk ctx ∗
      EtcdPb.reqLogOk req ∗ EtcdPb.respLogOk resp }}
    (App (App (App (App (App (App (App (Val impl)
      (Val #(GoInterface.ok ctx)))
      (Val #lg)) (Val #warn)) (Val #info)) (Val #start)) (Val #req)) (Val #resp))
  {{ RET #(); True }}

include sem in
/-- **Trust boundary**: `v3rpc.logUnaryRequestStats.spec` of the `opaque` body `go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `v3rpc.logUnaryRequestStats.wp_proof` over the entry itself, which an instance could bind to another body. (2026-12-28) Its KV messages are
frozen and well formed (`EtcdPb.reqLogOk`, `respLogOk`); until then it claimed the triple of any `req` and
`resp`, which was false of Go (`nonissues/etcd-log-unary-stats-malformed-message.md`). The function reads no
other message: its type switch on `resp` has the arms Range, Put, DeleteRange and Txn, each calling `proto.Size`
and a stringer on the request and response of its own kind only, and the default arm sets the counts and sizes to -1. -/
axiom v3rpc.logUnaryRequestStats.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] : v3rpc.logUnaryRequestStats.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats.impl

/-- **A model of `go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats.impl`**: the body that returns has `v3rpc.logUnaryRequestStats.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `v3rpc.logUnaryRequestStats.implOk` into this theorem. -/
theorem v3rpc.logUnaryRequestStats.implOk_witness :
    v3rpc.logUnaryRequestStats.implSpec (GF := GF) (hG := hG)
      (λ: "ctx", λ: "lg", λ: "warn", λ: "info", λ: "start", λ: "req", λ: "resp", #() : val) := by
  intro ctx lg warn info start req resp
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `v3rpc.logUnaryRequestStats.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem v3rpc.logUnaryRequestStats.wp_proof : v3rpc.logUnaryRequestStats.spec (GF := GF) (hG := hG) := by
  unfold v3rpc.logUnaryRequestStats.spec
  simp only [func_unfold]
  exact v3rpc.logUnaryRequestStats.implOk

end link

end EtcdGrove
end Perennial
