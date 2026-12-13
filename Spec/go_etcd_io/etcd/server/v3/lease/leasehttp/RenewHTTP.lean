/-
**`leasehttp.RenewHTTP` at the host's protocol, with the renewal promise** (#90 lease timing, R2, 2026-12-12; ledger
"2026-12-11 R2", text 5, in the abstract form of `leasehttp/RenewProto.lean`). Proved (`RenewHTTP.wp_proof`, over `ClientDo`); it
replaced the axiom of the same name (texts 3+4's hookup, 2026-12-12). `LeaseRenew` calls it at raft's peer protocol
(`P := raftProto (netRh γn)`, `K := lease.realTimeLbX`, `rp := γn.N.renewP`, the registry `γn.rnw`).

`TimeToLiveHTTP.spec`'s form: the URL is `"http://" ++ host ++ "/leases"` of a valid host (as `LeaseRenew` builds
it from a peer URL; `NewRequest_spec`'s literal form, (U)), the round tripper a peer one
(`transport.peerRtOk`), the host set to the protocol `P` (`httpProtoAt`). New: the renewal registry `γr`, the
request knowledge `K oτ0` at the send time `oτ0`, and the law `renewProtoOk P γr K rp`; the `nil` arm gives the
promise `rp id τ0 ttl` at `oτ0 = some τ0` (`RenewHTTP` checks the answer's `ID` against `id`). The error arms are
`RenewHTTP.spec`'s.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewProto
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasehttp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease.leasehttp

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

abbrev leasehttp.RenewHTTP.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (url host : GoString)
    (rt : GoInterface) (P : http.Proto GF) (γr : GName) (K : Option Nat → IProp GF)
    (rp : w64 → Rat → w64 → IProp GF) (oτ0 : Option Nat) (nf gw : w64 → IProp GF) (og : Option w64),
  url = go!"http://" ++ host ++ go!"/leases" → http.urlHostOk host → (∀ i, og = some i → i = id) →
  leasehttp.renewProtoOk P γr K rp nf gw →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp ∗
      v3rpc.ctxDoneErr ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗
      transport.peerRtOk rt ∗ http.httpProtoAt host P ∗ leasehttp.renewRegInv γr ∗ K oτ0 ∗
      □ (∀ i : w64, ⌜og = some i⌝ -∗ gw i) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.leasehttp.RenewHTTP))
      (Val #(GoInterface.ok ctx))) (Val #id)) (Val #url)) (Val #rt))
  {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err);
      (⌜err = GoInterface.nil⌝ ∗ ⌜0 < sint.Z ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ rp id (τ0 : Rat) ttl) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ □ (∀ i : w64, ⌜og = some i⌝ -∗ nf i)) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ leasehttp.notLeaseNotFound err) }}

end spec

end EtcdGrove
end Perennial
