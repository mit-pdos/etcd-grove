/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/txnPrefix__Commit.lean`. Lean-first.

UNFINISHED (#100 GAP 4, 2026-12-19): `unprefixTxnResponse` needs every key of the inner reply's responses at
least `(p ++ q).length` long (`OpRespM.keysGeL`), which the inner view's `txnOutV` does not give: `opRespRel`
(`client/v3/KVService.lean`) leaves a put's previous key-value and a delete's previous key-values unconstrained.
Strengthening it changes the statement of `Serve_dist.wp_proof` (through `etcdAddrAtW`, `etcdSvcW`, `etcdKvSvcW`,
`etcdTxnSpecVLW`, `txnStOkV`) and of the dist axioms over `etcdAddrAt`: waiting on coordinator-E
(`/shared/tmp/etcd-grove-d4/dec19/ns100-wrap.md`, "GAP 4").
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__Commit
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixTxnResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem txnPrefix.Commit.wp_proof
    (wp_unprefix : kvPrefix.unprefixTxnResponse.spec (GF := GF) (hG := hG)) :
    txnPrefix.Commit.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end EtcdGrove
end Perennial
