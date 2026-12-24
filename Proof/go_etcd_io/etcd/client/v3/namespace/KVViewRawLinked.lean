/-
Lean-first (no Rocq counterpart).

`client.kvViewRaw_law_holds`: `kvViewRaw.law` (the raw `*kv` is the view at the empty prefix,
`KVViewRaw.lean`'s `kvViewRaw_law_of`) at the client's linked specs, the owned-reply ones
(`kv.Get`/`Put`/`Delete.wp_proofO`, `txn.Commit.wp_proofO`, which `etc/gen-link.py` does not link) applied
to the client's `Link` (#100, 2026-12-19; `notes/decisions.md`, "Import tiers: a proof takes a linked lemma
as a law").
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewRaw
public import Proof.go_etcd_io.etcd.client.v3.kv__Get
public import Proof.go_etcd_io.etcd.client.v3.kv__Put
public import Proof.go_etcd_io.etcd.client.v3.kv__Delete
public import Proof.go_etcd_io.etcd.client.v3.txn__Commit
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The raw `*kv` is the view at the empty prefix**, linked. -/
theorem client.kvViewRaw_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : client.kvViewRaw.law (GF := GF) (hG := hG) :=
  client.kvViewRaw_law_of
    (kv.Get.wp_proofO client.v3.wp_NewOp client.v3.kv.wp_Do client.v3.wp_ContextError)
    (kv.Put.wp_proofO client.v3.wp_OpPut client.v3.kv.wp_Do client.v3.wp_ContextError)
    (kv.Delete.wp_proofO client.v3.wp_OpDelete client.v3.kv.wp_Do client.v3.wp_ContextError)
    client.v3.kv.wp_Do client.v3.kv.wp_Txn client.v3.txn.wp_If client.v3.txn.wp_Then client.v3.txn.wp_Else
    (txn.Commit.wp_proofO client.v3.retryKVClient.wp_Txn client.v3.wp_ContextError)

end linked

end EtcdGrove
end Perennial
