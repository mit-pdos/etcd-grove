/-
**The pieces of `Serve_dist.kvNR.law` kvnr has not proved, named** (hServe kvnr item 3, 2026-12-10): the
gaps its proof (`ServeKvNRLinked.lean`) takes as hypotheses: the `Put`, `DeleteRange` and `Compact`
conjuncts (and a writing `Txn`'s error, `v3rpc.txnWriteNR.law`, `KVAnsNR.lean`). (`kvNRim.law`, the law
with G1d's premise on grpc-prometheus's interceptor, retired into `kvNR.law` with G1d.) Defs only. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **GAP (kvnr, 2026-12-10): `put`'s conjunct of `kvNR.law`** (a named hypothesis of
`Serve_dist.kvNR_law_of`, not proved): its run through etcd's chain returns no refusal. Its
handler chain is as `Range`'s (`client/v3/KvNRRangeLinked.lean`); what is missing is that the server's
error for it gives no refusal at an auth-off member, which the server's rows do not record yet
(ledger drafts G2, G4: `propFailIs`'s auth disjunct, Compact's errors). -/
abbrev Serve_dist.kvNR_put.gap : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvSame γr.kv γk →
    receiptBound GF ≤ 2 ^ 62 → srvLevels (GF := GF) → sint.Z n = (client.etcdMaxTxnOps : Int) →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        -- (kvnr G1a, il half, 2026-12-10; im's with G1d) the log interceptor refuses nothing
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ grpcRunNRMd (Req := pbPutRequest) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdPutSpecVW (GF := GF) γk wl))

/-- **GAP (kvnr, 2026-12-10): `delete`'s conjunct of `kvNR.law`** (a named hypothesis of
`Serve_dist.kvNR_law_of`, not proved): its run through etcd's chain returns no refusal. Its
handler chain is as `Range`'s (`client/v3/KvNRRangeLinked.lean`); what is missing is that the server's
error for it gives no refusal at an auth-off member, which the server's rows do not record yet
(ledger drafts G2, G4: `propFailIs`'s auth disjunct, Compact's errors). -/
abbrev Serve_dist.kvNR_delete.gap : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvSame γr.kv γk →
    receiptBound GF ≤ 2 ^ 62 → srvLevels (GF := GF) → sint.Z n = (client.etcdMaxTxnOps : Int) →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        -- (kvnr G1a, il half, 2026-12-10; im's with G1d) the log interceptor refuses nothing
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ grpcRunNRMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdDeleteSpecVW (GF := GF) γk wl))

/-- **GAP (kvnr, 2026-12-10): `compact`'s conjunct of `kvNR.law`** (a named hypothesis of
`Serve_dist.kvNR_law_of`, not proved): its run through etcd's chain returns no refusal. Its
handler chain is as `Range`'s (`client/v3/KvNRRangeLinked.lean`); what is missing is that the server's
error for it gives no refusal at an auth-off member, which the server's rows do not record yet
(ledger drafts G2, G4: `propFailIs`'s auth disjunct, Compact's errors). -/
abbrev Serve_dist.kvNR_compact.gap : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvSame γr.kv γk →
    receiptBound GF ≤ 2 ^ 62 → srvLevels (GF := GF) → sint.Z n = (client.etcdMaxTxnOps : Int) →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        -- (kvnr G1a, il half, 2026-12-10; im's with G1d) the log interceptor refuses nothing
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ grpcRunNRMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdCompactSpecV (GF := GF) γk))

end laws

end etcd_dist
end EtcdGrove
end Perennial
