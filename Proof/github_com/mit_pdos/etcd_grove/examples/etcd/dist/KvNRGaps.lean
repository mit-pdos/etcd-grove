/-
**`Serve_dist.kvNR.law` with the pieces kvnr has not proved named** (hServe kvnr item 3, 2026-12-10; at lean's
shape, `kvCongr` and `Txn` at `etcdTxnSpecVLW`, rpc-serve 2026-12-12):
`kvNRim.law` (the law with G1d's premise on grpc-prometheus's interceptor) and the gaps its proof
(`ServeKvNRLinked.lean`) takes as hypotheses: the `Put`, `DeleteRange` and `Compact` conjuncts (a
writing `Txn`'s error, `v3rpc.txnWriteNR.law`, was one until 2026-12-12). Defs only. Lean-first (no Rocq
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

/-- **`Serve_dist.kvNR.law` with grpc-prometheus's interceptor refusing nothing** (kvnr, 2026-12-10):
the law's text with the premise G1d adds (`srvInterceptorNR im`; ledger row "G1a (il half; im half
with G1d)"). Once G1d lands, `kvNR.law` is this. -/
abbrev Serve_dist.kvNRim.law : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvCongr γr.kv γk →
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
        -- (G1d, awaiting its axiom review) grpc-prometheus's interceptor refuses nothing
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ (grpcRunNRMd (Req := pbPutRequest) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdPutSpecVW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbRangeRequest) (Rep := pbRangeResponse) (@! etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdRangeSpecV (GF := GF) γk) ∗
        grpcRunNRMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdDeleteSpecVW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbTxnRequest) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdTxnSpecVLW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdCompactSpecV (GF := GF) γk)))

/-- **GAP (kvnr, 2026-12-10): `put`'s conjunct of `kvNRim.law`** (a named hypothesis of
`Serve_dist.kvNRim_law_of`, not proved): its run through etcd's chain returns no refusal. Its
handler chain is as `Range`'s (`client/v3/KvNRRangeLinked.lean`); what is missing is that the server's
error for it gives no refusal at an auth-off member, which the server's rows do not record yet
(ledger drafts G2, G4: `propFailIs`'s auth disjunct, Compact's errors). -/
abbrev Serve_dist.kvNR_put.gap : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvCongr γr.kv γk →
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
        -- (G1d, awaiting its axiom review) grpc-prometheus's interceptor refuses nothing
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ grpcRunNRMd (Req := pbPutRequest) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdPutSpecVW (GF := GF) γk wl))

/-- **GAP (kvnr, 2026-12-10): `delete`'s conjunct of `kvNRim.law`** (a named hypothesis of
`Serve_dist.kvNRim_law_of`, not proved): its run through etcd's chain returns no refusal. Its
handler chain is as `Range`'s (`client/v3/KvNRRangeLinked.lean`); what is missing is that the server's
error for it gives no refusal at an auth-off member, which the server's rows do not record yet
(ledger drafts G2, G4: `propFailIs`'s auth disjunct, Compact's errors). -/
abbrev Serve_dist.kvNR_delete.gap : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvCongr γr.kv γk →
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
        -- (G1d, awaiting its axiom review) grpc-prometheus's interceptor refuses nothing
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ grpcRunNRMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdDeleteSpecVW (GF := GF) γk wl))

/-- **GAP (kvnr, 2026-12-10): `compact`'s conjunct of `kvNRim.law`** (a named hypothesis of
`Serve_dist.kvNRim_law_of`, not proved): its run through etcd's chain returns no refusal. Its
handler chain is as `Range`'s (`client/v3/KvNRRangeLinked.lean`); what is missing is that the server's
error for it gives no refusal at an auth-off member, which the server's rows do not record yet
(ledger drafts G2, G4: `propFailIs`'s auth disjunct, Compact's errors). -/
abbrev Serve_dist.kvNR_compact.gap : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), ρ.kv.au = false → ρ.rd = γr → kvCongr γr.kv γk →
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
        -- (G1d, awaiting its axiom review) grpc-prometheus's interceptor refuses nothing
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
