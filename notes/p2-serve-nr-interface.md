# #84 part 2: the KV entries' no-refusal interface (step C → part (ii))

2026-12-05. Branch `p2-serve/2026-12-04`, step C. For the (ii) lead (zeldovich, branch `i84ii/2026-12-05`): the
exact fact `Serve_dist.specOff`'s proof takes of the five KV handlers. It is the hypothesis `h_kvNR` of
`Serve_dist.wp_proofOff` (`Proof/.../examples/etcd/dist/ServeDistOff.lean`), stated as
`Serve_dist.kvNR.law` in `Proof/.../examples/etcd/dist/ServeOffLaws.lean` (a defs module: a linking module proves
it as `Serve_dist.kvNR_law_holds` and passes it).

## The statement

It is `client/v3/Results.lean`'s `etcd_kvRunOksV` (line 2435) with each `grpcRunOkMd` strengthened to `grpcRunNRMd`
(`InvGrpcBase.lean:1148`). The premises, the resources and the five specs are unchanged. `grpcRunNRMd` is
`grpcRunOkMd` with one more conjunct in the post: `⌜err = nil⌝ ∨ notDescIn refusalDescs err`.

```lean
abbrev Serve_dist.kvNR.law : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid n : w64) (il im iu : GoFunc)
    (γk : KVNames), E.authOn = false → ρ.rd = γr → kvSame γr.kv γk →
    receiptBound GF ≤ 2 ^ 62 → srvLevels (GF := GF) →
    (isPkgInit pkg_id.…v3rpc ∗ isPkgInit pkg_id.…etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM E.authOn s E ρ ∗ isServerReadM E.authOn s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM E.authOn s E ρ γr (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨PointerType v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ (grpcRunNRMd (Req := pbPutRequest) (Rep := pbPutResponse)
            (@! etcdserverpb._KV_Put_Handler) srvq [il, im, iu] (etcdPutSpecV γk) ∗
         grpcRunNRMd (Req := pbRangeRequest) (Rep := pbRangeResponse)
            (@! etcdserverpb._KV_Range_Handler) srvq [il, im, iu] (etcdRangeSpecV γk) ∗
         grpcRunNRMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
            (@! etcdserverpb._KV_DeleteRange_Handler) srvq [il, im, iu] (etcdDeleteSpecV γk) ∗
         grpcRunNRMd (Req := pbTxnRequest) (Rep := pbTxnResponse)
            (@! etcdserverpb._KV_Txn_Handler) srvq [il, im, iu] (etcdTxnSpecV γk) ∗
         grpcRunNRMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse)
            (@! etcdserverpb._KV_Compact_Handler) srvq [il, im, iu] (etcdCompactSpecV γk)))
-- where srvq = interface.mkOk (PointerType v3rpc.quotaKVServer.ty) #q
```

The Lean text in `ServeOffLaws.lean` is the reference; the block above abbreviates only the package paths and `srvq`.

## Per entry

All five share these:
- the server value `srvq`: the `*quotaKVServer` at `q`, over the `*kvServer` at `p`;
- the unary chain `[il, im, iu]`: etcd's log, metrics and learner-refusal interceptors;
- the spec: the view spec at the cluster's KV names `γk`.

| `etcdSvc` name (auth off) | handler | `Req`/`Rep` | spec |
|---|---|---|---|
| `/etcdserverpb.KV/Put` | `_KV_Put_Handler` | `pbPutRequest`/`pbPutResponse` | `etcdPutSpecV γk` |
| `/etcdserverpb.KV/Range` | `_KV_Range_Handler` | `pbRangeRequest`/`pbRangeResponse` | `etcdRangeSpecV γk` |
| `/etcdserverpb.KV/DeleteRange` | `_KV_DeleteRange_Handler` | `pbDeleteRangeRequest`/`pbDeleteRangeResponse` | `etcdDeleteSpecV γk` |
| `/etcdserverpb.KV/Txn` | `_KV_Txn_Handler` | `pbTxnRequest`/`pbTxnResponse` | `etcdTxnSpecV γk` |
| `/etcdserverpb.KV/Compact` | `_KV_Compact_Handler` | `pbCompactionRequest`/`pbCompactionResponse` | `etcdCompactSpecV γk` |

Each row is the `nr = true` arm of `grpcServesEnt` for that entry of `etcdKvSvc Γ.kv` (`S2Interim.lean`): the
registration `(name, handler, srvq) ∈ etcdKVRegs q` must meet `grpcRunNRMd handler srvq ics Spec`.

## What the proof of the law must add over `etcd_kvRunOksV`

Only the refusal conjunct: an error a handler returns through the chain is never one of `refusalDescs`. The rest is
`etcd_kvRunOksV` (`grpcRunNRMd_ok` is the converse direction). The argument for the real auth-off member (the
`Serve_dist` docstring, `notes/etcdsvc-b.md`):
- the auth store stays disabled, so there is no permission refusal;
- the member is a voter for its whole life, so `iu`'s learner refusal never fires;
- `E.authOn = false` and `authMode ≠ .any` are premises.

## How step C uses it

`Serve_dist.wp_proofOff (wp_ServeAt) (h_kvNR) (h_servesOff) : Serve_dist.specOff`. `h_servesOff`
(`Serve_dist.servesOff.law`) is the rest of the `grpcServes` step, taking `kvNR.law` as a premise. It is this
lane's next item, and needs:
- the KV entries from `kvNR.law`, through the registry, `grpc_regs_unique`, and the bridge from `grpcUpMAt`'s
  `kvServerIs` to `kvServerAt`, plus `idCred`;
- the Lease entries at the view's mode;
- the Watch entry from `etcd_watch_served_chain`, with `srvKVFacts` and `srvWOk`'s persistence law.

Once both laws are proved, `Serve_dist.spec_of_split` gives `Serve_dist.spec` from `specOff` and the auth-on half
`specOn`. The axiom then shrinks to `specOn`, and its callers take `leasePeersOk` from `EtcdEnv.leasePeers`.

If (ii)'s proof needs a different premise (one `etcd_kvRunOksV` lacks), change the law here and in
`ServeOffLaws.lean` together. `servesOff.law` must then supply it from `grpcUpMAt` and the member's resources.
