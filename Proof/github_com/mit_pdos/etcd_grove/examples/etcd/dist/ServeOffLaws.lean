/- Lean-first (no Rocq counterpart).

**The hypotheses of `Serve_dist.wp_proofOff`** (#84 part 2, step C, 2026-12-05; `notes/p2-serve-nr-interface.md`):
`Serve_dist.specOff`'s proof (`ServeDistOff.lean`) runs `Serve` at the member's set address (`etcdstart.Serve.specAt`)
and, at its ghost step, serves etcd's auth-off table `etcdSvc Γ mid`. Two facts it takes as named laws, both to
be proved:

* `Serve_dist.kvNR.law`, **the KV entries' no-refusal interface** (part (ii), zeldovich's `i84ii/2026-12-05`):
  `client.v3`'s `etcd_kvRunOksV` (`Results.lean`) with each `grpcRunOkMd` strengthened to `grpcRunNRMd`, at the
  same premises: an auth-off member's five KV handlers, through etcd's unary chain, meet the view specs and never
  return a refusal (`refusalDescs`). What `grpcServesEnt` asks of the five entries `etcdSvc` flags `nr`.
* `Serve_dist.servesOff.law`, **the rest of the `grpcServes` step** (this lane's next item): from `kvNR.law`, the
  member's serving resources and `Serve`'s built server (`grpcUpMAt`), the server's configuration with the open
  listener, its distinct names and `grpcServes (etcdSvc Γ mid)` (the KV entries from `kvNR.law` through the
  registry and `kvServerIs`/`kvServerAt`; the Lease entries at the view's mode; the Watch entry,
  `etcd_watch_served_chain`). Stated as a law over `kvNR.law` so that what it uses of the KV handlers is only
  that interface.
* `Serve_dist.unaryNR.law` (#84 part 2, B, 2026-12-05; ledger): etcd's own unary interceptor at the member
  (`v3rpc.isUnaryIc iu s`) refuses nothing on its own (`srvInterceptorNR`, the (ii) lead's S9 statement, copied in
  `SrvInterceptorNRTmp.lean` until (ii) lands). A hypothesis of `servesOff.law` and `wp_proofOff`, discharged by
  `newUnaryInterceptor.spec`'s post once S9 lands (#84 7442943734; `notes/p2-serve.md` §8).

`kvNR.law` also takes the member's TLS fallback off (`srvCfgFieldAddr s "ClientCertAuthEnabled" ↦□ false`), which
`servesOff.law` takes from `memberUpL` (ledger 2026-12-05, coordinator-E #84 7442947622).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServeAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SrvInterceptorNRTmp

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

/-- **The KV entries' no-refusal interface** (see the file header): `etcd_kvRunOksV`'s statement, each
`grpcRunOkMd` a `grpcRunNRMd`. -/
abbrev Serve_dist.kvNR.law : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu : GoFunc) (γk : KVNames), E.authOn = false → ρ.rd = γr → kvSame γr.kv γk →
    receiptBound GF ≤ 2 ^ 62 → srvLevels (GF := GF) →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM E.authOn s E ρ ∗ isServerReadM E.authOn s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM E.authOn s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM E.authOn ρ.kv wl ⊢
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
          (client.etcdDeleteSpecV (GF := GF) γk) ∗
        grpcRunNRMd (Req := pbTxnRequest) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdTxnSpecVW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdCompactSpecV (GF := GF) γk)))

/-- **etcd's unary interceptor refuses nothing on its own** (see the file header; TEMPORARY until the (ii) lead's S9,
#84 7442943734): at an auth-off member's server `s`, the closure `newUnaryInterceptor(s)` returns
(`v3rpc.isUnaryIc iu s`) meets `srvInterceptorNR` at the level-0 token and the learner check's request fact.
Discharged by `newUnaryInterceptor.spec`'s post once S9 lands (`notes/p2-serve.md` §8). -/
abbrev Serve_dist.unaryNR.law : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (iu : GoFunc), E.authOn = false →
    isServerReq s E ρ ∗ isServerRead s E γr ∗ v3rpc.isUnaryIc iu s ⊢
      srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk

/-- **The rest of the `grpcServes` step** (see the file header): given `kvNR.law` and the service values' method
sets (`v3rpc.ServerMethodSets`, the `Watch` stream's), an auth-off member's serving resources (`memberUpL`'s, past
`serveViews_off`; its peer control `srvPeerCtl γn s mid`, which ties the member id `mid` the table is at to the
server's field) and `Serve`'s built server at the address (`grpcUpMAt`), the server's configuration being built on
the open listener, its names distinct, serving etcd's auth-off table. -/
abbrev Serve_dist.servesOff.law : Prop :=
  Serve_dist.kvNR.law (GF := GF) (hG := hG) → Serve_dist.unaryNR.law (GF := GF) (hG := hG) →
  v3rpc.ServerMethodSets →
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [π : NetProtoGS]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF),
  Γ.auth = false → leasePeersOk → E.authOn = false → mvcc.api.mvccLeases E.γ = Γ.ls mid →
  kvCongr ρ.rd.kv Γ.kv → srvLevels (GF := GF) → grpcRepliesFit →
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid ∗ kvWlIs ρ.kv wl ∗
      isServerReqM E.authOn s E ρ ∗ isServerReadM E.authOn s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ etcdstart.srvLeaseRd s E Γ.kv.lm ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      ([∗list] _x ∈ List.replicate etcdstart.memberReadN (), srvReadReader s ρ.rd) ∗
      etcdstart.srvPeerCtl γn s mid ∗
      etcdstart.grpcUpMAt E.authOn s E ρ ρ.rd wl gs lis a cid mid' R ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcW (GF := GF) Γ wl mid) c.ics c.sics c.regs c.sregs)

end laws

end etcd_dist
end EtcdGrove
end Perennial
