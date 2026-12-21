/- Lean-first (no Rocq counterpart).

**The hypotheses of `Serve_dist.wp_proofOff`** (#84 part 2, step C, 2026-12-05; `notes/p2-serve-nr-interface.md`):
`Serve_dist.specOff`'s proof (`ServeDistOff.lean`) runs `Serve` at the member's set address (`etcdstart.Serve.specAt`)
and, at its ghost step, serves etcd's auth-off table `etcdSvc Γ mid`. Two facts it takes as named laws, both to
be proved:

* `Serve_dist.kvNR.law`, **the KV entries' no-refusal interface** (part (ii), zeldovich's `i84ii/2026-12-05`):
  `client.v3`'s `etcd_kvRunOksV` (`Results.lean`) with each `grpcRunOkMd` strengthened to `grpcRunNRMd`, at the
  same premises but the tie `kvCongr` for `kvSame`, and `Txn` at the wider `etcdTxnSpecVLW` (a leased transaction at
  the revocable lease mode, which `kvCongr` lets the member's spec see: `etcdTxnSpecVL_M`; #90 step 2 (c),
  2026-12-08): the five KV handlers of a member of a deployment with auth off (`ρ.kv.au = false`; until
  no-mode N3 m5a, 2026-12-06, `E.authOn = false`), through etcd's unary chain, meet the view specs and never
  return a refusal (`refusalDescs`). What `grpcServesEnt` asks of the five entries `etcdSvc` flags `nr`.
* `Serve_dist.servesOff.law`, **the rest of the `grpcServes` step** (this lane's next item): from `kvNR.law`, the
  member's serving resources and `Serve`'s built server (`grpcUpMAt`), the server's configuration with the open
  listener, its distinct names and `grpcServes (etcdSvc Γ mid)` (the KV entries from `kvNR.law` through the
  registry and `kvServerIs`/`kvServerAt`; the Lease entries at the view's mode; the Watch entry,
  `etcd_watch_served_chain`). Stated as a law over `kvNR.law` so that what it uses of the KV handlers is only
  that interface.

etcd's own unary interceptor refusing nothing on its own (`srvInterceptorNR`, `InvGrpcBase.lean`: the (ii) lead's
S9, #84 7442885421), which `kvNR.law` asks for, comes with `grpcUpMAt` (from `v3rpc.Server.spec`'s post). Until
2026-12-06 it was a third named law, `Serve_dist.unaryNR.law` (#84 part 2, B; dropped once S9 landed).

`kvNR.law` also takes the member's TLS fallback off (`srvCfgFieldAddr s "ClientCertAuthEnabled" ↦□ false`), which
`servesOff.law` takes from `memberUpL` (ledger 2026-12-05, coordinator-E #84 7442947622).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServeAt
public import Proof.google_golang_org.grpc.InvGrpcBase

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

instance srvLeaseRdN_persistent (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    Persistent (etcdstart.srvLeaseRdN (GF := GF) s E m) := by
  unfold etcdstart.srvLeaseRdN; infer_instance

/-- **The KV entries' no-refusal interface** (see the file header): `etcd_kvRunOksV`'s statement, each
`grpcRunOkMd` a `grpcRunNRMd`. -/
abbrev Serve_dist.kvNR.law : Prop :=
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
        -- (kvnr G1a, il half, 2026-12-10; im half with G1d) the log and prometheus interceptors refuse nothing
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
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

/-- **The rest of the `grpcServes` step** (see the file header): given `kvNR.law` and the service values' method
sets (`v3rpc.ServerMethodSets`, the `Watch` stream's), a member's serving resources in a deployment with auth off (`memberUpL`'s:
the views at `ρ.kv.au = false`, the store built at auth on and kept disabled; no-mode N3 m5a, 2026-12-06,
until then at `E.authOn = false`, past `serveViews_off`; its process fact `∃ γd, srvProcOk γn s mid γd`, which ties the member id
`mid` the table is at to the server's field; its lease part without the peers' round tripper, `srvLeaseRdN`: since
2026-12-19, `Serve_dist.specN`'s slots, until then the peer control `srvPeerCtl` and `srvLeaseRd`, which give them) and `Serve`'s built server at the address (`grpcUpMAt`), the server's configuration being built on
the open listener, its names distinct, serving etcd's auth-off table. The member's lessor is the view's only where the
table reads it, outside lease mode `.none` (Condition L; `etcdLeaseSvc_none_indep`; hServe, 2026-12-10). -/
abbrev Serve_dist.servesOff.law : Prop :=
  Serve_dist.kvNR.law (GF := GF) (hG := hG) →
  v3rpc.ServerMethodSets →
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [π : NetProtoGS]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF),
  Γ.auth = false → leasePeersOk → ρ.kv.au = false → (Γ.kv.lm ≠ .none → mvcc.api.mvccLeases E.γ = Γ.ls mid) →
  kvCongr ρ.rd.kv Γ.kv → srvLevels (GF := GF) → grpcRepliesFit →
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid ∗ kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ etcdstart.srvLeaseRdN s E Γ.kv.lm ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      ([∗list] _x ∈ List.replicate etcdstart.memberReadN (), srvReadReader s ρ.rd) ∗
      (∃ γd, srvProcOk γn s mid γd) ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd wl gs lis a cid mid' R ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcW (GF := GF) Γ wl mid) c.ics c.sics c.regs c.sregs)

/-- **`servesOff.law` for any assumption `Pre` on the member** (narrow R1, 2026-12-21): its text with the deployment
premise `leasePeersOk` replaced by the member's `□ Pre s E` beside its lease part (`srvLeaseRdN`), for the members whose
`leaseTimeToLive` contract is `leaseTimeToLive.specP Pre`. Proved over that contract (`servesOff_law_holdsP`). -/
abbrev Serve_dist.servesOff.lawP (Pre : Loc → apply.AEnv GF → IProp GF) : Prop :=
  Serve_dist.kvNR.law (GF := GF) (hG := hG) →
  v3rpc.ServerMethodSets →
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [π : NetProtoGS]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF),
  Γ.auth = false → ρ.kv.au = false → (Γ.kv.lm ≠ .none → mvcc.api.mvccLeases E.γ = Γ.ls mid) →
  kvCongr ρ.rd.kv Γ.kv → srvLevels (GF := GF) → grpcRepliesFit →
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid ∗ kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ (etcdstart.srvLeaseRdN s E Γ.kv.lm ∗ □ Pre s E) ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      ([∗list] _x ∈ List.replicate etcdstart.memberReadN (), srvReadReader s ρ.rd) ∗
      (∃ γd, srvProcOk γn s mid γd) ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd wl gs lis a cid mid' R ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcW (GF := GF) Γ wl mid) c.ics c.sics c.regs c.sregs)

/-- `servesOff.law` under `leasePeersOk` gives `lawP` at the trivial assumption. -/
open Iris.ProofMode in
theorem Serve_dist.servesOff.lawP_of_law (h : Serve_dist.servesOff.law (GF := GF) (hG := hG)) (hP : leasePeersOk) :
    Serve_dist.servesOff.lawP (GF := GF) (hG := hG) (fun _ _ => iprop(True)) := by
  intro h_kvNR Hms _ _ π s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hau hls hk HL Hfit
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, ⟨H11, -⟩, H12, H13, H14, H15⟩
  iapply (h h_kvNR Hms s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hP hau hls hk HL Hfit)
  iframe

end laws

end etcd_dist
end EtcdGrove
end Perennial
