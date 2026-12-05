/- Lean-first (no Rocq counterpart).

**C2 as a named law** (#84 part 2, AO2 group 2a; `notes/p2-AO.md`, "AO2 group 2a"): what the auth-on write
entries' server side (`AuthOnKVW`'s `…_M`, into the member's C2-form specs `etcd…SpecOnWL`) needs of a member's
handlers, for AO3 to take as a hypothesis, as `Serve_dist.kvNR.law` for the auth-off KV entries.

* `Serve_dist.kvWriteC2.law`: `client.etcd_kvRunOksM`'s statement at an auth-on member (`E.authOn = true`), for
  `Put` and `DeleteRange`, each spec in C2's form: the update told the grant with the requested log's lower
  bound at the grant's prefix (`writeGrantGL`). True once `writeGrantG` gains that bound (C2 option (i),
  coordinator-E #84 7439488860: supplied by the apply at commit); then it is `etcd_kvRunOksM` itself. Until
  then it is a hypothesis, not an axiom; the edit waits with the apply-state invariant on the N3 lead
  (#84 7439464209). Never stated as `writeGrantG ⊢ writeGrantGL` (false today).
* Since group 2b also `Txn`, at `authon.etcdTxnSpecOnL` (`AuthOnTxn.lean`): its write arm in C2's form, and its
  read-only reply with the published bound at the check's index (`txnAuthedL`'s `auth.authPubLbM E.authMode m`),
  which `EtcdServer.Txn.spec`'s post does not give yet (its proof holds it; the strengthening is proposed in
  `notes/specs-only/ledger.md`, as `EtcdServer.Range.spec` gives it). Both strengthenings land, the law is
  `etcd_kvRunOksM` itself.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnTxn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **C2's law** (see the file header): an auth-on member's `Put`, `DeleteRange` and `Txn` handlers, through
etcd's unary chain, meet the strengthened specs (`etcd_kvRunOksM`'s premises). -/
abbrev Serve_dist.kvWriteC2.law : Prop :=
  ∀ (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid n : w64) (il im iu : GoFunc),
    E.authOn = true → srvLevels (GF := GF) →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM E.authOn s E ρ ∗ isServerReadM E.authOn s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM E.authOn s E ρ γr (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ (grpcRunOkMd (Req := pbPutRequest) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (authon.etcdPutSpecOnL (srvTLSId s) E ρ cid mid) ∗
        grpcRunOkMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (authon.etcdDeleteSpecOnL (srvTLSId s) E ρ cid mid) ∗
        grpcRunOkMd (Req := pbTxnRequest) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (authon.etcdTxnSpecOnL (srvTLSId s) E ρ γr cid mid)))

end laws

end etcd_dist
end EtcdGrove
end Perennial
