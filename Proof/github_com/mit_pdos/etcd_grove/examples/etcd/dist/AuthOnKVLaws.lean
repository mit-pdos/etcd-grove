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
* Since group 2b also `Txn`, at `authon.etcdTxnSpecOnL` (`AuthOnTxn.lean`): its write arm in C2's form, its
  read-only reply the member's own (`client.txnAuthOn`, whose `v3rpc.txnAuthed` gives the published bound at the
  check's index since the ledger's 2026-12-05 strengthening). Once C2 lands, the law is `etcd_kvRunOksM` itself.
* `Serve_dist.leaseWriteC2.law` (group 4b): the same for the lease writes, `LeaseGrant` and `LeaseRevoke` at their
  C2-form specs (`authon.etcdLease{Grant,Revoke}SpecOnL`, `AuthOnLeaseW.lean`), under `etcd_lease_auth_served_on`'s
  premises, as run contracts (`grpcRunOkMd`, the shape `ServeOffLinked`'s lease entries consume). It waits on the
  same edit (the permits' `writeGrantG`).
* `Serve_dist.authnPos.law` (group 6): an auth-on member's `Authenticate` handler at the strengthened spec
  `authon.etcdAuthenticateSpecLMd` (the reply's token at a positive index, what R1 binds). It waits with R1 on the
  N3 lead: the apply-state fact that `Authenticate` never assigns `WithRoot`'s index-0 token.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnLeaseW
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAuthn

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
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM E.authOn s E ρ γr none (W64 0) [] .none 0 none) cid mid n ∗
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

/-- **C2's law for the lease writes** (group 4b; see the file header): an auth-on member's `LeaseGrant` and
`LeaseRevoke` handlers, through etcd's unary chain, meet the C2-form specs (`etcd_lease_auth_served_on`'s premises;
the grant at the lessor `mvccLeases E.γ`), at the run contracts `ServeOffLinked`'s lease entries consume. -/
abbrev Serve_dist.leaseWriteC2.law : Prop :=
  ∀ (ql pl s : Loc) (A : v3rpc.KVAns GF) (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (il im iu : GoFunc) (γa : auth.AuthNames),
    E.authMode = .on γa → ρ.rd.kv.lm = .revocable → ρ.rd = γr → srvLevels (GF := GF) →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM true s E ρ ∗ isServerReadM true s E γr ∗ □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaLeaseServerAt ql
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
        v3rpc.leaseServerAt pl s A lcid lmid ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ (grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
          (@! etcdserverpb._Lease_LeaseGrant_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) [il, im, iu]
          (authon.etcdLeaseGrantSpecOnL (srvTLSId s) E ρ (mvcc.api.mvccLeases E.γ)) ∗
        grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
          (@! etcdserverpb._Lease_LeaseRevoke_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) [il, im, iu]
          (authon.etcdLeaseRevokeSpecOnL (srvTLSId s) E ρ)))

/-- **`Authenticate`'s positive index** (group 6; `AuthOnAuthn.lean`): an auth-on member's `Authenticate` handler
meets the strengthened spec `authon.etcdAuthenticateSpecLMd` (its reply's token at a positive index; the metadata form
with the error clause and the store's check since #84 part 2 (a3)), under `client.etcd_authenticateHandlerOkMd`'s premises, its slot `client.authnSlot`'s text (written out: `AuthnServedOn` is a
linking module, which this defs module may not import). It waits with R1 on the N3 lead (#84 7439464209): the apply state's
fact that a token assigned by an `Authenticate` entry is never `WithRoot`'s index-0 one. -/
abbrev Serve_dist.authnPos.law : Prop :=
  ∀ (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames) (ast : GoInterfaceOk),
    E.authMode = .on γa →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ isServerReadM true s E γr ∗
        □ (|==> idCred ρ.ids 1) ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗
        authnStoreOk E.authMode (GoInterface.ok ast) E.RD ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"Authenticate")
        iprop(srvLeadTimeReader s ∗ srvLgReader s ∗ srvReadReader s γr ∗ E.RD) (authon.etcdAuthenticateSpecLMd γa)

end laws

end etcd_dist
end EtcdGrove
end Perennial
