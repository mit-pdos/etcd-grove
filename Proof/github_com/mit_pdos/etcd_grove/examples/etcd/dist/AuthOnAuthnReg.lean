/- Lean-first (no Rocq counterpart).

**`Authenticate`'s registration at an auth-on view's endpoints** (#92 authd, 2026-12-10): what `clientv3.New.spec`'s
`clientAuthPre` asks of the endpoints (`EtcdGrove.authTokReg`), from `membersAt`. Each endpoint's member registers
`etcdSvcOn`'s entry `etcdAuthenticateSpecV Γ mid`; every member's entry is met by one plain spec, whose reply is a
token the requested log binds to the request's user (the entry's success continuation, `tokCmtV Γ.cl t m.1`),
and whose errors claim nothing (`GrpcSpec.md`'s `□ ∀ d, Ψe d`). The member's own facts (`Γ.au mid`'s
`passwordOkV`, `enabledVerdict`) are dropped, so one registration serves every endpoint and no member needs naming.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section authnReg
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Authenticate` at the view's log binding** (a plain spec): a reply's token is bound by the requested log to the
request's user. The caller holds a lower bound of the requested log. -/
def authnLogSpec (Γ : DistView) : GrpcSpec (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  fun m Φ => iprop(∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗ ∀ t, tokCmtV Γ.cl t m.1 -∗ Φ t)

/-- `etcdSvcOn`'s `Authenticate` entry. -/
theorem etcdSvcOn_authn (Γ : DistView) (mid : w64) :
    etcdSvcOn (GF := GF) Γ mid EtcdGrove.authnMethod =
      some (.unary ⟨(pbAuthenticateRequest (GF := GF)).wire, (pbAuthenticateResponse (GF := GF)).wire, etcdAuthenticateSpecV (GF := GF) Γ mid, false⟩) := by
  unfold etcdSvcOn EtcdGrove.authnMethod
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  rfl

/-- **An endpoint of an auth-on view registers `authnLogSpec`**: its member's entry, at a caller that gives every
error's continuation and the reply's at the log binding. -/
theorem isGrpcRpc_authn_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64) (hauth : Γ.auth = true) :
    etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ isGrpcRpc a EtcdGrove.authnMethod (authnLogSpec Γ) := by
  iintro #Ha
  unfold isGrpcRpc
  iapply (isGrpcRpcMd_mono a EtcdGrove.authnMethod (etcdAuthenticateSpecV (GF := GF) Γ mid)
    (GrpcSpec.md (authnLogSpec Γ)) (fun md m Φ Ψe => by
      unfold etcdAuthenticateSpecV authnLogSpec
      iintro ⟨⟨%L₀, #HL, H⟩, #HΨ⟩
      iexists L₀
      iframe HL
      isplitl []
      · iintro !> %d -
        iapply HΨ
      · iintro %t Ht - -
        iapply H $$ Ht))
  iapply (isGrpcRpcMd_on_of_addr (Req := pbAuthenticateRequest) (Rep := pbAuthenticateResponse) a EtcdGrove.authnMethod
    Γ mid hauth _ false (etcdSvcOn_authn Γ mid)) $$ Ha

/-- **`Authenticate` gives `u`'s tokens meeting `Q`** at the endpoints of an auth-on view (`EtcdGrove.authTokReg`,
`clientv3.New.spec`'s `clientAuthPre`), for any `Q` the log's binding of a token to `u` gives persistently. -/
theorem authTokReg_of_members [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = true) (eps : List GoString)
    (u pw : GoString) (Q : GoString → IProp GF) (hQ : ∀ t, tokCmtV (GF := GF) Γ.cl t u ⊢ □ Q t) :
    membersAt (Gg := hG.goose_globalGS) eps Γ ∗ monoListLbOwn Γ.kv.rlog ([] : List EntryModel) ⊢ EtcdGrove.authTokReg eps u pw Q := by
  iintro ⟨#Hms, #HL⟩
  unfold EtcdGrove.authTokReg
  iexists authnLogSpec Γ
  isplitl []
  · iapply isGrpcRpcs_of_all
    iunfold membersAt at Hms
    iapply (BigSepL.bigSepL_mono (PROP := IProp GF)
      (Φ := fun _ a => iprop(∃ mid : w64, callerAddrAt (Gg := hG.goose_globalGS) a Γ mid))
      (Ψ := fun _ a => isGrpcRpc a EtcdGrove.authnMethod (authnLogSpec Γ)) (l := eps)
      (fun _ => by
        iintro ⟨%mid, #Ha⟩
        ihave #Ha := callerAddrAt_authOn _ Γ mid hauth $$ Ha
        iapply (isGrpcRpc_authn_of_addr _ Γ mid hauth) $$ Ha)) $$ Hms
  · unfold authnLogSpec
    iintro !> !>
    iexists []
    iframe HL
    iintro %t Ht
    iapply (hQ t) $$ Ht

end authnReg

end authon
end etcd_dist
end EtcdGrove
end Perennial
