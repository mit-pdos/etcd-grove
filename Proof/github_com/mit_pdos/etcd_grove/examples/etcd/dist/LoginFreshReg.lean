/- Lean-first (no Rocq counterpart).

**`Authenticate`'s registration with the login's freshness** (#101 item 6's old-password check): what
`clientv3.New.specF` asks of the endpoints (`EtcdGrove.authTokRegF`), from `membersAt` of an auth-on view and a
lower bound `L₀` of its requested log, at `F := loginFreshV Γ L₀ u pw`. As `AuthOnAuthnReg.lean`'s
`authTokReg_of_members`, over the entry with its errors (`etcdAuthenticateSpecVF_client`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAuthnReg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFreshEntry

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Authenticate` at the log binding and the login's freshness**: a caller that fixed the lower bound `L₀`
gets, with a token, the binding and `loginFreshV`, and the latter also at `ErrAuthNotEnabled`'s description; no error is a denial or an empty user (`authnNeverDescs`). -/
def authnFreshSpec (Γ : DistView) : GrpcSpecMd (GF := GF) pbAuthenticateRequestU pbAuthenticateResponse :=
  fun _ m Φ Ψe => iprop(∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
    (∀ t, tokCmtV Γ.cl t m.1 -∗ loginFreshV Γ L₀ m.1 m.2 -∗ Φ t) ∗
    □ ∀ d, ⌜d ∉ authnNeverDescs⌝ -∗ (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ loginFreshV Γ L₀ m.1 m.2) -∗ Ψe d)

theorem isGrpcRpcMd_authnFresh_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = true) :
    etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ isGrpcRpcMd a EtcdGrove.authnMethod (authnFreshSpec Γ) := by
  iintro #Ha
  iapply (isGrpcRpcMd_mono a EtcdGrove.authnMethod (etcdAuthenticateSpecV (GF := GF) Γ mid)
    (authnFreshSpec Γ) (fun md m Φ Ψe => by
      unfold etcdAuthenticateSpecV authnFreshSpec
      iintro ⟨%L₀, #HL, H, #HΨ⟩
      iexists L₀
      iframe HL
      isplitl []
      · iintro !> %d %hn Hd
        iapply HΨ $$ %d %hn
        iintro %hd
        ihave ⟨-, HF⟩ := Hd $$ %hd
        iexact HF
      · iintro %t Ht - HF
        iapply H $$ Ht HF))
  iapply (isGrpcRpcMd_on_of_addr (Req := pbAuthenticateRequestU) (Rep := pbAuthenticateResponse) a EtcdGrove.authnMethod
    Γ mid hauth _ false (etcdSvcOn_authn Γ mid)) $$ Ha

/-- **`Authenticate` gives `u`'s tokens meeting `Q`, and the login's freshness since `L₀`**, at the endpoints of an
auth-on view (`EtcdGrove.authTokRegF`). -/
theorem authTokRegF_of_members [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = true) (eps : List GoString)
    (u pw : GoString) (L₀ : List EntryModel) (Q : GoString → IProp GF)
    (hQ : ∀ t, tokCmtV (GF := GF) Γ.cl t u ⊢ □ Q t) :
    membersAt (Gg := hG.goose_globalGS) eps Γ ∗ monoListLbOwn Γ.kv.rlog L₀ ⊢
      EtcdGrove.authTokRegF eps u pw Q (loginFreshV Γ L₀ u pw) := by
  iintro ⟨#Hms, #HL⟩
  unfold EtcdGrove.authTokRegF
  iexists authnFreshSpec Γ
  isplitl []
  · iunfold membersAt at Hms
    iapply (isGrpcRpcsMd_of_each EtcdGrove.authnMethod (authnFreshSpec Γ)
      (fun a => iprop(∃ mid : w64, callerAddrAt (Gg := hG.goose_globalGS) a Γ mid)) (fun a => by
        iintro ⟨%mid, #Ha⟩
        ihave #Ha := callerAddrAt_authOn a Γ mid hauth $$ Ha
        iapply (isGrpcRpcMd_authnFresh_of_addr a Γ mid hauth) $$ Ha) eps) $$ Hms
  · unfold authnFreshSpec
    iintro !> !> %md
    iexists L₀
    iframe HL
    isplitl []
    · iintro %t Ht #HF
      isplitl [Ht]
      · iapply (hQ t) $$ Ht
      · iintro !>; iexact HF
    · iintro !> %d %hn Hd
      isplitr
      · ipureintro; exact hn
      iintro %hd
      ihave #HF := Hd $$ %hd
      iintro !>; iexact HF

end reg

end authon
end etcd_dist
end EtcdGrove
end Perennial
