/-
etcd's spec of `Auth.Authenticate` with auth on (`etcdAuthenticateSpec`; its metadata form with the
error description's content and the store's check, `etcdAuthenticateSpecMd`, #84 part 2 (a3)): moved out of
`AuthnServedOn.lean` (2026-11-18), whose served theorems are over linked results, so that the specs
naming it import no linked result (CLAUDE.md, "Import tiers").
-/
module

public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.client.v3.ClientUser
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LoginFloor

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

end proofs

section proofsHF
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.Authenticate` with auth on, at the member's names `γa`**: a reply's
token is issued to the user named in the request (`auth.tokIssued`). The password and the
request's size ask nothing of the client: a wrong password, or a request too large, is an error. -/
def etcdAuthenticateSpecW (γa : auth.AuthNames) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, auth.tokIssued γa t m.1 -∗ Φ t)

end proofsHF

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdAuthenticateSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdAuthenticateSpecW`, over the models alone, what a service table holds; this is its form
at the message types). -/
def etcdAuthenticateSpec (γa : auth.AuthNames) :
    GrpcSpec (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecW γa

/-- **etcd's `Authenticate` with auth on at `γa`, at the call's metadata** (#84 part 2 (a3)): a reply's token was
issued to the user named, whose password the store checked (`passwordChecked … nil`: auth on, the user present at
`rev`); an error's description is `ErrAuthNotEnabled`'s gRPC one (`authNotEnabledDesc`, the one `getToken` turns
into a success with no token, `client.go:299`) only if auth was off at some recorded state of `γa`; other
descriptions say nothing. -/
def etcdAuthenticateSpecWMd (γa : auth.AuthNames) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(
    (□ ∀ d, (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ auth.enabledVerdict (.on γa) false) -∗ Ψe d) ∗
    ∀ t, auth.tokIssued γa t m.1 -∗ (∃ rev : w64, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗ Φ t)

/-- The plain spec is the metadata form at every metadata (its caller gives every error's `Ψe`). -/
theorem etcdAuthenticateSpecWMd_of (γa : auth.AuthNames) (md : GrpcMd) (m : GoString × GoString)
    (Φ : GoString → IProp GF) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ etcdAuthenticateSpecW γa m Φ ⊢ etcdAuthenticateSpecWMd γa md m Φ Ψe := by
  unfold etcdAuthenticateSpecW etcdAuthenticateSpecWMd
  iintro ⟨#HΨ, H⟩
  isplitr
  · iintro !> %d -
    iapply HΨ
  · iintro %t Ht -
    iapply H $$ Ht

/-- `etcdAuthenticateSpecWMd` at the messages' models. -/
def etcdAuthenticateSpecMd (γa : auth.AuthNames) :
    GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecWMd γa

/-- **`etcdAuthenticateSpecWMd`, the continuation also told that the reply's token has a positive index**
(`auth.tokIdxPos t`: `<prefix>.<index>`, index ≥ 1; #84 part 2 authnPos A′, 2026-12-08): what the member's handler
gives (`etcd_authenticateHandlerOkMdP`), a token `Authenticate` assigns being at its entry's consistent index.
(#101 item 6, 2026-12-21) The caller chooses, after an update, a read-index bound `c`; a reply, and the description
`authNotEnabledDesc`, each also say that the login was good at a state no older than the committed log through `c`
left (`loginFloorAt`). -/
def etcdAuthenticateSpecWPMd (γa : auth.AuthNames) (γr : ReadNames) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(
    |={⊤}=> ∃ c : w64, committedAtLeast γr c ∗
    (□ ∀ d, (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗
        auth.enabledVerdict (.on γa) false ∗ loginFloorAt (.on γa) γr c m.1 m.2) -∗ Ψe d) ∗
    ∀ t, auth.tokIssued γa t m.1 -∗ (∃ rev : w64, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗
      ⌜auth.tokIdxPos t⌝ -∗ loginFloorAt (.on γa) γr c m.1 m.2 -∗ Φ t)

/-- `etcdAuthenticateSpecWPMd` at the messages' models. -/
def etcdAuthenticateSpecPMd (γa : auth.AuthNames) (γr : ReadNames) :
    GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecWPMd γa γr

/-- The positive-index spec is the plain one's, at the bound 0 and a continuation that ignores the index and the
login. -/
theorem etcdAuthenticateSpecWMd_P (γa : auth.AuthNames) (γr : ReadNames) (md : GrpcMd) (m : GoString × GoString)
    (Φ : GoString → IProp GF) (Ψe : GoString → IProp GF) :
    etcdAuthenticateSpecWMd γa md m Φ Ψe ⊢ etcdAuthenticateSpecWPMd γa γr md m Φ Ψe := by
  unfold etcdAuthenticateSpecWMd etcdAuthenticateSpecWPMd
  iintro ⟨#HΨ, H⟩
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  imodintro
  iexists W64 0
  isplitr
  · unfold committedAtLeast; ileft
    rw [show uint.nat (W64 0) = 0 from rfl]
    iexact H0
  isplitr
  · iintro !> %d Hd
    iapply HΨ
    iintro %h
    ihave ⟨Hv, -⟩ := Hd $$ %h
    iexact Hv
  iintro %t Hi Hp %- -
  iapply H $$ %t Hi Hp

end proofs

end client
end EtcdGrove
end Perennial
