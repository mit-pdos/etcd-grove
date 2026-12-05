/- Lean-first (no Rocq counterpart).

**The auth-on view's `Auth/Authenticate` entry** (#84 part 2, AO2 group 6, `notes/p2-AO.md` §1 and "AO2 group 6"):
the entry `etcdAuthenticateSpecV Γ` the table will hold at `/etcdserverpb.Auth/Authenticate` (AO3; the method is
registered without metadata, `isGrpcRpc`, so the table needs §3's `Md` adapter), the member's
`client.etcdAuthenticateSpecW` with its binding at the view: a reply's token is bound by the requested log to the
user named in the request (`tokLogD Γ.kv.rlog t m.1`), what `New_user_dist`'s `userTokAt` reads (C1, OK 7440330124).

- **The member's spec, strengthened**, `etcdAuthenticateSpecWL γa`: `etcdAuthenticateSpecW`'s, its continuation also
  told that the token's index is positive (`tokIdxPos t`). R1 (`R1At`, the restated member fact) binds only such
  tokens: `WithRoot`'s internal `<prefix>.0` is in the provider's table with no log entry (`notes/p2-AO-C1.md`, fix 4).
  A token `Authenticate` answers is assigned at the apply of its entry (`<simpleToken>.<ci>`, `ci` the consistent
  index there), never `WithRoot`'s. `Serve_dist.authnPos.law` (`AuthOnKVLaws.lean`) takes the handler at this spec;
  it waits with R1 on the N3 lead (#84 7439464209): the apply-state fact that every token issued to a client is at
  a positive index.
- `etcdAuthenticateSpecV_M` (server): under `memberWV` (`R1At`), a caller of the entry meets the strengthened spec.
- `etcdAuthenticateSpecV_D` (client): the entry holds at `New_user_dist`'s continuation, the log binding itself.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnKVW
public import Proof.go_etcd_io.etcd.client.v3.AuthnSpec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section authn
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **etcd's `Authenticate` with auth on at `γa`, strengthened** (`client.etcdAuthenticateSpecW`, the continuation
also told that the reply's token has a positive index; see the file header). -/
def etcdAuthenticateSpecWL (γa : auth.AuthNames) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, auth.tokIssued γa t m.1 -∗ ⌜tokIdxPos t⌝ -∗ Φ t)

/-- `etcdAuthenticateSpecWL` at the messages' models. -/
def etcdAuthenticateSpecL (γa : auth.AuthNames) :
    GrpcSpec (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecWL γa

/-- The strengthened spec is the member's, at a continuation that ignores the index. -/
theorem etcdAuthenticateSpecWL_W (γa : auth.AuthNames) (m : GoString × GoString) (Φ : GoString → IProp GF) :
    client.etcdAuthenticateSpecW γa m Φ ⊢ etcdAuthenticateSpecWL γa m Φ := by
  unfold client.etcdAuthenticateSpecW etcdAuthenticateSpecWL
  iintro H %t Hi %-
  iapply H $$ Hi

/-- **The auth-on `Auth/Authenticate` entry of `Γ`**: a reply's token is bound by the requested log to the user
named in the request. -/
def etcdAuthenticateSpecV (Γ : DistView) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t)

/-- **Server side of `Authenticate`**: under R1 at member `mid` (`memberWV`), a caller of the entry meets the
member's strengthened spec at its auth slot `Γ.au mid`. -/
theorem etcdAuthenticateSpecV_M (T : IProp GF) (Γ : DistView) (mid : w64) :
    ∀ m Φ, memberWV T Γ mid ∗ etcdAuthenticateSpecV Γ m Φ ⊢ etcdAuthenticateSpecWL (Γ.au mid) m Φ := by
  intro m Φ
  unfold etcdAuthenticateSpecV etcdAuthenticateSpecWL memberWV R1At
  iintro ⟨⟨-, #HR⟩, H⟩ %t Hi %hp
  iapply H
  iapply HR $$ Hi
  ipureintro; exact hp

/-- **Client side of `Authenticate`**: the entry holds at the log binding of the request's user (what
`New_user_dist`'s `userTokAt` records of the token `getToken` receives). -/
theorem etcdAuthenticateSpecV_D (Γ : DistView) (u pw : GoString) :
    ⊢ etcdAuthenticateSpecV (GF := GF) Γ (u, pw) (fun t => tokLogD Γ.kv.rlog t u) := by
  unfold etcdAuthenticateSpecV
  iintro %t H
  iexact H

end authn

end authon
end etcd_dist
end EtcdGrove
end Perennial
