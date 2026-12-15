/- Lean-first (no Rocq counterpart).

**The auth-on view's `Auth/Authenticate` entry** (#84 part 2, AO2 group 6, `notes/p2-AO.md` §1 and "AO2 group 6"):
the entry `etcdAuthenticateSpecV Γ mid` the table holds at `/etcdserverpb.Auth/Authenticate` (`etcdSvcOn`, since #84
part 2 (a3), 2026-12-06, `notes/p2-authn.md` §9), the member's `client.etcdAuthenticateSpecWMd` with its binding at the
view: a reply's token is bound by the requested log to the user named in the request (`tokCmtV Γ.cl t m.1`), what
`New_user_dist`'s `userTokAt` reads (C1, OK 7440330124), with the store's check (`passwordOkV`); an error's description
is `authNotEnabledDesc` only under `enabledVerdict … false`.

- **The member's spec, strengthened**, `etcdAuthenticateSpecWLMd γa` (#84 part 2 (a3): the metadata form, with the
  error clause and the store's check, `client.etcdAuthenticateSpecWMd`'s): its continuation also
  told that the token's index is positive (`auth.tokIdxPos t`). R1 (`R1Upd`, the restated member fact) binds only such
  tokens: `WithRoot`'s internal `<prefix>.0` is in the provider's table with no log entry (`notes/p2-AO-C1.md`, fix 4).
  A token `Authenticate` answers is assigned at the apply of its entry (`<simpleToken>.<ci>`, `ci` the consistent
  index there), never `WithRoot`'s. `Serve_dist.authnPos.law` (`AuthOnKVLaws.lean`) takes the handler at this spec;
  proved, `Serve_dist.authnPos_law_holds` (`AuthOnKVLawsLinked.lean`, #84 part 2 authnPos, 2026-12-08), from the
  member's handler at the same text (`client.etcd_authenticateHandlerOkMdP`).
- `etcdAuthenticateSpecV_M` (server): under `memberWV` (`R1Upd`), a caller of the entry meets the strengthened spec.
- `etcdAuthenticateSpecV_D` (client): the entry holds at `New_user_dist`'s continuations: the log binding with the
  store's check, and `enabledVerdict … false` at `ErrAuthNotEnabled`'s description.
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

/-- **`passwordOkV` is `passwordChecked … nil`** (the latter's error disjunct is false at `nil`). -/
theorem passwordOkV_iff (γa : auth.AuthNames) (u : GoString) (rev : w64) :
    auth.passwordChecked (GF := GF) (.on γa) u rev GoInterface.nil ⊣⊢ passwordOkV γa u rev := by
  unfold auth.passwordChecked passwordOkV auth.authViewSnap auth.authViewSnapFrom
  constructor
  · iintro (⟨%h, -⟩ | ⟨-, Hv, Hs⟩)
    · exact absurd rfl h
    · iframe Hv Hs
  · iintro ⟨Hv, Hs⟩
    iright
    isplitr
    · ipureintro; rfl
    iframe Hv Hs

/-- **etcd's `Authenticate` with auth on at `γa`, at the call's metadata, strengthened**
(`client.etcdAuthenticateSpecWMd`, the continuation also told that the reply's token has a positive index; see the
file header; #84 part 2 (a3): until then the plain `etcdAuthenticateSpecWL`). -/
def etcdAuthenticateSpecWLMd (γa : auth.AuthNames) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(
    (□ ∀ d, (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ auth.enabledVerdict (.on γa) false) -∗ Ψe d) ∗
    ∀ t, auth.tokIssued γa t m.1 -∗ (∃ rev : w64, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗
      ⌜auth.tokIdxPos t⌝ -∗ Φ t)

/-- `etcdAuthenticateSpecWLMd` at the messages' models. -/
def etcdAuthenticateSpecLMd (γa : auth.AuthNames) :
    GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecWLMd γa

/-- The strengthened spec is the member's, at a continuation that ignores the index. -/
theorem etcdAuthenticateSpecWLMd_W (γa : auth.AuthNames) (md : GrpcMd) (m : GoString × GoString)
    (Φ : GoString → IProp GF) (Ψe : GoString → IProp GF) :
    client.etcdAuthenticateSpecWMd γa md m Φ Ψe ⊢ etcdAuthenticateSpecWLMd γa md m Φ Ψe := by
  unfold client.etcdAuthenticateSpecWMd etcdAuthenticateSpecWLMd
  iintro ⟨#HΨ, H⟩
  isplitr
  · iexact HΨ
  iintro %t Hi Hp %-
  iapply H $$ %t Hi Hp

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-- **Server side of `Authenticate`**: under R1 at member `mid` (`memberWV`), a caller of the entry meets the
member's strengthened spec at its auth slot `Γ.au mid`; the error clause passes through, the store's check is the
entry's `passwordOkV` (`passwordOkV_iff`). -/
theorem etcdAuthenticateSpecV_M (T : IProp GF) (Γ : DistView) (mid : w64) :
    ∀ md m Φ Ψe, memberWV T Γ mid ∗ etcdAuthenticateSpecV Γ mid md m Φ Ψe ⊢
      etcdAuthenticateSpecWLMd (Γ.au mid) md m (fun t => iprop(|={⊤}=> Φ t)) Ψe := by
  intro md m Φ Ψe
  unfold etcdAuthenticateSpecV etcdAuthenticateSpecWLMd memberWV R1Upd
  iintro ⟨⟨-, #HR⟩, #HΨ, H⟩
  isplitr
  · iexact HΨ
  iintro %t Hi ⟨%rev, Hp⟩ %hp
  imod HR $$ %⊤ %t %m.1 %CoPset.subseteq_top Hi %hp with Htok
  imodintro
  iapply H $$ %t Htok [Hp]
  iexists rev
  iapply (passwordOkV_iff _ _ _).1 $$ Hp

/-- **Client side of `Authenticate`**: the entry holds at `New_user_dist`'s continuations, a reply's token at the log
binding of the request's user with the store's check (`userTokAt`'s, the post's left disjunct), and an error's
description `authNotEnabledDesc` with `enabledVerdict … false` (what `getToken` turns into a success, the post's
right disjunct). -/
theorem etcdAuthenticateSpecV_D (Γ : DistView) (mid : w64) (md : GrpcMd) (u pw : GoString) :
    ⊢ etcdAuthenticateSpecV (GF := GF) Γ mid md (u, pw)
      (fun t => iprop(tokCmtV Γ.cl t u ∗
        ∃ rev : w64, auth.passwordChecked (.on (Γ.au mid)) u rev GoInterface.nil))
      (fun d => iprop(⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗
        auth.enabledVerdict (.on (Γ.au mid)) false)) := by
  unfold etcdAuthenticateSpecV
  isplitr
  · iintro !> %d H
    iexact H
  · iintro %t H ⟨%rev, Hp⟩
    isplitl [H]
    · iexact H
    · iexists rev
      iapply (passwordOkV_iff _ _ _).2 $$ Hp

end authn

end authon
end etcd_dist
end EtcdGrove
end Perennial
