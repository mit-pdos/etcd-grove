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
- `etcdAuthenticateSpecV_M` (server): under `R1Upd` and the member's read facts, a caller of the entry meets the strengthened spec.
- `etcdAuthenticateSpecV_D` (client): the entry holds at `New_user_dist`'s continuations: the log binding with the
  store's check, and `enabledVerdict … false` at `ErrAuthNotEnabled`'s description.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnKVW
public import Proof.go_etcd_io.etcd.client.v3.AuthnSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnFloor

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
def etcdAuthenticateSpecWLMd (γa : auth.AuthNames) (γr : ReadNames) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(
    |={⊤}=> ∃ c : w64, committedAtLeast γr c ∗
    (□ ∀ d, ⌜d ∉ authnNeverDescs⌝ -∗ (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗
        auth.enabledVerdict (.on γa) false ∗ loginFloorAt (.on γa) γr c m.1 m.2) -∗ Ψe d) ∗
    ∀ t, auth.tokIssued γa t m.1 -∗ (∃ rev : w64, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗
      ⌜auth.tokIdxPos t⌝ -∗ loginFloorAt (.on γa) γr c m.1 m.2 -∗ Φ t)

/-- `etcdAuthenticateSpecWLMd` at the messages' models. -/
def etcdAuthenticateSpecLMd (γa : auth.AuthNames) (γr : ReadNames) :
    GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecWLMd γa γr

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-- **The login's state at a committed prefix**: a state recorded at or after the floor's index is `kvAuth` of a
requested log extending `L₀` (the floor's `□` conjunct). -/
theorem loginFreshV_of_floor (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat) (u pw : GoString) :
    authFloorV Γ mid L₀ m ∗ auth.loginOkFrom (.on (Γ.au mid)) m u pw ⊢
      |={⊤}=> loginFreshV (GF := GF) Γ L₀ u pw := by
  unfold authFloorV auth.loginOkFrom loginFreshV
  iintro ⟨⟨%L, %i0, %Hi0, -, -, #Hw⟩, %j, %st, #Hst, %Hp⟩
  have hE : authTieReadMask ⊆ (⊤ : CoPset) ∧ i0 ≤ j := ⟨fun _ _ => CoPset.mem_full, by omega⟩
  ihave Hw' := Hw $$ %⊤ %j %st %hE Hst
  imod Hw' with ⟨%L', %HL', #HL'⟩
  imodintro
  iexists L'
  iframe HL'
  ipureintro
  exact ⟨HL'.1, HL'.2 ▸ Hp.2⟩

/-- **A read-index bound for a login fresh above `L₀`**: from the member's read facts and a lower bound `L₀` of the
requested log, a bound `c` the member has committed through, at which a login good at a floor of `c` is good at a
requested log extending `L₀` (`authFloorV_M.law`, `loginFreshV_of_floor`). -/
theorem loginFresh_bound (Γ : DistView) (mid : w64) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (L₀ : List EntryModel) (hM : E.authMode = .on (Γ.au mid)) (hkr : kvCongr γr.kv Γ.kv)
    (hhr : γr.kv.hist = Γ.kv.hist) (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    isServerReadM (GF := GF) true s E γr ∗ monoListLbOwn Γ.kv.rlog L₀ ⊢
      iprop(|={⊤}=> ∃ c : w64, committedAtLeast γr c ∗
        □ (∀ (u : GoString) (pw : GoString), loginFloorAt (.on (Γ.au mid)) γr c u pw ={⊤}=∗ loginFreshV Γ L₀ u pw)) := by
  iintro H
  imod (authFloorV_M_law_holds s E γr Γ mid L₀ hM hkr hhr hrr) $$ H with ⟨%c, #Hc, #HFl⟩
  imodintro
  iexists c
  iframe Hc
  iintro !> %u %pw Hl
  iunfold loginFloorAt at Hl
  icases Hl with ⟨%n, Hf, Hl⟩
  imod HFl $$ %n Hf with Hf
  iapply (loginFreshV_of_floor Γ mid L₀ n u pw)
  iframe Hf Hl

/-- **Server side of `Authenticate`**: under R1 at member `mid` and the member's read facts, a caller of the entry
meets the member's strengthened spec at its auth slot `Γ.au mid`, its read-index bound taken from the caller's `L₀`
(`loginFresh_bound`); the store's check is the entry's `passwordOkV` (`passwordOkV_iff`), the login's floor
`loginFreshV`. -/
theorem etcdAuthenticateSpecV_M (Γ : DistView) (mid : w64) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (hM : E.authMode = .on (Γ.au mid)) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    ∀ md m Φ Ψe, (R1Upd (Γ.au mid) Γ.cl ∗ isServerReadM true s E γr) ∗ etcdAuthenticateSpecV Γ mid md m Φ Ψe ⊢
      etcdAuthenticateSpecWLMd (Γ.au mid) γr md m (fun t => iprop(|={⊤}=> Φ t))
        (fun d => iprop(|={⊤}=> Ψe d)) := by
  intro md m Φ Ψe
  unfold etcdAuthenticateSpecV etcdAuthenticateSpecWLMd R1Upd
  iintro ⟨⟨#HR, #Hrd⟩, %L₀, #HL0, #HΨ, H⟩
  imod (loginFresh_bound Γ mid s E γr L₀ hM hkr hhr hrr) $$ [] with ⟨%c, #Hc, #HFr⟩
  · iframe Hrd HL0
  imodintro
  iexists c
  iframe Hc
  isplitr
  · iintro !> %d %hn Hver
    by_cases h : d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc
    · ihave ⟨Hv, Hl⟩ := Hver $$ %h
      imod HFr $$ Hl with Hl
      imodintro; iapply HΨ $$ %d %hn; iintro -; iframe Hv Hl
    imodintro; iapply HΨ $$ %d %hn; iintro %hd; contradiction
  iintro %t Hi ⟨%rev, Hp⟩ %hp Hl
  imod HFr $$ Hl with Hl
  imod HR $$ %⊤ %t %m.1 %CoPset.subseteq_top Hi %hp with Htok
  imodintro
  iapply H $$ %t Htok [Hp] Hl
  iexists rev
  iapply (passwordOkV_iff _ _ _).1 $$ Hp

/-- **Client side of `Authenticate`**: at any requested-log prefix `L₀` the caller holds, the entry holds, as often as
wanted (a client's refreshes included), at the continuations: a reply's token at the log binding of the request's
user with the store's check and the login's freshness (`loginFreshV`); an error's description `authNotEnabledDesc`
(what `getToken` turns into a success) with `enabledVerdict … false` and the login's freshness. -/
theorem etcdAuthenticateSpecV_D (Γ : DistView) (mid : w64) (md : GrpcMd) (L₀ : List EntryModel) (u pw : GoString) :
    monoListLbOwn Γ.kv.rlog L₀ ⊢ □ etcdAuthenticateSpecV (GF := GF) Γ mid md (u, pw)
      (fun t => iprop(tokCmtV Γ.cl t u ∗
        (∃ rev : w64, auth.passwordChecked (.on (Γ.au mid)) u rev GoInterface.nil) ∗ loginFreshV Γ L₀ u pw))
      (fun d => iprop(⌜d ∉ authnNeverDescs⌝ ∗ (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗
        auth.enabledVerdict (.on (Γ.au mid)) false ∗ loginFreshV Γ L₀ u pw))) := by
  unfold etcdAuthenticateSpecV
  iintro #HL !>
  iexists L₀
  iframe HL
  isplitr
  · iintro !> %d %hn H
    isplitr
    · ipureintro; exact hn
    · iexact H
  · iintro %t H ⟨%rev, Hp⟩ HF
    isplitl [H]
    · iexact H
    isplitl [Hp]
    · iexists rev
      iapply (passwordOkV_iff _ _ _).2 $$ Hp
    · iexact HF

end authn

end authon
end etcd_dist
end EtcdGrove
end Perennial
