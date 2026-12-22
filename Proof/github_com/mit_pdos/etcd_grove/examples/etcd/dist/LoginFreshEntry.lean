/-
**The auth-on `Authenticate` entry with the login's freshness** (#101 item 6's old-password check), the
statement WP4 proves of the server and puts in `etcdSvcOn` in place of `etcdAuthenticateSpecV`
(`SvcOnDefs.lean`); nothing uses it yet. The caller names a prefix `L₀` of the requested log.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SvcOnDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFresh

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

/-- `etcdAuthenticateSpecV` whose caller holds a lower bound `L₀` of the requested log: a reply, and the
description `authNotEnabledDesc`, each also give `loginFreshV Γ L₀` of the request's user and password. -/
def etcdAuthenticateSpecVF (Γ : DistView) (mid : w64) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
    (□ ∀ d, (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗
        auth.enabledVerdict (.on (Γ.au mid)) false ∗ loginFreshV Γ L₀ m.1 m.2) -∗ Ψe d) ∗
    ∀ t, tokCmtV Γ.cl t m.1 -∗ (∃ rev : w64, passwordOkV (Γ.au mid) m.1 rev) -∗
      loginFreshV Γ L₀ m.1 m.2 -∗ Φ t)

/-- What a client that fixed `L₀` when it was made has of every `Authenticate` call, the refreshes'
included: the premise is persistent, so one registration serves them all. -/
theorem etcdAuthenticateSpecVF_client (Γ : DistView) (mid : w64) (md : GrpcMd) (L₀ : List EntryModel)
    (u pw : GoString) :
    monoListLbOwn Γ.kv.rlog L₀ ⊢ □ etcdAuthenticateSpecVF (GF := GF) Γ mid md (u, pw)
      (fun t => iprop(tokCmtV Γ.cl t u ∗ loginFreshV Γ L₀ u pw))
      (fun d => iprop(⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ loginFreshV Γ L₀ u pw)) := by
  unfold etcdAuthenticateSpecVF
  iintro #HL !>
  iexists L₀
  iframe HL
  isplitr
  · iintro !> %d H %hd
    ihave ⟨-, HF⟩ := H $$ %hd
    iexact HF
  · iintro %t Ht - HF
    isplitl [Ht]
    · iexact Ht
    · iexact HF

end defs

end authon
end etcd_dist
end EtcdGrove
end Perennial
