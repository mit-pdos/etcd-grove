/-
**The auth-on `Authenticate` entry with the login's freshness, at a client** (#101 item 6's old-password check): what
a client that fixed a prefix `L₀` of the requested log has of every `Authenticate` call.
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

/-- The auth-on `Auth/Authenticate` entry (`etcdAuthenticateSpecV`, `SvcOnDefs.lean`, which has this text since WP4),
under the name the client end was given. -/
abbrev etcdAuthenticateSpecVF (Γ : DistView) (mid : w64) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  etcdAuthenticateSpecV Γ mid

/-- What a client that fixed `L₀` when it was made has of every `Authenticate` call, the refreshes'
included: the premise is persistent, so one registration serves them all. -/
theorem etcdAuthenticateSpecVF_client (Γ : DistView) (mid : w64) (md : GrpcMd) (L₀ : List EntryModel)
    (u pw : GoString) :
    monoListLbOwn Γ.kv.rlog L₀ ⊢ □ etcdAuthenticateSpecVF (GF := GF) Γ mid md (u, pw)
      (fun t => iprop(tokCmtV Γ.cl t u ∗ loginFreshV Γ L₀ u pw))
      (fun d => iprop(⌜d ∉ authnNeverDescs⌝ ∗
        (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ loginFreshV Γ L₀ u pw))) := by
  unfold etcdAuthenticateSpecVF etcdAuthenticateSpecV
  iintro #HL !>
  iexists L₀
  iframe HL
  isplitr
  · iintro !> %d %hn H
    isplitr
    · ipureintro; exact hn
    iintro %hd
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
