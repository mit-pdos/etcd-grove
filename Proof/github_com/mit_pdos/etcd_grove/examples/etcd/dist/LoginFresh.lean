/-
**What `Authenticate` and `clientv3.New` tell of a login, in the cluster's log** (#101 item 6's
old-password check): `loginFreshV Γ L₀ u pw`, the fact the auth-on `Auth/Authenticate` entry gives for a
prefix `L₀` its caller holds, both on success and at `ErrAuthNotEnabled`'s description (which the client's
`getToken` turns into a success, `client.go:299`). Heap-free (a service table's entry holds it) and
persistent; the laws a client needs are `loginFreshV_mono` and `loginFreshV_refused`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef
public import Proof.go_etcd_io.etcd.server.v3.auth.PwAccepts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

/-- **The login `(u, pw)` was good no earlier than `L₀`** (persistent): at the auth state of some prefix
`L'` of the cluster's requested log that extends `L₀`, auth is off or `u`'s stored password accepts `pw`
(`auth.loginOk`). -/
def loginFreshV (Γ : DistView) (L₀ : List EntryModel) (u pw : GoString) : IProp GF :=
  iprop(∃ L' : List EntryModel, ⌜L₀ <+: L'⌝ ∗ monoListLbOwn Γ.kv.rlog L' ∗
    ⌜auth.loginOk (kvAuth Γ.kv L') u pw⌝)

instance loginFreshV_persistent (Γ : DistView) (L₀ : List EntryModel) (u pw : GoString) :
    Persistent (loginFreshV (GF := GF) Γ L₀ u pw) := by
  unfold loginFreshV; infer_instance

/-- A fact at a longer prefix is one at a shorter. -/
theorem loginFreshV_mono (Γ : DistView) {L₁ L₀ : List EntryModel} (h : L₁ <+: L₀) (u pw : GoString) :
    loginFreshV (GF := GF) Γ L₀ u pw ⊢ loginFreshV Γ L₁ u pw := by
  unfold loginFreshV
  iintro ⟨%L', %hp, #HL, %hok⟩
  iexists L'
  iframe HL
  ipureintro
  exact ⟨h.trans hp, hok⟩

/-- **An old password is refused**: a client that knows the auth state of every requested log extending
`L₀` to have auth on and `u`'s password a hash of `q` (the workload's session, `aaSess_fixed`) has no login
with a `p` that does not collide with `q`. -/
theorem loginFreshV_refused (Γ : DistView) (L₀ : List EntryModel) (u p q : GoString) (E : CoPset)
    (S : IProp GF) (hn : bcrypt.NoCollision p q) :
    S ∗ loginFreshV (GF := GF) Γ L₀ u p ∗
      (∀ L' : List EntryModel, ⌜L₀ <+: L'⌝ -∗ monoListLbOwn Γ.kv.rlog L' -∗ S ={E}=∗
        ⌜(kvAuth Γ.kv L').enabled = true ∧
          ∃ h, (kvAuth Γ.kv L').pws !! u = some h ∧ bcrypt.isHashOf h q⌝) ⊢ |={E}=> False := by
  unfold loginFreshV
  iintro ⟨HS, ⟨%L', %hp, #HL, %hok⟩, HK⟩
  imod HK $$ %L' %hp HL HS with %hk
  obtain ⟨hen, h, hpw, hh⟩ := hk
  exact absurd hok (auth.loginOk_refused hen hpw hh hn)

end defs

end authon
end etcd_dist
end EtcdGrove
end Perennial
