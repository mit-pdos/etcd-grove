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

/-- **An old password is refused**: the login with `p`, which does not collide with `q`, was good at a
requested log extending `L₀` whose auth state does not have auth on and `u`'s password stored as a hash of
`q`. A client that knows every such log's state to have both (the workload's session, `aaSess_fixed`)
concludes `False`. -/
theorem loginFreshV_refused (Γ : DistView) (L₀ : List EntryModel) (u p q : GoString)
    (hn : bcrypt.NoCollision p q) :
    loginFreshV (GF := GF) Γ L₀ u p ⊢ ∃ L' : List EntryModel, ⌜L₀ <+: L'⌝ ∗ monoListLbOwn Γ.kv.rlog L' ∗
      ⌜¬ ((kvAuth Γ.kv L').enabled = true ∧
        ∃ h, (kvAuth Γ.kv L').pws !! u = some h ∧ bcrypt.isHashOf h q)⌝ := by
  unfold loginFreshV
  iintro ⟨%L', %hp, #HL, %hok⟩
  iexists L'
  iframe HL
  ipureintro
  exact ⟨hp, fun ⟨hen, h, hpw, hh⟩ => auth.loginOk_refused hen hpw hh hn hok⟩

end defs

end authon
end etcd_dist
end EtcdGrove
end Perennial
