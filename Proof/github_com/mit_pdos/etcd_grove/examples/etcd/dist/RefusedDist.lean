/-
**Why a client's request was refused, at the cluster view** (#101 item 6, error reasons, S12, 2026-12-22): `refusedD`, the
error arm of `KV_PutOn_dist` and `KV_GetOn_dist`: `SvcOnDefs.lean`'s `refusalWhyV` (a server's reason, at an attempt's token)
told in the dist client's terms, at its principal `P` (`principalOf cfg`) and the requested log's prefixes past its lower
bound `L₀`. A client that knows the auth state from `L₀` on refutes a wrong refusal: a permitted user is not told
"permission denied" (`permDeniedD_absurd`), nor any client "user name is empty" with auth off (`authOnD`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **Auth is on at a prefix of the requested log past `L₀`** (persistent; `authOnV`). -/
def authOnD (Γ : DistView) (γR : ServerRaftNames) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ L : List EntryModel, srvReqLogLb γR L ∗ ⌜L₀ <+: L ∧ (kvAuth Γ.kv L).enabled = true⌝)

instance authOnD_persistent (Γ : DistView) (γR : ServerRaftNames) (L₀ : List EntryModel) :
    Persistent (authOnD (GF := GF) Γ γR L₀) := by
  unfold authOnD; infer_instance

/-- **The auth store denies the principal `P` one of the permissions `ps`** (persistent; `permDeniedV`): `P` names a
user, and for one permission of `ps` the user is absent, or without the root role and not covered by its roles. The
user is read at `Lu`'s state and its roles' permissions at `Lc`'s, two prefixes of the requested log past `L₀` (a
read's check takes the user and the permission cache at separate times; `isOpPermitted`, `auth/store.go:868-906`). -/
def permDeniedD (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) : IProp GF :=
  iprop(∃ (user : GoString) (Lu Lc : List EntryModel), ⌜P = some user⌝ ∗
    srvReqLogLb γR Lu ∗ srvReqLogLb γR Lc ∗
    ⌜L₀ <+: Lu ∧ L₀ <+: Lc ∧ ∃ p ∈ ps, ∀ u, (kvAuth Γ.kv Lu).users !! user = some u → ¬ auth.isRoot u ∧
      ∀ u', (kvAuth Γ.kv Lc).users !! user = some u' →
        auth.coversX (kvAuth Γ.kv Lc) u' p.2.2 p.1 p.2.1 = false⌝)

instance permDeniedD_persistent (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (L₀ : List EntryModel) (ps : List apply.Perm3) : Persistent (permDeniedD (GF := GF) Γ γR P L₀ ps) := by
  unfold permDeniedD; infer_instance

/-- **What a refusal of the description `d` says** (persistent; `refusalWhyV`): "permission denied", that auth is on and
the store denies `P` one of the permissions `ps` the request needs; "user name is empty", that auth is on. -/
def refusalWhyD (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (d : GoString) : IProp GF :=
  iprop((⌜d = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ → authOnD Γ γR L₀ ∗ permDeniedD Γ γR P L₀ ps) ∗
    (⌜d = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ → authOnD Γ γR L₀))

instance refusalWhyD_persistent (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (L₀ : List EntryModel) (ps : List apply.Perm3) (d : GoString) :
    Persistent (refusalWhyD (GF := GF) Γ γR P L₀ ps d) := by
  unfold refusalWhyD; infer_instance

/-- **Why the request that needs `ps` failed with `err`** (persistent): if `err` is an `rpctypes.EtcdError` (what the
client makes of a server's error with an etcd description, `ContextError`/`rpctypes.Error`), what its description says
(`refusalWhyD`). Of any other error, nothing. -/
def refusedD (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (err : GoInterface) : IProp GF :=
  iprop(∀ x : v3rpc.rpctypes.EtcdError, ⌜err = interface.mkOk v3rpc.rpctypes.EtcdError.ty #x⌝ →
    refusalWhyD Γ γR P L₀ ps x.desc')

instance refusedD_persistent (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (L₀ : List EntryModel) (ps : List apply.Perm3) (err : GoInterface) :
    Persistent (refusedD (GF := GF) Γ γR P L₀ ps err) := by
  unfold refusedD; infer_instance

/-- **A denial contradicts an auth state that permits the user**: if `P`'s user is present in `st` and `st` covers
every permission of `ps`, one of the denial's two prefixes past `L₀` does not have `st`'s auth state. So a client that
knows every prefix past `L₀` to have the auth state `st` is not denied. -/
theorem permDeniedD_absurd (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (st : auth.AuthState)
    (h : ∀ user, P = some user → ∃ u, st.users !! user = some u ∧
      ∀ p ∈ ps, auth.coversX st u p.2.2 p.1 p.2.1 = true) :
    permDeniedD (GF := GF) Γ γR P L₀ ps ⊢ ∃ Lu Lc : List EntryModel, srvReqLogLb γR Lu ∗ srvReqLogLb γR Lc ∗
      ⌜L₀ <+: Lu ∧ L₀ <+: Lc ∧ ¬ (kvAuth Γ.kv Lu = st ∧ kvAuth Γ.kv Lc = st)⌝ := by
  unfold permDeniedD
  iintro ⟨%user, %Lu, %Lc, %hP, #Hu, #Hc, %hd⟩
  iexists Lu, Lc
  iframe Hu Hc
  ipureintro
  obtain ⟨h1, h2, p, hp, hd⟩ := hd
  refine ⟨h1, h2, ?_⟩
  rintro ⟨e1, e2⟩
  obtain ⟨u, hu, hcov⟩ := h user hP
  rw [e1, e2] at hd
  have := (hd u hu).2 u hu
  rw [hcov p hp] at this
  exact absurd this (by decide)

end defs

end authd
end etcd_dist
end EtcdGrove
end Perennial
