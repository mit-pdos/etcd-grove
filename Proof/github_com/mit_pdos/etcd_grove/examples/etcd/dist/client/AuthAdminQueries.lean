/-
**The authAdmin workload's session and the auth queries** (#102 item 5, 2026-12-22): what an answered query
(`authAnsweredD` at the session's lower bound) says between two administration requests (`aaSess_answered`): it is the
answer of a state of view `aaV k`, and the session is unchanged. `aaStOf`: Go's `aaState` as the check's expected state
(`AASt`); `aaUntold`: a state at which a principal gets no answer from the four queries `aaNotAdmin` sends.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminAnswers
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthQueryDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net auth go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.authd

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- Go's `aaState` (what the steps so far made), as the expected state of a check. -/
def aaStOf (s : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaState) : AASt :=
  ⟨s.user', s.held', s.role', s.perm', s.on'⟩

/-- **At `st`, the principal `P` is told nothing** by `UserList`, `RoleList`, `UserGet root` and `RoleGet rw` (the
requests of `aaNotAdmin`), whatever header user its call is bound to. -/
def aaUntold (P : Option GoString) (st : AuthState) : Prop :=
  ∀ user, userOk P user →
    (∀ a, ¬ authQueryAns st user .userList a) ∧ (∀ a, ¬ authQueryAns st user .roleList a) ∧
      (∀ a, ¬ authQueryAns st user (.userGet go!"root") a) ∧ (∀ a, ¬ authQueryAns st user (.roleGet go!"rw") a)

/-- `w` after `UserRevokeRole` (10 requests), and a client with no credentials after the last `AuthEnable` (19). -/
theorem aaUntold_of_fits (k : Nat) (P : Option GoString) (st : AuthState)
    (hk : (k = 10 ∧ P = some go!"w") ∨ (k = 19 ∧ P = none)) (hf : aaFits (aaV k) st) : aaUntold P st :=
  fun user hu => aaNotAdmin_refused k P st user hk hf hu

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **An answered query, between requests**: the answer of a state of view `aaV k`, to a user the principal may be
bound to; the session is unchanged. -/
theorem aaSess_answered [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (γp γf : GName) (k : Nat) (Lc : List EntryModel) (P : Option GoString) (q : AuthQuery) (a : q.Ans) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ authAnsweredD eps Γ γR P q a Lc ={⊤}=∗
      aaSess Γ γR γp γf k Lc ∗
      ⌜∃ (st : AuthState) (user : GoString), aaFits (aaV k) st ∧ userOk P user ∧ authQueryAns st user q a⌝ := by
  iintro Hs Ha
  icases (authAnsweredD_elim eps Γ γR P q a Lc) $$ Ha with ⟨%user, %L, #HL, %hp⟩
  obtain ⟨hpre, hu, hans⟩ := hp
  ihave %hf : ⌜aaFits (aaV k) (kvAuth Γ.kv Lc)⌝ $$ [Hs]
  · iunfold aaSess at Hs; icases Hs with ⟨-, -, -, -, -, %h⟩; ipureintro; exact h.1
  imod (aaSess_fixed Γ γR γp γf k Lc L hpre) $$ Hs HL with ⟨Hs, %hka⟩
  imodintro
  iframe Hs
  ipureintro
  exact ⟨kvAuth Γ.kv L, user, by rw [hka]; exact hf, hu, hans⟩

/-- **A principal told nothing gets no answer** from a query of `aaNotAdmin`. -/
theorem aaSess_untold [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (γp γf : GName) (k : Nat) (Lc : List EntryModel) (P : Option GoString) (q : AuthQuery) (a : q.Ans)
    (hq : ∀ st user, aaFits (aaV k) st → userOk P user → ¬ authQueryAns st user q a) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ authAnsweredD eps Γ γR P q a Lc ={⊤}=∗ False := by
  iintro Hs Ha
  imod (aaSess_answered eps Γ γR γp γf k Lc P q a) $$ Hs Ha with ⟨-, %h⟩
  obtain ⟨st, user, hf, hu, hans⟩ := h
  exact (hq st user hf hu hans).elim

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
