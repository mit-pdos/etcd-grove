/-
**The auth layer's verdict under a raised `NOSPACE` alarm** (#89 piece E): the capped applier refuses a write before
the auth layer checks anything (`apply/uber_applier.go:74-84`, `apply/capped.go:33-46`), so the outcome's verdict is
`apply.capOut`'s; it gives the proposer the same tie (`authTie`) and the model's log. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CapOut
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchKVL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

section pure
variable [GooseExts]

/-- **`authTie` from the capped verdict** (`authTie_of_kvOutL` at either alarm state `cap`). -/
theorem authTie_of_capOut (cap : Bool) (γa : auth.AuthNames) (hs : List auth.AuthState) (st : auth.AuthState)
    (hl : hs.getLast? = some st) (rq : apply.IRRModel) (log : mvcc.Log) (lt : LeaseTable)
    (out : apply.ApplyOut)
    (h : ∀ o b, out = .dispatched o b → apply.capOut cap rq
      (apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq log) o)
    (hex : ∀ o b, out = .dispatched o b → plainCover rq ∨ apply.leaseExactL lt.ids rq log o) :
    authTie st log lt rq out := by
  by_cases hc : cap = true ∧ apply.cappedRefuses rq = true
  · intro _ _ o skip hout
    have ho : o = .rejected .noSpace := by
      have h' := h o skip hout
      unfold apply.capOut at h'
      rwa [if_pos hc] at h'
    refine ⟨fun e => ?_, fun _ => Or.inr ⟨ho, hc.2⟩, hex o skip hout⟩
    rw [ho] at e; cases e
  · refine authTie_of_kvOutL γa hs st hl rq log lt out (fun o b hout => ?_) hex
    have h' := h o b hout
    unfold apply.capOut at h'
    rwa [if_neg hc] at h'

/-- **A granted write is applied or refused for space, never for permission**: what a client permitted at the entry
learns under the capped verdict. -/
theorem capOut_ne_auth_of_granted (cap : Bool) (γa : auth.AuthNames) (hs : List auth.AuthState) (st : auth.AuthState)
    (hl : hs.getLast? = some st) (rq : apply.IRRModel) (log : mvcc.Log) (o : apply.Outcome)
    (h : apply.capOut cap rq
      (apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq log) o)
    (hg : kvGrantedL st (mvcc.leaseItemsOf (mvcc.stateAfter log)) rq) : o ≠ .rejected .auth := by
  intro e
  unfold apply.capOut at h
  split at h
  · rw [h] at e; cases e
  · rcases kvGrantedL_of_kvOutL γa hs st hl _ rq log o h with ⟨-, hn⟩ | ⟨hc, -⟩
    · exact hn hg
    · exact chainStep_quota_not_auth rq log o hc e

end pure

end EtcdGrove
end Perennial
