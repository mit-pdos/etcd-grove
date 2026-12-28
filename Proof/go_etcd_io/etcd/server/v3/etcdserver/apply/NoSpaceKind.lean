/-
**Which requests may be answered `ErrNoSpace`** (#89 piece F, 2026-12-24): a put, a transaction with a put or a lease
grant (`quotaMay`), whatever the chain. Two layers answer it: the capped applier, which refuses without applying
(`apply/capped.go`: `.rejected .noSpace`), and the quota applier, which applies and then answers it (`apply/quota.go`:
`.applied _ true`). Neither overrides `DeleteRange`, `Compaction` or the lease and auth methods; a range never goes
through raft. So a client's delete or compaction is not answered `ErrNoSpace` by the apply thread.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace apply

/-- **The outcome is answered `ErrNoSpace`**, by either layer. -/
def Outcome.isNoSpace : Outcome → Bool
  | .rejected .noSpace => true
  | .applied _ true => true
  | _ => false

/-- The backend's own outcome is never answered `ErrNoSpace`. -/
theorem backendStep_not_noSpace [GooseExts] {rq : IRRModel} {log : mvcc.Log} {o : Outcome} (h : backendStep rq log o) :
    o.isNoSpace = false := by
  unfold backendStep at h
  split at h
  · obtain ⟨op, -, ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := h <;> rfl
  · obtain ⟨op, -, rfl⟩ := h; rfl
  · subst h; rfl
  · obtain ⟨t, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h <;> rfl
  · obtain ⟨id, -, rfl⟩ := h; rfl
  · subst h; rfl
  · exact h.elim
  · rcases h with rfl | rfl <;> rfl

/-- **Only a put, a transaction with a put or a grant is answered `ErrNoSpace`**, at any chain. -/
theorem chainStep_noSpace_kind [GooseExts] {rq : IRRModel} {log : mvcc.Log} :
    ∀ (c : Chain) {o : Outcome}, chainStep backendStep c rq log o → o.isNoSpace = true →
      quotaMay rq = true
  | .backend, o, h, hn => by rw [backendStep_not_noSpace h] at hn; cases hn
  | .corrupt c, o, h, hn => by
      unfold chainStep at h
      split at h
      · subst h; cases hn
      · exact chainStep_noSpace_kind c h hn
  | .capped c, o, h, hn => by
      unfold chainStep at h
      split at h
      · rename_i hk
        exact quotaMay_of_kind hk
      · split at h
        · rename_i hk
          refine quotaMay_of_txn hk (fun hf => ?_)
          cases hc : cappedRejectsRq rq
          · have h2 := h.2 hf
            rw [hc] at h2
            have hm := chainStep_noSpace_kind c h2 hn
            unfold quotaMay at hm
            rw [hc, (rqTxnFitsB_iff rq).2 hf] at hm
            simp at hm
          · rfl
        · exact chainStep_noSpace_kind c h hn
  | .auth on c, o, h, hn => by
      unfold chainStep at h
      split at h
      · rcases h with ⟨-, rfl⟩ | h
        · cases hn
        · exact chainStep_noSpace_kind c h hn
      · exact chainStep_noSpace_kind c h hn
  | .quota c, o, h, hn => by
      rcases h with h | ⟨h, -⟩
      · exact chainStep_noSpace_kind c h hn
      · exact h

end apply
end EtcdGrove
end Perennial
