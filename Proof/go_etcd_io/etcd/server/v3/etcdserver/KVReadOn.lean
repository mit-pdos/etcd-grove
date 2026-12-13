/-
**The KV invariant's readers in the auth mode `on`** (the auth plan's E2u, 2026-10-26;
`notes/decisions.md`, "E2u of the auth plan"): the counterparts over E2q's mode-`on` invariants
(`kvInv`, `kvCertInv`, `KVApplyOn.lean`) of what the server's readers learn from the mode-off
ones: the KV invariant's step at a commit (`kvInvOn_facts_snoc`,
`kvInvOn_commit_granted`, `kvInvOn_commit_keep`), where a client's update fires: a granted plain
write steps the KV state by its request, an admin entry or a refused one keeps it. (The `lean`
merge, R6, 2026-11-07: the readers of mvcc's certificate `certOk`, `kv_cert_read_on` and
`kv_cert_floor_on`, deleted: unused since the request path reads the store's raft witness `E.Nx`.)

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver


section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The mode-`on` KV invariant's pure facts, one committed entry on** (`kvInv_facts_snoc`'s):
the entry meets the committer's obligation (`commitOkOn`: admitted and determinate at the model's
state after `L`), and its index the next. -/
theorem kvInvOn_facts_snoc (γ : ServerRaftNames) (γk : KVNames)
    (L : List EntryModel) (e : EntryModel)
    (hok : plainLogOn γk.lm L ∧ detLogOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L ∧ srvIdxOkW γ.ai0 L ∧
      uint.Z γk.c0 ≤ uint.Z γ.ai0 ∧ γk.ch0 = apply.alarmChain true false false ∧
      (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ γk.rlog = γ.raft.log ∧ kvLogSmall γk L ∧
      cmpLogOk γk L ∧ (γk.au = false → noAdminAbove γk.c0 L) ∧ ttlNxLog γk.lt.cap L)
    (hidx' : srvIdxOkW γ.ai0 (L ++ [e]))
    (hc : commitOkOn γk.lm γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L e) (hcl : cmpEntryOk γk L e)
    (hsz : L.length + 1 < 2 ^ 61)
    (hae : γk.au = false → ∀ rq, apply.irrDecode e.data = some rq →
      adminDispatchKind (apply.dispatchKind rq) = false)
    (hnx : ttlNxEntry γk.lt.cap e) :
    plainLogOn γk.lm (L ++ [e]) ∧ detLogOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (L ++ [e]) ∧
      srvIdxOkW γ.ai0 (L ++ [e]) ∧ uint.Z γk.c0 ≤ uint.Z γ.ai0 ∧
      γk.ch0 = apply.alarmChain true false false ∧
      (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ γk.rlog = γ.raft.log ∧
      kvLogSmall γk (L ++ [e]) ∧ cmpLogOk γk (L ++ [e]) ∧
      (γk.au = false → noAdminAbove γk.c0 (L ++ [e])) ∧ ttlNxLog γk.lt.cap (L ++ [e]) := by
  obtain ⟨hp, hd, -, hc0, hch, h0, hrl, hsm, hcl', hna, hnxL⟩ := hok
  obtain ⟨hp', hd'⟩ := logOn_snoc γk.lm γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L e hp hd hc
  exact ⟨hp', hd', hidx', hc0, hch, h0, hrl, kvLogSmall_snoc γk L e hsm hsz,
    cmpLogOk_snoc γk L e hcl' hcl, fun hau => noAdminAbove_snoc γk.c0 L e (hna hau)
      (fun rq _ _ hdec => hae hau rq hdec), ttlNxLog_snoc _ L e hnxL hnx⟩

/-- **A granted request's commit fires its client's update** (the ghost step at the commit, in
the mode `on`): the invariant's half of the state's ghost variable at the committed log `L`'s model
and table and a client's `etcdKV` at `σ` agree, and both move to the request's step, which is the
model's state after `L ++ [e]` (`kvModelOn_snoc_granted`; auth-lease S3a: any kind, the lease arms of
`kvOpStep` included, its lease part granted at the model's lease items). (Lease timing S5 stage B, claim tie
step 1, ledger 2026-12-07) The request carries no lease-primary claim (a client's: `reqPropOkOn`'s write form),
so no later claim supersedes it. -/
theorem kvInvOn_commit_granted (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (σ : KVState)
    (hch : γk.ch0 = apply.alarmChain true false false)
    (h0 : γk.log0 ≠ []) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (hna : apply.needAdminPermission rq = false)
    (hg : apply.authKVKind (apply.dispatchKind rq) = true →
      kvGrantedL (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).1
        (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq)
    (hc0 : rq.leaseRevokeClaim = W64 0) :
    ⊢ ghostVar (GF := GF) γk.st (1 : Qp).half
        (kvStateOf (kvModel γk L) (kvLeases γk L)) -∗ etcdKV γk σ ==∗
      ⌜σ = kvStateOf (kvModel γk L) (kvLeases γk L)⌝ ∗
      ghostVar γk.st (1 : Qp).half
        (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) ∗
      etcdKV γk (kvReqStep rq σ) := by
  iintro Hσ Hc
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  have hg' : apply.authKVKind (apply.dispatchKind rq) = true →
      kvGrantedL (kvFold γk L).1 (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq := by
    have hf : (kvFold γk L).1 = (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).1 := by
      unfold kvFold claimMask; exact kvRaftOfOn_claimMaskFrom_fst _ _ _ _ _ _ rfl
    rw [hf]; exact hg
  have hst : kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) =
      kvReqStep rq (kvStateOf (kvModel γk L) (kvLeases γk L)) := by
    by_cases hs : revokeSkipped γk.c0 (kvClaim γk L) e
    · -- (claim tie step 1) the request carries no claim: never skipped
      exfalso
      obtain ⟨-, -, -, rq', hd', -, hc', -⟩ := hs
      rw [hdec] at hd'
      cases hd'
      exact hc' hc0
    exact kvModelOn_snoc_granted γk L e rq hch h0 ht hd hdec hidx hna hg' hs
  imod ghostVar_update_halves (kvReqStep rq σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
  imodintro
  isplitr
  · ipureintro; exact Hag.symm
  rw [hst, Hag]
  iframe Hσ
  iunfold etcdKV
  iexact Hc

/-- **An entry that keeps the KV log and the table keeps the state** (an admin entry,
`kvModelOn_snoc_admin`, or a refused one, `kvModelOn_snoc_refused`): the invariant's half moves to
`L ++ [e]` unchanged, no client's update fires. -/
theorem kvInvOn_commit_keep (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (hk : kvModel γk (L ++ [e]) = kvModel γk L)
    (hl : kvLeases γk (L ++ [e]) = kvLeases γk L) :
    ghostVar (GF := GF) γk.st (1 : Qp).half (kvStateOf (kvModel γk L) (kvLeases γk L)) ⊢
      ghostVar γk.st (1 : Qp).half
        (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) := by
  rw [hk, hl]

end lemmas

end EtcdGrove
end Perennial
