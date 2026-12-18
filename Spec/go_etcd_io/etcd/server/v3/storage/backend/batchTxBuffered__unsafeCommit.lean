/-
`batchTxBuffered.unsafeCommit` (`batch_tx.go`). `t.unsafeCommit(stop)` under the batch lock and `readTx.mu` (held whole): the pre-commit hook (with the hooks' resource `Pk`), the interval ended (its read transaction rolled back by a goroutine once its readers are done, the shared read transaction reset), the batch transaction committed (`batchTx.commit`), and a new interval begun unless stopping. The lock's state becomes free (every put written back before: `p0 = pend`; the write buffer empty off the hook's buckets), paid by `payIn`; out of a window the new physical view (the writer's contents) is thin of the old (a deleting session's commit; `viewSame` is the exact instance), and in an `Unlock`'s window (`win`) the clients' view moves to a logical view `L'` the new physical view is thin of and the caller's wand is applied there, before the commit point ((W-real), 2026-12-05: `W ∗ Qw` comes back, not the view; a put session's `relog`; question 2, 2026-10-29, review round 11's R11-1; until then the physical view unchanged out of a window and the new physical view in one). The caller's request `X ⇒ Y` (`commitReq`; D22 the stored-index window, 2026-10-23) is served by the hook.
Lean-first (no Rocq counterpart); see `InvBatch.lean` and `InvBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClaimedLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.KeepOpen

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `t.unsafeCommit(stop)` under the batch lock and `readTx.mu` (held whole): the pre-commit hook (with the hooks' resource `Pk`), the interval ended (its read transaction rolled back by a goroutine once its readers are done, the shared read transaction reset), the batch transaction committed (`batchTx.commit`), and a new interval begun unless stopping. The lock's state becomes free (every put written back before: `p0 = pend`; the write buffer empty off the hook's buckets), paid by `payIn`; out of a window the new physical view (the writer's contents) is thin of the old (a deleting session's commit; `viewSame` is the exact instance), and in an `Unlock`'s window (`win`) the clients' view moves to a logical view `L'` the new physical view is thin of and the caller's wand is applied there, before the commit point ((W-real), 2026-12-05: `W ∗ Qw` comes back, not the view; a put session's `relog`; question 2, 2026-10-29, review round 11's R11-1; until then the physical view unchanged out of a window and the new physical view in one). The caller's request `X ⇒ Y` (`commitReq`; D22 the stored-index window, 2026-10-23) is served by the hook. In a window, the new logical view keeps the safe-range deleted entries'
agreement (`dlsOk`; the user's decision, 2026-11-04, probe M2). (A1.5 of `auth-schema-srv`, 2026-11-17) In a claimed session's `Unlock` (mode `c = true`, its claimed
writes `st.cw` among the buckets `Sc`), the commit moves the claimed buckets' readers' contents to the
writer's through the client's accessor (`rbAcc`, its resource `Rr` back); a caller in the client-facing
mode passes `[]` and the trivial accessor (`rbAcc_nil`). -/
/- (d6 (3b), 2026-12-07: the request relational, `commitReqD`, its post at the data `D` the commit commits,
which, unless stopping, is synced: `bSynced`; until then `commitReq γ P Pk b X Y` and the post `Y`.)
(#92 landing 2a) A stop at `m ≠ 0` is a keep-open stop (`defragNonBlocking`'s, paid with a write-back token, `payIn`;
no claimed bucket, `Sc = []`): committed as an ordinary commit, nothing begun, `readTx.mu`'s resource and the lock's free
state left to the resume (`kpOut`). -/
abbrev backend.batchTxBuffered.unsafeCommit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t rt : Loc) (st : BSess) (win stop : Bool) (m u : Nat)
    (X : IProp GF) (Y : Data → IProp GF) (L' : VData) (c : Bool) (Sc : List GoString) (Rr : IProp GF) (E : CoPset)
    (n : Nat) (Qw : IProp GF),
  ↑rbClaimN ⊆ E → (stop = true → m ≠ 0 → Sc = []) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ batchLockedW γ P b st win c ∗ Pk ∗ Pr (rbData P st.S) ∗ rtRes γ P rt 1 ∗
      ⌜sint.Z st.pend + P.hookMax < 2 ^ 58 ∧ st.cnt.p0 = sint.nat st.pend ∧ (∀ nm i, P.BT.lookup nm = some i → P.HB nm = false → bkOf st.W.bks i = []) ∧
        (∀ n, P.RB n = true → st.tk n = .idle ∨ st.tk n = .del)⌝ ∗
      (if win then thinV γ (sData P st.S) L' else thinV γ (sData P st.S) (vData P (st.C, st.R))) ∗
      ⌜win = true → st.win = true ∧ dlsOk P st L'⌝ ∗ ⌜st.cnt.hw = false⌝ ∗
      payIn γ st stop m u ∗ X ∗ commitReqD γ P Pk Pkh Sv b X Y Pr Hk ∗
      ⌜Sc.Nodup ∧ (c = false ∨ ∀ n, st.cw n = true → n ∈ Sc)⌝ ∗ Rr ∗
      rbAcc γ Sc (fun n _ v => v = bktOf st.S n) Rr E ∗
      -- (backend-snapshot B2) the commit point arms the snapshots' registrations: a lower bound of the
      -- commit counter, and the client's batch-lock resource `W` (lent; at a stop too since K-17: the stop's commit point needs its certificate), in a window
      -- as the `Unlock` caller's wand from the clients' half at `L'`: ((W-real), 2026-12-05, d6 §13.3) applied for real
      -- under `readTx.Lock()` once the shared read transaction is reset, so `W ∗ Qw` comes back
      cntLb γ n ∗ (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"unsafeCommit")) (Val #stop))
  {{ RET #(); (∃ D : Data, Y D ∗ (⌜stop = true⌝ ∨ bSynced γ D)) ∗ Rr ∗
      (if stop then (if m = 0 then rtRes γ P rt 1 else iprop(True)) else rtRes γ P rt 1) ∗ Pk ∗ Pr (rbData P st.S) ∗ payOut γ stop m ∗
      (if stop then (if m = 0 then iprop(sync.ownMutex γ.mu (muOf t) ∗ pendOf t ↦ W64 0 ∗ bStopped γ ∗ (∃ tg, bModeTag γ tg ∗ bDBOutGM γ P tg) ∗
         -- (2026-11-06, `notes/begin-tok-plan.md`) the rollback goroutine's fork token: no new
         -- read transaction takes it at the stop
         threadTok)
         -- (#92 landing 2a) the keep-open stop: the resume (`kpOut`), `readTx.mu`'s resource with it
         else kpOut γ P b t rt st (fun _ => iprop(True)))
       else iprop(∃ (st' : BSess) (db : Loc), sync.ownMutex γ.mu (muOf t) ∗ batchPhys γ P b t db st' ∗
         batchGhostAt γ P st' true ∗
         ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
           rbData P st'.S = rbData P st.S⌝)) ∗
      (if stop then (if win then iprop(W ∗ Qw) else W) else iprop(cntLb γ (n + 1) ∗
        (if win then iprop(W ∗ Qw) else W))) }}

end spec

end EtcdGrove
end Perennial
