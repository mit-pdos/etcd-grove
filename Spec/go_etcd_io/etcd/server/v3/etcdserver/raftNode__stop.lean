/-
`(*raftNode).stop()` (raft.go): stops the loop and waits for `done`.
Lean-first (no Rocq counterpart); see `InvRaftNode.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (R2b-1/R2b-2, 2026-11-02; `notes/restart-plan.md`, "R2b: the stop") **`r.stop()` at
the server's stop** (R2c review F2, 2026-11-06: the one spec; until then `specStop`, beside a
`spec` without the claim and the image, which only the `run.spec` R2c-4 removed used): from any
goroutine, with the right to stop the transport (`E.ST`, which it sends on `stopped` to the loop's
`onStop`; D43 M5c), the apply side's half of the node's running token (`rnStopBag`) and its share of
the WAL with its token (`rnWalTokA`, for `onStop`'s `Close`), with the claim on the loop's stop escrow (`rnStopClaim`) and the
apply side's token at the committed log `A` handed to it (`rnApplyTok`, `run`'s once the scheduler
has run every job), giving back what the loop's `onStop` left: the node's id vacant (`node.Stop`'s
`nodeVacant`), its durable state `S` (`raftState`) and the WAL closed with records `σ` holding it
(`StorageHoldsHF`, R2b-1: the loop's `Save` moves the records to the entered state; the stop is at an
idle loop, where they hold the node's durable state), between the WAL's snapshot
record and its stored commit the log handed to the apply thread (R2b-1: every snapshot record is
of an index the apply thread was handed, and the loop saves a `Ready`'s hard state after handing
its committed entries, with no stop between).

(2026-11-03, R2b-3b: proved, `wp_proof`; until R2c's review F2, `wp_proofStop`.) The loop's `done` announces the escrow
(`rnDoneEsc`), which `onStop` fills; the server enters a batch after its WAL `Save` (R2b-3a), so
the records hold the durable state at every stop exit; `applyc` is synchronous, so the log the
loop handed is the apply side's `A` (review M2). The image's order is at the backend's consistent
index, which equals `|pre ++ A|` once every job ran and the backend's last commit saved the index:
R2b-3c's. (#102 item 6, 2026-12-22) At the mode `E.keep` the stop takes no claim on the WAL and gives back the vacancy
only: the durable state and the closed WAL's records stay in the durability invariant. -/
abbrev raftNode.stop.spec : Prop :=
  ∀ (E : RNEnv GF) (γ : RNNames GF) (r : Loc) (A : List EntryModel) (Own : w64 → IProp GF) (Cb : Nat → IProp GF) (Hn : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isRaftNode E γ r ∗
      E.ST ∗
      (letI := srvStor (GF := GF) γ.node; nodeRunning γ.nl γ.node.cl srvClusterN (1 : Qp).half) ∗
      rnWalTokA γ r (1 : Qp).half Own Cb Hn ∗ rnStopClaim γ ∗ rnApplyTok γ A ∗
      -- (G2 route (b), 2026-12-02) the stop's claim on the WAL, which it sends on `stopped` for `onStop`'s
      -- `Close` (`rnStopBag`): in process `run` keeps it from the loop's share (`rnWalTokL_keep`), in keep
      -- mode the member's stop request brings it; (#102 item 6, 2026-12-22) at `E.keep` there is none (`rnStopTok`)
      rnStopTok E.keep γ.wal.stop }}
    (App (Val (r @!! go.GoType.PointerType raftNode.ty @!! go!"stop")) (Val #()))
  {{ RET #(); -- (2026-12-28) what the transport's `Stop` gave back, and the apply side's share of the snapshot directory
      E.SB ∗ rnSnapShrOf γ.node γ.id ∗ (∃ x, nodeVacantA γ.node.cl γ.id x) ∗ bif E.keep then emp else
      iprop(∃ (S : RaftState) (σ : StorContents), raftState γ.node.cl γ.id S ∗ rnWalClosed γ r σ ∗
        ⌜StorageHoldsHF S σ ∧ (γ.pre ++ A).length ≤ σ.commit ∧
          -- (S1, r2db §4.1) the restart point's backend log at or below the stored commit (the
          -- loop's fact `commit0 ≤ p.Commit'` with the restart data's `|a0| ≤ commit0`)
          γ.a0.length ≤ σ.commit⌝ ∗
        -- (R3-37, 2026-11-29) the records' base within the handed log, or its `.snap.db` saved
        walBaseIn (γ.node.snapLoc γ.id) σ (γ.pre ++ A).length ∗
        -- (R2d, Q14 (a), DRAFT) the records' snapshot certificate (the restart's storage needs it)
        walSnapCert γ.node.cl σ ∗
        -- (S1, r2db §4.1) a committed log reaching the records' base, which the durable state's log
        -- agrees with (`DurAgrees`): for the restart's `wal.restartOk` (S2)
        (∃ l', isCommittedLogLb γ.node.cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝)) }}

end spec

end EtcdGrove
end Perennial
