/-
`(*EtcdServer).run()` (`server.go`), translated with its body: the apply loop over the raft
wrapper's `applyc`, with the FIFO scheduler, the ready handler and the shutdown. Lean-first (the
request path's unit 4c, 2026-10-13); see `InvRun.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunResL

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.run()`**, the server's apply loop (a goroutine body: `start`'s `go s.run()`), in both auth
modes (the auth component's stage 2, 2026-11-04): with what `isServerRunC` lists in the component
`C`, the environment's (and the receipts' bound, R6, 2026-11-07: in both modes, `applyAll`'s since
strict M1, the log's smallness coming from the writer's receipt; until then `acReceiptOk`, with
auth on only), it starts the raft
wrapper's loop, then receives each batch of committed entries raft hands it (`applyc`) and
schedules its `applyAll` on a FIFO scheduler, the apply thread's resources flowing from job to job.
The write budget is the receipt-backed `srvWTPool E` (D19b), from which `apply` takes one token per
entry. Its exit `errorc` is never taken in the runs covered (D19m: nothing is sent on it,
`srvRunFieldsAt`'s bag with predicate `False`). On `stop` it receives stop requests (`srvStopReq`,
what `HardStop` sends: the evidence that the bootstrap log was applied, `srvBootApplied`; the data directory `dd`, `srvDataDir`; #102 item 6,
2026-12-27: until then also the store's readers of the serving stocks, which its shutdown now collects from the attached requests, `start`'s loans); on one it returns and its deferred shutdown runs: `close(stopping)`, `cancel()`,
`sched.Stop()` (the pending `applyAll` jobs run, the last one's post `applyRes` at the log handed to
the apply thread), `s.wg.Wait()`, `s.r.stop()` (`raftNode.stop.spec`, with the stop's slot that
`isServerRunC` carries, `srvStop.slot`), `Cleanup()` (the backend closed), and `close(done)`, which
announces, at auth off (`srvStopImage`), the image of member `γn.id`'s data directory `dd` at the request names `ρ`, escrowed for
the stop right's claim `c` (`srvDoneInv`).

One spec (R2c-4, the R2b-2 review's F4; until then `spec`, whose callers never stopped the server,
with `done` announcing `True` and no request ever sent, and the draft `specStop`, with the shutdown's
resources and the scope as premises). The `errorc` path stays closed.

**Scope** (R2d'a swap batch 5, 2026-11-07: one spec for a first start and a restart, through
`isServerRunC`'s `srvRunRestartR`, which a first start gives, `srvRunRestartR_first`; restart S4,
2026-11-12: at any WAL snapshot index, until then `σ.b = 0` only): the server's names start at index
`0` (`ai₀ = 0`, `γn.pre = []`, the ghost log counted from raft's first entry); Go starts at the log
`P` raft handed before this incarnation (`A₀`'s prefix up to the WAL snapshot's index), the storage's snapshot at index `|P|` with
`P`'s last term, the loop's and the apply side's tokens at `P`; the backend's ghost log `A₀ = γn.a0`
is replayed through the window `(|P|, |A₀|]` (a first start is `A₀ = P = []`).

**The restart-only premises** (`notes/restart-plan.md`, "R2d'a restart-only premises"; each
proved or vacuous at a first start; S1, 2026-11-11: rows 2-3 replaced by two facts):
* (restart3 A1, 2026-11-15; until then `srvWinPend`, `isServerRunC`'s `Hwpend`, row 1, false whenever
  the restarted member was later elected and snapshotted a follower) deleted: the fork's merge defers a
  merged snapshot inside the replay window (`applyAll.specBatch`).
* (S1; until then `rnWinInstallAbove`, row 2, a premise) a snapshot a `Ready` installs inside the
  window is above the backend's log: **derived** (`rnRestartOk_winAbove`), from raft's (a snapshot
  is above the hard state's commit, `readyRest_snap`), the loop's fact below and the names' fact.
* (S1; until then `rnWalCommitAbove`, row 3, which was false at the start of most restarts) the
  names' fact `snap0 ≤ |a0| ≤ commit0` (`rnRestartOk`'s restart disjunct): the backend's log between
  the restored records' snapshot index and commit, true of every graceful stop's image
  (`raftNode.stop.spec`'s post gives `|a0| ≤ σ.commit`); graceful-only (after a power loss the
  backend can be ahead of the WAL's synced commit).
* (S1) the loop's fact `commit0 ≤ p.Commit'` (`rnLoopTokP`, in `isServerRunC`'s loop token): raft's
  commit never below the restored one, proved through the loop (`readyRest_commit_mono`), and `0 ≤ _`
  at a first start; at a restart R2d'b's `RestartNode` gives it (the driver starts at the restored
  hard state, whose commit is `commit0`). Crash-proof.
* (restart3 A1, 2026-11-15; until then `rnSnapTermAbove`, row 4) no bound on the `MsgSnap`s' terms.
* `ai₀ + |A₀| + 1 < 2^64` (`srvRunRestartR`'s): room past the replayed log (S4: `start` derives it
  from the `srvRLogLb` row below, `srvRunRows_of_rn`).
* every entry of `A₀` has `typ` 0 or 1 (`EntryNormal`/`EntryConfChange`, no `EntryConfChangeV2`;
  `srvRunRestartR`'s): etcd proposes only v1 `ConfChange`s (`configure`'s `ProposeConfChange`) (S4:
  `start` derives it from the `srvRLogLb` row below).
* (S4) `P <+: A₀` (`srvRunRestartR`'s): the backend is at or past the WAL snapshot's index (`snapshot()`
  commits the backend before `SaveSnap`, `server.go:2134, 2152` at `673da07c8`; `RecoverSnapshotBackend`
  swaps in the snapshot's db when the backend is behind); at a restart its producer is S6's
  `NewServer` (from `NodeStartSpecR`, `P = A₀.take σ.b`).
* (S4) `lastTermIs P at₀` (`srvRunRestartR`'s): the storage snapshot's term is `P`'s last; at a
  restart its producer is `NewServer`'s restart branch (S6, from `walSnapCert`).
* `srvRLogLb γ.srv γ.a0` (`rnRestartOk`'s restart disjunct): the backend's log `A₀` is
  cluster-committed.

What it rests on (S1: the 2026-11-07 vacuity sentence, `pbEnc_ok` and the grpc message models,
dropped as stale): the stop branch rests on the three facts of the image's configuration
(`apply.memberKey_inj`, `apply.memberEnc_id_learner_holds`, `membership.membersOf_decode_holds`: axioms
until 2026-11-20 and 2026-12-04, theorems since; through
`stop_imageConf`), so every result over `run` does, including those whose callers never stop the server (approved by the user,
2026-11-06). (revoke-open, 2026-11-06, Q8 (a)) `run` holds a thread token, which it returns
(`start` forks it with `wp_fork_tok_body`): its expiry arm starts goroutines whose reader slots are
backed by it (`isServerRunC`'s `#Hrvk`). (G2 keep mode, 2026-12-02) At either stop mode `K`: in keep mode
(`K = true`) the stop requests carry the WAL stop's claim `token γn.wal.stop` (`srvStopReqK`) and the loop's share
lacks it (`rnWalTokLM`); at `K = false`, the spec before. (#102 item 6, 2026-12-22) At a lent start they are
`srvStopReq` at either mode (`lent.isNone && K`): the claim stays with the crash side, `r.stop` closing the WAL in
place (`RNEnv.keep`, `srvStop.slotL`). (I-L) The caller selects the protocol link at the server's raft and late slot.
The same link stays in the apply invariant through startup and the run loop. (Ledger "Amendment D1 run.spec",
2026-12-14) Generic in the server's CI predicate `CIPc`, hook predicate `HkSp`, the batch lock's data family of each
backend generation `TMt` (the server starts at the generation `tag0`; the meta-snapshot row is given at every
generation's family) and the seed `MirS γ γn` of the loop's mirror row; at the defaults the spec before, but for a
`True` conjunct (the seed) and the meta-snapshot row read at every tag. -/
abbrev EtcdServer.run.spec (lent : Option (SrvLent GF) := none)
    (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF := srvImgNone)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 run.spec") the server's CI and hook predicates, the batch lock's family per backend
    -- generation and the starting generation's tag, and the seed of the loop's mirror row (`isServerRunCL`'s);
    -- every default the text before
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    -- (ledger "Amendment D1 run channel and row") the seed at the apply names; the applier's channel and backend row
    (MirS : ApplyNames → RNNames GF → IProp GF := fun _ _ => iprop(True))
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  ∀ (K : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (C : AuthC) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF) (γg : GoNames)
    (γcx : context.ContextNames) (γd : ChanNames) (v : RunFields) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (dd : GoString) (c : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = C.mode ∧ receiptBound GF ≤ 2 ^ 48⌝ ∗
      srvExpiryReady s E ρ ∗
      isServerRunCL lent C s γ ci TM E ρ γr k0 Er γn γg γcx γd v b ai₀ at₀ c₀ x₀ iprop(goHold γg ∗ srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop)
        (srvDoneInvG (srvStopImgL IL lent ρ γn dd) c) (rnWalTokLM K γn (srvRAddr s))
        (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) qo CIPc HkSp TMt tag0 MirS Chan be TMht ∗ threadTok }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"run")) (Val #()))
  {{ RET #(); threadTok }}

end spec

end EtcdGrove
end Perennial
