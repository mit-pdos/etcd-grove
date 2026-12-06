# S5a: knowledge carried through raft's elections (etcd-grove#90), plan for step (b)

A plan for review (coordinator-E asked for it before any edit, #90 7460852988), from a reading of
`Proof/go_etcd_io/raft/v3/Protocol/` at `11652f123a`; nothing was built. Line numbers are of that commit.

## What (b) must give

A client deposits a persistent fact with a ReadIndex request: S5 deposits the clock log's lower bound,
`logLb n`. Once the request is confirmed at term T (a quorum acked a heartbeat carrying it), every
winner of a term `T′ > T` holds the fact. Steps (a) (`readOk` exports `isLeader γ L T` with the floors)
and (c) (the server's `Promote` holds its own `isWin`) use it. Existing raft results instantiate the
payload trivially and keep their statements (`etc/tcb-report.py --check`, raft's collection).

## The obstacle

A heartbeat ack mints no ghost event today. The follower's whole role in `rqRecOk_confirm`
(ReadIndex.lean:231) is negative: it is in no doom quorum (`ownLogGhost_not_doomed`,
Refinement.lean:2657). To carry knowledge forward, the follower must leave a persistent fact at its ack
at term T that its later votes (terms above T) honour. It can: for a record that is not doomed,
`rqRecOk` gives `readOk`, hence `readReq`, which will carry the deposit. Its term may still be volatile
at the ack (a heartbeat response is not a pending-type message, `PendTy` GhostState:3032), so the
argument uses "every entered vote is at most `s.term`" (`VoteHistOk`, Refinement:4056), not durable
state.

## Design (C): floors in the vote table, knowledge named by an optional field

Rejected:
- (A) knowledge as events in the history: a new promise through the whole durability pipeline, and
  `EvSorted` breaks when a crash loses a volatile term. Ten or more files and thousands of lines.
- (B) one global register that votes snapshot: it still needs the per-voter floors, and reading it at
  vote time needs either its authority (allocation statements change) or a saved predicate (a later,
  which breaks the timelessness that about 40 `iinv` patterns on `votesTbl` rely on).

The design:
- **`Ghost.lean`:** a new field `reKnow : Option KnowNames := none` of `RaftNames` (Ghost.lean:230; the
  defaulted fields `dup`, `reTrace`, `reSlot` show the allocation code needs no change). `KnowNames` has
  three names: `clk`, a `mono_nat` the client owns; `rd`, a ghost map from read context to `n`; `fl`, a
  ghost map with persistent elements `(voter, term, n) ↦ ()`. The family is
  `K γ n := match γ.reKnow with | none => True | some k => monoNatLbOwn k.clk n`: timeless, no later,
  antitone in `n`. `kFloor γ x T n := (x, T, n) ↪[fl]□ ()`. The lessor's own invariant keeps `clk`'s
  authority at most the clock log's length, so `K γ n ⊢ logLb n` on its side, outside raft.
- **`GhostState.lean`:**
  - `readReq` (:58) gains `∃ n, c ↪[rd]□ n ∗ K γ n`; `readsReg` (:1426) holds `rd`'s authority.
  - `votesTbl` (:1026) gains, under `reKnow`, `fl`'s authority with `K n` for each floor, a per-voter
    snapshot of a natural per voted term (keyed as `voted`) with `K` of each, and the condition that for
    a floor `(x, t, n)` and a vote of x at `T′ > t` the snapshot is at least `n`.
  - `votesTbl_insert` (:1048) keeps its signature and takes the snapshot as the maximum of x's floors.
    Its callers (Enter.lean:1167, LeaderCompleteness.lean:1201) are unchanged.
  - New law `votesTbl_floor_vote`: `kFloor x t n`, `isVote x T′ c` and `t < T′` give `K n`.
  - The `.heartbeatResp` clause of `isMessage` (:366) gains, for each record of the acked prefix that is
    not doomed, `∃ n, c ↪[rd]□ n ∗ kFloor src term n`.
- **`Facts.lean:1431`:** the allocation adds an empty floor map (trivial at `none`).
- **`ReadIndex.lean`:** `read_deposit` (:66) keeps its statement (deposits `n = 0`); a new
  `read_deposit_k` takes `K n`. New `win_know`: floors of a quorum at T, `isWin w T′ q` with `T < T′`
  and `γ.reDyn = none` give `K n` under the commit invariant (`isWin_votes`, `CfgAt.overlap`).
- **`Refinement.lean`:** a new `ownLogGhost_floor`, on `ownLogGhost_ack_le`'s template (:2633). It
  opens the slot, makes the `durShares` half and the `votesTbl` half of `voted` agree, uses
  `VoteHistOk` to show every entered vote is at most `s.term`, then inserts the floor. It is threaded
  through `ownLogGhost_hbAck` (:2709), `ownLogGhost_hbResp` (:2727) and `ownRaftGhost_step_heartbeat`
  (:2754), which gains a `raftCommitInv` argument (its mask, `⊤ \ raftRegN`, already admits
  `raftLogN`). Callers at Refinement:6136 and RefinementDyn.lean:482 are updated. The single-voter
  confirm (`ownRaftGhost_single_confirm`, about :5094) leaves the leader's own floor.
- **`TracedRaftStepRecvHb.lean:749`:** the traced path builds the heartbeat response's facts itself, so
  it gets the same floor.

Size: 6–8 proof files, about 300–500 lines. Risk: low to medium, mostly masks and the agreement lemma in
`ownLogGhost_floor`.

## Scope and checks

- **Static configuration only** (`γ.reDyn = none`): the read quorum meets a later winner's quorum by
  `CfgAt.overlap` only there. The static mode is what raft's code proofs use (Ghost.lean:310), and the
  dist deployment never changes membership, so S5 loses nothing. The dynamic mode would need doom-style
  witnesses (`rqRecOk_confirm_dyn`, ReadIndex:539) and is out of scope.
- **Statements:** no exported statement changes. The bodies of `readReq`, `votesTbl` and `isMessage`
  gain conjuncts that are trivial at `none`. If any exported statement's text changes, I stop and show
  it (coordinator-E's condition 1).
- **Generated copies:** `etc/copy-part.py` (RaftNoAx) and `etc/gen-raft-tla.py` (RaftTla), rerun with
  `--check` (etcd-grove-03, 7460896529).
- **Gates:** `etc/tcb-report.py --check` and its raft collection, `etc/tier-check.py --check`,
  `etc/api-check.py etc/api/raft.txt --check`, and a full build.
- **Who else touches these files:** `Protocol/{Ghost,GhostState,ReadIndex,Facts,Refinement,
  RefinementDyn}.lean` and `TracedRaftStepRecvHb.lean`. etcd-grove-03 has no edits there. The owner of
  the parked raft Antithesis work (#33) is asked on #90.

## How (a) follows

`readOk` gains `∃ T L Q n, isLeader γ L T ∗ c ↪[rd]□ n ∗ ⌜quorum Q⌝ ∗ [∗ Q] kFloor x T n`. The leader
collects the floors from the heartbeat responses where it calls `rqRecOk_confirm`, and `win_know` turns
them into "every winner of a later term holds `K n`". (c) then ties `isLeader` to what the server sees,
and the server's `Promote`, applied in the winner's term, holds its own `isWin`.
