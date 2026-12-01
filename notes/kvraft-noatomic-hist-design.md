# #66 T3: `durPers`' history bound for the sequential driver (design for review, helper zp3-t3-d, 2026-12-01)

Branch `kvraft-noatomic-t3-d/2026-12-01` (off `7a9c139629`, the sequential driver in Go). Design only: no Lean was
changed or built for this note. Inputs: `notes/kvraft-noatomic-packet.md` (S0, T1, T2, T2 stage 3, T3, T3b, T3a),
helper c's `Protocol/EnterCutDrop.lean` (branch `kvraft-noatomic-t3-c/2026-12-01` @ `e027578754`), `Protocol/Ghost.lean`
(`okL`, `hist`), `Protocol/GhostState.lean` (`bnd`, `bndD`, `klOkD`, `durPers`, `voteJust`, `campDyn`, `ackOk`, `winTbl`),
`Protocol/LeaderCompleteness.lean` (`lc_core`), `Protocol/Enter.lean` (`raft_restart`), `Protocol/Facts.lean`.

## 0. Verdict

1. **The candidate as stated (a known-elected term `K ≥ S.term`, `hist`'s bound `K + 1`) cannot be proved**, and no
   term-valued bound can be: a node restarted at its durable term `t_s` may vote at any `T' ∈ (t_s, K]`, and that vote's
   history must be at the vote's own bound `vbnd T' d ≤ T' + 1 ≤ K`, which excludes `K`'s leader. Leader Completeness
   (`lc_core`, an induction on terms over one snapshot of the ghost state) cannot use a leader above the vote's term,
   and section 2 gives a configuration of persistent facts, every one locally justified under the relaxed bound, in
   which Leader Completeness is false. Raft itself is safe in G3, but only by an argument over the **order of
   elections in time**, which no term bound records.
2. **G3 also breaks two other `durPers` clauses**, both independent of the history bound: `ackAgree` for an
   acknowledgement of the lag state's own term above the cut log (G4), and, for a snapshot the durable log already holds,
   the commit certificate at a term not above the state's (G5). Helper c's laws avoid both only because their drop
   witness is bounded by the lag state's term. That bound is exactly what fails in G3.
3. **A sound form of option (c) exists** (design **R**, section 3): the history bound becomes a value of a
   *registration clock*, which counts the wins entered in the winners table, in place of a term. A history may name any
   leader whose win was registered before the node's clock, of any term. Leader Completeness is then re-proved by
   induction on (commit term, registration rank, configuration index). G4 needs a new disjunct of `ackOk` (the
   acknowledgement was dropped, with a higher leader's divergence), discharged at the heartbeat through `lc_core`. G5
   needs the commit certificate's term bound moved to the clock too. That is a re-foundation of the core argument, about
   12–16 helper sessions.
4. **A cheap sound alternative exists, but it changes the decided driver** (design **D**, section 4): a `Ready` that
   *changes the term* writes its hard state first (#67's term-first order, which T1's `readyEnterAt_crashTV` already
   covers for any `Ready`). `K` and `V` `Ready`s stay sequential. Every crash state then has a term at least the drop
   witness's leader's, and helper c's two laws plus one new term/vote-point variant cover G3. Leader Completeness, `hist`
   and `durPers` stay unchanged. About 4–5 helper sessions. It departs from etcd's WAL order (entries, then the hard
   state), which reaches G3 states, so the server's WAL replay would later need R anyway.

Recommendation (the decision is Upamanyu's, since it touches coordinator-E's 7304953314): **D for T3**, to land #66, and
**R as its own tier**, to be done when the etcd server's WAL replay (torn `Save`s) is verified, which needs the same
re-foundation. If the driver must stay sequential for `T` `Ready`s now, R is the only sound route I found, and its
riskiest step (the `lc_core` re-proof) should be prototyped first (section 8).

## 1. The obligation, precisely

G3 (packet, "T3"): node `N` holds `(o, t_s)` and above durably (`D0`, term `t_s`), and has entered an acknowledgement
`(t_s, i)` with `i ≥ o`. It accepts leader `t_u`'s `MsgApp`, which conflicts at `o`, then leader `t_n > t_u`'s, which
restores `(o, t_s), …`. A `T` `Ready` of term `t_n` follows, whose first entry `D0` holds. The sequential driver's
images before the hard state truncate `D0`'s log at the batch's first index and append. A crash after entry image
`k ≤ j` (where `j` is the length of the matching prefix) leaves the **lag state**: `D0`'s log up to `o + k - 1`, term
`t_s` (no raise: the cut log's last term is at most `t_s`), `D0`'s vote, `D0`'s entered maps `E0`, and commit
`≤ D0.commit`. For `k > j` the term is raised to the cut log's last term `τ`, which may still be below `t_u`. The only
divergence below `i` in the ghost state is `t_u`'s log against `D0`'s at some `q ≤ o` (helper c's `dropW`).

`durPers γ id S E0` at that state needs, among others (`GhostState.lean:3284`):

- (H) `[∗map] k ∈ E0.acks, hist γ (fp ++ S.ents) k.1 k.2 (bndD S kd)`, where `bndD S kd ≤ S.term + 1`. For `(t_s, i)`
  at positions `j ∈ [o + k, i]` the cut log has nothing, so `hist` needs two `okL` logs diverging at or below `j`. The
  only pair is `t_u`'s log against `D0`'s history log at `q`, and `okL` admits leaders `t'' < B` only. With `t_u ≥ t_s + 1
  ≥ B` that fails (helper c's counterexample).
- (A) `[∗map] k ∈ E0.acks, ∀ (_ : k.1 = S.term ∧ S.commit < k.2), ackAgree γ S.base S.ents k.1 k.2`. With `S.term = t_s`
  (case `k ≤ j`), `(t_s, i)` is above the commit and `i > ` the cut log's last index, so `ackAgree`'s first conjunct
  `i ≤ plogLastIndexZ S.base S.ents` is false, **for every bound**. Helper c's `cut_ack_drop` refutes it only when the
  witness is `S.term`'s own leader (`L' = S0.term`), which is not G3's case. This is **G4**.
- (C) `commitIn γ (fp ++ S.ents) S.commit S.term`. In the snapshot form of G3 (step 2 is a `MsgSnap` at `(idx, t)` that `D0`
  holds), the cut state's base is `idx`, so `S.commit ≥ idx > D0.commit` (raft restores only above its commit). `idx` is
  committed only by a commit fact of a term `≥ t_u > t_s`: a commit at a term `< t_u` would put `D0`'s entry at `o ≤ idx`
  into `t_u`'s log, by Leader Completeness. So no certificate at a term `≤ S.term` exists. This is **G5** (helper c's
  `snapCert` premise, which therefore never holds in G3).

## 2. Why a term-valued bound fails (item 1 of the brief)

**The vote.** Suppose `durPers` at the lag state carried `hist` at `K + 1` with `K = t_u` (a known-elected term). After
the restart the volatile bound is the durable one (`raft_restart`: `bnd (restartP S b c) kd = bndD S kd`,
`Enter.lean:1938`), and the node is a follower of `t_s`. A vote at `T' ∈ (t_s, K]` records `voteEv γ N T' d Fv` with
`hist … (vbnd T' d)`, `vbnd T' d ≤ T' + 1 ≤ K < K + 1` (`StepGhost.lean`, `vbnd_bnd`). `hist_mono` only raises a bound,
so the vote has no history to record. Raft lets this vote happen (`openStorage` and `newRaft` restart at `t_s`).
Admitting it would mean `voteEv`'s history at a bound above `vbnd T' d`, and then `lc_agree` (`LeaderCompleteness.lean:104`)
meets an `okL` leader `t'' ≥ T'`, for which the induction hypothesis `LcIH γ T'` (terms `< T'`) says nothing.

**The configuration (ghost-level counterexample to provability).** Five nodes `A B C N X`. (1) Term 5: leader `A`,
entries `(o..i, 5)`, acknowledged by `A, N, X`: the commit fact `cq 5 i F` with quorum `{A, N, X}`. (2) Term 6: leader
`C`, winning quorum `{C, N, B}`, campaign log without `(o, 5)` (it is up to date against `N`'s cut log and `B`'s). `N`'s
vote's history of `(5, i)` is justified, under the relaxed bound, by leader 7's divergence at `o`. (3) Term 7: leader
`B`, quorum `{B, C, X}`. `X` acknowledged `(5, i)` before voting, and `B`'s campaign log ends in a 6-entry (last term
`6 > 5`, so up to date against `X`'s log). `B` writes `(o, 7)`, which `N` accepts, and later a leader of 9 restores `(o, 5)`
at `N`: the G3 drop. Every fact is persistent and locally justified: votes with histories, wins with quorums,
campaign records, and the commit quorum's acknowledgements. Leader Completeness is false (`C` lacks `(5, i)`). In
`lc_core`, LC(7) for `cq 5 i F` goes through the pivot `X` and the campaign's last term 6 (`lc_adj_gen`'s `Hgt` branch,
the induction hypothesis at 6). LC(6) goes through the pivot `N`, whose evidence is leader 7. The relaxed invariants
admit this cycle, so they cannot imply `lc_core`, and `commit_extend` (which registers a commit through `lc_core`) could not
be proved. In time the configuration is impossible: `N`'s vote at 6 comes after its drop, which follows 7's win, which
follows 7's campaign, which follows 6's entries, which follow 6's win, which counted `N`'s vote.

**Why raft is safe (the argument R formalizes).** Claim: for every commit fact `(t, n, F)` and every leader `L` of a
term `T > t`, every log reaching `L`'s campaign log's last entry has `F` at `n`. The proof is by induction on (`t`, the
time `L`'s win is registered). The pivot `v ∈ Q ∩ V_L` acknowledged `(t, ≥ n)` before voting (term order). Between the
two, its log changed by (a) overwrites by leaders whose wins preceded the vote, which contain `F[..n]` by the
induction hypothesis, (b) crash-drops in the G3 form, each needing a leader `t_u` (win before the vote) with an entry at
`q ≤ n` different from `D0`'s, where `D0[q] = F[q]` (the acknowledgement agreed with `t`'s leader). That contradicts the
induction hypothesis at `t_u`, so the drop did not reach `n`. And (c) committed snapshots. The campaign's last term's
leader won before the campaign. A committed log of an earlier term `t'' < t` named by the history is handled by the
induction on `t`. Every edge goes to an earlier registration or a smaller commit term, so the cycle above is excluded.
Real raft (and etcd's WAL, which reaches G3) is safe.

## 3. Design R: the registration clock (option (c), sound form)

### R1. The clock and ranks (`Protocol/Ghost.lean`, `GhostState.lean`)

    -- RaftNames gains two names (allocated by ownRaftGhost_alloc / the cluster allocations):
    --   reClk : GName   (a mono-nat authority, in winTbl)
    --   reRank : GName  (a ghost map term ↦ Nat, persistent fragments)
    def clkLb (γ : RaftNames) (m : Nat) : IProp GF := monoNatLb γ.reClk m          -- the clock was ≥ m
    def winRank (γ : RaftNames) (T : w64) (r : Nat) : IProp GF :=
      iprop(T ↪[γ.reRank]□ r ∗ clkLb γ (r + 1))                                     -- T's win was the r-th

    def winTbl (γ : RaftNames) : IProp GF :=
      iprop(∃ (W : GMap w64 WinRec) (n : Nat) (R : GMap w64 Nat),
        ghostMapAuth γ.reTbl 1 W ∗ monoNatAuth γ.reClk 1 n ∗ ghostMapAuth γ.reRank 1 R ∗
        ⌜dom R = dom W ∧ ∀ T r, R !! T = some r → r < n⌝ ∗
        [∗map] T ↦ w ∈ W, isWinCore γ w.1.1 T w.1.2 w.2 ∗ T ↪[γ.reTbl]□ w ∗
          ∃ r, ⌜R !! T = some r⌝ ∗ winOrd γ w.1.1 T w.2 r)

    def isWin (γ : RaftNames) (id term : w64) (q : GSet w64) : IProp GF :=
      iprop(∃ c r, isWinCore γ id term c q ∗ term ↪[γ.reTbl]□ (((id, c), q) : WinRec) ∗
        winRank γ term r ∗ winOrd γ id term q r)

`winOrd γ id T q r` (persistent, established by `win_register` from the authorities at registration, when the clock is
`r`) records what the new Leader Completeness needs:

    def winOrd (γ : RaftNames) (id T : w64) (q : GSet w64) (r : Nat) : IProp GF :=
      iprop(
        -- every counted vote was cast at a clock ≤ r
        ([∗map] v ↦ _u ∈ toMap q, ∃ k m F, isVlog γ v k T m F ∗ ⌜m ≤ r⌝) ∗
        -- the campaign log's entries' leaders won before
        (∃ F0 k, isCampK γ id T F0 k ∗
          □ ∀ (j : Nat) (x : EntryM), ⌜F0[j]? = some x ∧ γ.reBoot.length ≤ j⌝ -∗
            ∃ r', winRank γ x.Term' r' ∗ ⌜r' < r⌝) ∗
        -- the campaign's commit certificate's leader won before (R7)
        dynOn γ (∃ F0 k tm, isCampK γ id T F0 k ∗ commitIn γ F0 k tm ∗
          (⌜uint.Z tm = 0⌝ ∨ ∃ r', winRank γ tm r' ∗ ⌜r' < r⌝)))

The registration (`winTbl_insert`, `win_register`) assigns `r := n` and bumps the clock to `n + 1`. Each conjunct follows
from facts in hand at that moment: a vote's `clkLb m` against the authority `n`, and an entry's or a certificate's leader's
`winRank r'` (its `clkLb (r'+1)`) against `n`. Election safety (`win_fresh`) keeps one table entry, hence one rank, per
term.

### R2. `okL` (`Protocol/Ghost.lean:3602`): the bound is a clock value

    def okL (γ : RaftNames) (t : w64) (B : Int) (j : w64) (X : List EntryM) : IProp GF :=
      iprop((∃ (t'' : w64) (r : Nat), ⌜uint.Z t ≤ uint.Z t'' ∧ (r : Int) < B⌝ ∗
              winRank γ t'' r ∗ leadFull γ t'' X) ∨
        (∃ t'' n'' : w64, ⌜uint.Z t'' < uint.Z t ∧ uint.Z j ≤ uint.Z n''⌝ ∗ cq γ t'' n'' X) ∨
        ⌜uint.Z j ≤ γ.reBoot.length ∧ X = γ.reBoot⌝)

`hist` is unchanged textually, and so are its generic lemmas (`hist_mono`, `okL_mono`, `okL_le`, `hist_keep`,
`hist_of_agree`, helper c's `hist_drop`), since `B` stays an `Int` upper bound. There is **no upper bound on `t''`**: a
divergence may come from a leader above the node's term, provided its win was registered before the node's clock.
Every producer of the leader disjunct (`hist_of_commit`, `hist_replace` in `StepGhost.lean`, the cut laws) proves
`r < B` in place of `t'' < B`: it holds `leadFull γ t'' X`, hence `isLeader`, hence `winRank γ t'' r` with `clkLb (r+1)`,
and it raises its clock bound to `max B (r + 1)` (R3), which is free.

### R3. The bound values

| place | today | with R |
|---|---|---|
| volatile (`histsOk`, `ownLogGhost`) | `bnd s kl` (`s.term`, `+1` with a known leader) | `m`, a new existential of `ownLogGhost` with `"#Hclk" ∷ clkLb γ m`; a step that names a leader raises `m` |
| a vote (`isVlog`, `vlogsOk`, `voteEv`, `Aev.vote`) | `vbnd T d` | the voter's `m` at the vote: `Aev.vote (T : w64) (m : Nat) (F : List EntryM)`, `isVlog γ v k T m F`, and `voteJust` gains `clkLb γ m` |
| durable (`durPers`) | `bndD S kd`, `kd : Option w64`, `klOkD` | `kd : Nat`, `bndD S kd := kd`, `klOkD γ id S kd := clkLb γ kd` (names kept, so `durPers`' destructuring patterns are unchanged) |
| restart (`restartP`) | volatile `kl := kd` | volatile `m := kd` |

`kl`/`klOk` stay for their other uses (the role clause), but no longer feed a bound. The `d` of a vote and `voteJust`'s
`if d then …` become dead (R5 does not need them) and can be deleted in a cleanup.

### R4. `ackOk` (G4, `GhostState.lean:643`) and the heartbeat

    def ackDrop (γ : RaftNames) (b : entryID) (es : List EntryM) (t i : w64) : IProp GF :=
      iprop(∃ (q x L' : w64) (Xt X : List EntryM),
        ⌜0 < uint.Z q ∧ uint.Z q ≤ uint.Z i ∧ uint.Z q ≤ plogLastIndexZ b es + 1 ∧
          uint.Z t < uint.Z L' ∧ plogTermAt base0 Xt q = some x ∧
          (plogTermAt base0 X q).isSome ∧ plogTermAt base0 X q ≠ some x ∧
          ∀ j : w64, uint.Z b.index' ≤ uint.Z j → uint.Z j < uint.Z q →
            plogTermAt b es j = plogTermAt base0 Xt j⌝ ∗
        leadFull γ t Xt ∗ leadFull γ L' X)
    def ackOk γ s k := ∀ (_ : k.1 = s.term ∧ uint.Z s.commit < uint.Z k.2),
      ackAgree γ s.base s.log k.1 k.2 ∨ ackDrop γ s.base s.log k.1 k.2
    -- durPers' acks clause: the same disjunction.

This says the acknowledgement's log was dropped at `q`, below which the log is `t`'s leader's, and a leader of a higher
term disagrees with `t`'s leader at `q`. The only consumer that reads past the log's end is `heartbeat_commit_le_last`
(`Facts.lean:68`). Its message already carries `commitIn γ Fl m.commit m.term` (`GhostState.lean:324`). If
`m.commit ≥ q`, the commit fact behind it (a term `≤ t < L'`, agreeing with `t`'s leader at `m.commit`, hence at `q` by
log matching) is in `L'`'s log by `lc_core` (`votesTbl` from `raftCommitInv`; the lemma's mask gains `raftLogN`). That
contradicts `X[q] ≠ x`, so `m.commit < q ≤ last + 1`. Producers: the cut law (from the drop witness) and the restart
(from `durPers`). Maintenance: a same-term append or snapshot from `t`'s leader keeps the "below `q`" clause (its entries
are `Xt`'s). A new term drops the obligation.

### R5. Leader Completeness by (commit term, rank, configuration index)

`lc_core`'s **statement is kept** (its clients `commit_extend`, `cq_agree`, `win_fresh`, `ReadIndex`, `SnapMint`, `CommitCamp`,
`Traced*`/`TraceSim*` are untouched). Its proof becomes a well-founded induction on the triple `(t, r_L, a)`: commit term,
registration rank of the leader `L`, and the commit fact's configuration index. The edges:

| edge (where) | target | why smaller |
|---|---|---|
| `okL` leader `t'' ≥ t` in the pivot's vote history (`lc_agree`) | LC(`t''`, same commit) | `r'' < m_v ≤ r_L` (R2, `winOrd`'s votes); `t'' = t`: `leadFull_agree` |
| `okL` commit fact `t'' < t` (`lc_agree`) | LC(`t`'s leader, commit `t''`) | commit term `t'' < t` |
| campaign log's last term `tc` (`lc_adj_gen`, `Hgt`) | LC(`tc`, same commit) | `winOrd`'s campaign entries: `r_c < r_L` |
| campaign certificate `tk` (`lc_far_newer` via `cq_agree_ih`) | `tk > t`: LC(`tk`, commit `t`); `tk < t`: LC(`t`'s leader, commit `tk`) | `winOrd`'s certificate rank; commit term |
| witness of `F`'s conf entry (`lc_far_older`, `WitOk` bound `t + 1`) | `lc_adj`(`L`, commit `tw ≤ t`) | `tw < t`, or `tw = t` and `a' ≤ k < a` |
| a vote naming `T`'s own leader (today's `d` branch, `lc_agree_T1`, `HdB`) | none | `r_ldr < m_v ≤ r_L` contradicts uniqueness of `T`'s entry (`isWin_tbl_agree`) |

`win_fresh`'s "existing winner's `lc_core`" (repair 2) applies to a winner already in the table, whose rank is smaller.
The rank form of the induction hypothesis replaces `LcIH`. `lc_agree_T1` and the `d` branch of `lc_adj_gen` are
deleted.

### R6. The cut laws

Helper c's `durPers_dropLag_core` generalizes. The witness's leader `L'` needs only `S0.term ≤ L'` (any registered
leader). The new bound is `max kd0 (r' + 1)` (from `winRank`), which replaces the `Tk`/`kdH` case analysis
(`EnterCutDrop.lean:390-471`). The acks of the cut term above the cut take `ackDrop` (R4) when `L' ≠ S0.term`, and
`cut_ack_drop` otherwise. `dropW` loses its `T`:

    def dropW (γ : RaftNames) (D0 : RaftState) (p : w64) : IProp GF :=
      iprop(∃ f : entryID, ⌜uint.Z f.index' ≤ uint.Z p ∧ DNew D0 f⌝ ∗
        ((∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
            ⌜uint.Z D0.term ≤ uint.Z L' ∧ plogTermAt base0 X f.index' = some f.term'⌝) ∨
          ⌜plogTermAt base0 γ.reBoot f.index' = some f.term'⌝))

This is `witE γ id D0 f false` with its extra conjuncts forgotten (`witE_dropW`, one line), so the `RawNode` needs no
message at the truncation (section 7).

### R7. The commit certificate's term (G5, snapshots only)

`durPers`' `commitIn γ (fp ++ S.ents) S.commit S.term`, `ownLogGhost`'s `commitIn … s.commit s.term` and `campDyn`'s
`uint.Z tm < uint.Z T` (`GhostState.lean:141`, read by `lc_far_newer` and `CommitCamp.lean:39`) become
`∃ tm, commitIn … tm ∗ (⌜uint.Z tm ≤ uint.Z S.term⌝ ∨ ∃ r, winRank γ tm r ∗ ⌜(r : Int) < kd⌝)` (the clock again).
`campDyn`'s bound is replaced by `winOrd`'s certificate conjunct. **Least certain part of R**: `commitIn`'s `witsB … (tm + 1)`
(the configuration witnesses, `Ghost.lean:3338`) grows with `tm`. I have not checked every reader of a `commitIn`'s term
bound in the reconfiguration rules. Without R7, R covers every G3 crash point except a `T` `Ready` whose snapshot `D0`
holds.

### Item 3: the restart and Leader Completeness still go through

- **Restart** (`raft_restart`): the volatile clock is the durable one (`m := kd`, `clkLb` persistent), as today
  `bnd (restartP S b c) kd = bndD S kd`. The acks clause gives `acksOk` with the R4 disjunct. `commitIn` (R7) moves to the
  volatile half as is. A vote at any `T' > t_s` records `m_v ≥ kd > r_u`, so its history may name `t_u`'s log. The
  `winOrd` at a later registration records `m_v ≤ r_{T'}`, so in `lc_core` the pivot `N`'s evidence `t_u` has a smaller
  rank: the cycle of section 2 is excluded by `r_u < m_v ≤ r_6 < r_7 = r_u`.
- **Commit facts** (`commitIn`, `isCommitted`): unchanged but for R7. `commit_extend` calls `lc_core`, whose statement is
  unchanged. `isCommitted_agree` is untouched.
- **`LeaderCompleteness.lean`'s use of `hist`**: only through `tbl_voter` (the pivot's vote-time history at `m_v`) and
  `lc_agree`. Both are covered by the table in R5.

## 4. Design D: term-first for a `Ready` that changes the term (decision change)

**Go** (`examples/raft/kvraft/split.go`): a `Ready` whose hard state's term differs from the image's writes first
the image with the `Ready`'s term and vote and the image's commit, then its snapshot and entries as now (each image with
that hard state), then the final hard state (the commit). `K` and `V` `Ready`s are unchanged (sequential). The check is a
term comparison, not a log check.

**Coverage.** A `T` `Ready`'s crash points are term/vote points (`tv = true`): T1's `CrashOkTV`/`readyEnterAt_crashTV`
(any `Ready`, S0's crash-only design: the client's record stays at the last `tv = false` point and enters the batch at
the write that completes the entries, `readyEnterAt_live`). The cut state's term is `t_n ≥ L'` for every drop witness
(`L' ≤` the node's term `= t_n`), so the existing term bound suffices:

- `durPersR_cutTVDrop` (new, `EnterCutDrop.lean`): helper c's core with `Tk := t_n`, `Vk :=` the `Ready`'s vote, wrapped in
  T1's `durPersR` (the pending vote, minted at the vacancy). `L' = t_n` takes `kd := some ldr`, where `klOkD`'s
  `vote = 0 → id ∉ q` follows from `durShares_vote`, as in helper c's proof (lines 412-427). There is no acknowledgement
  of `t_n` (the acks are `≤ D0.term < t_n`), so G4 does not arise. The snapshot's certificate is the sender's, of a term
  `≤ t_n`, so G5 does not arise. Leader Completeness, `okL`, `hist`, `durPers` and `ackOk` are unchanged.
- `CrashOkTV`'s `CutOk` becomes `CutOk ∨ DropOk` (with the hand-out's `dropW … T`, T bounded by the node's term).
- `V` `Ready`s: helper c's `durPers_cutLagDrop` at the lag term `= D0.term` (`L' ≤` node term `= D0.term`). `K`
  `Ready`s: helper c's `durPers_cutDrop`. Both are proved.

**Cost of the decision**: kvraft no longer writes etcd's order for term changes; it writes S0/#67's. etcd's WAL (`Save`:
entries, then the state record) reaches G3, so the server's torn-`Save` tier would need R.

## 5. The touched set (item 2)

Sizes are rough, from `grep` counts on this branch (main tree; `RaftTla/` and `RaftNoAx/` copies regenerate with
`etc/gen-raft-tla.py` and `etc/copy-part.py`).

**Common to R and D** (the T3b plan, packet "T3b"):
- `InvRawnodeReady.lean` (hand-out: `rawDrop`, `DropOk`'s bounds), the `RawNode`'s invariant (`rawDrop` maintenance), and
  the truncation and restore rows: `raft.Step`'s post through `RawNode.Step` hands out the new log's `cutWitV` (already in
  `durWit`) plus `findConflict`/`maybeAppend` facts: ~300–500 lines, the largest common part.
- `InvNodeChan.lean` (`readyCut`), `InvApi.lean` (`readyEnterAtI` with `rawDrop`), `InvNode.lean`, `NodeApiVocab.lean`
  (`CutOkAt`/`CutOkLag`/`CrashOkTV` with `DropOk`; new laws `readyEnterAt_cutDrop`/`_crashCutDrop`,
  `_cutLagDrop`/`_crashCutLagDrop`): ~200 lines.
- kvraft: `SplitDefs`, `SplitPlan` (`cut_holds` with `DropOk`, no `CutOk` hypothesis), `Replica.run`, `BootLemmas`: ~150–300
  lines; ledger entries for each changed statement.

**D only**: `EnterCutDrop.lean` + ~300 (`durPersR_cutTVDrop`), `EnterCut.lean` ~100 (the `durPersR` wrapper),
`split.go` + kvraft's `SplitPlan`/`splitImages`/`saveReady` for the order (~150).

**R only** (`hist`/`okL` users: `Ghost.lean` 15/18, `StepGhost.lean` 13/4, `Refinement.lean` 3/3, `EnterCut.lean` 11,
`TracedQuorumLog.lean` 8/10, `LeaderCompleteness.lean` 5/6; `bnd`: `StepGhost` 15, `Refinement` 7; `ackAgree`/`acksOk`:
`StepGhost` 36, `Ghost` 21, `Refinement` 19, `Enter` 18, `EnterCut` 12, `GhostState` 10; `vbnd`/`Aev.vote`/`voteEv`/
`isVlog`: `StepGhost`, `GhostState`, `Enter`, `EnterCut`, `Refinement`, `LeaderCompleteLaw`; `isWin`/`isWinCore`: 13/15
files including Antithesis' `AckedTerm.lean`):
- `Ghost.lean` (R1 names, R2 `okL`, `Aev.vote`, `isWin`): ~150; `GhostState.lean` (R1 `winTbl`/`winOrd`, R3, R4, R7,
  `voteJust`, `campDyn`): ~300;
- `LeaderCompleteness.lean` (R5: `lc_core`, `lc_agree`, `lc_adj_gen`, `lc_far_newer`/`_older`, `cq_*_ih`, `win_fresh`,
  `win_register`, `winTbl_insert`; `lc_agree_T1` deleted): ~700 of 1438;
- `StepGhost.lean` (the `bnd`/`KlStep_bnd` machinery becomes clock raises, the vote steps, `ackOk` maintenance): ~400 of 1754;
  `Refinement.lean`: ~300 of 6287; `Enter.lean` (restart, `raft_vacant_mint`'s vote): ~150; `EnterCut*.lean`, `CutWitV`,
  helper c's module (R6): ~300; `Facts.lean` (`heartbeat_commit_le_last`): ~80; `CommitCamp.lean` (R7): ~50;
  `LeaderCompleteLaw.lean`: ~50; `Traced*` (`TracedQuorumLog`, `TracedCap`, `TracedRaftStepRecvAppAcc`,
  `TracedRaftStepRecvHb`): ~150; allocation (`ClusterAllocRun`, `ownRaftGhost_alloc`, `RaftNames` fields): ~80.
- Total R: ~2700–3300 lines in ~25 modules. No client or `TopLevel*` statement changes.

## 6. The full interleaving table (item 4)

Notation: `D0` is the durable state before the `Ready` (the `RawNode`'s `rs.dur`). The batch has a snapshot (`none`,
**new**: `D0` does not hold its id, or **held**) and entries `es` (`n = |es|`), of which the first `j` are held by `D0` at
their indices (`j = 0`: the first is new, or appended at the end). Images: **S** the snapshot image, **E_k** after entry
`k` (`1 ≤ k ≤ n`), **H** the hard state image. A crash before any image leaves `D0` (no move). `j ≥ 1` or a held
snapshot implies a drop witness (`rawDrop`, section 7). For `K`/`V` such a case needs two leaders in one term, so it is
unreachable in raft (the proof covers it anyway, through helper c's laws). "Law" is the node-API law at the write
(live) and at a crash after it (`_crash…`). The raft core lemma is in parentheses.

| # | Ready | snapshot | `j` | crash after | state | law (core) | witness | status |
|---|---|---|---|---|---|---|---|---|
| 1 | K | none/new | 0 | S, E_k (k<n) | `cutAt` | `readyEnterAt_cut`/`_crashCut`, `CutOkAt` (`durPers_cut`) | `cutWitM` from `lagWit` | existing (A) |
| 2 | K | any | any | E_n (or S if n=0) | entered (commit lags, #64) | `readyEnterAt_live`/`_crash` | the batch | existing |
| 3 | K | any | any | H | entered; commit only | none (kvraft `holds_commit_only`) | none | existing |
| 4 | K | none | ≥1 | E_k (k<n) | `cutAt` (D0 truncated) | new `readyEnterAt_cutDrop`/`_crashCutDrop` (helper c's `durPers_cutDrop`) | `dropW` (L' = D0.term) | core proved; API new |
| 5 | K | held | any | S, E_k (k<n) | `cutAt` | same as 4 (snapshot case of `DropOk`) | `dropW` at the snapshot index | core proved; API new |
| 6 | V | none/new | 0 | S, E_k (k≤n) | `cutLag` (term kept, old vote) | `readyEnterAt_cutLag`/`_crashCutLag`, `CutOkLag` k≤n (G1, T3a) (`durPers_cutLag`) | `cutWitM` | existing (T2 s3, T3a) |
| 7 | V | none/held | ≥1 / any | S, E_k (k≤n) | `cutLag` | new `readyEnterAt_cutLagDrop`/`_crashCutLagDrop` (helper c's `durPers_cutLagDrop`, lag term = D0.term ≥ L') | `dropW` T = node term = D0.term; `snapCert` at D0.term (the sender's) | core proved; API new |
| 8 | V | any | any | H | entered from the lag state | `readyEnterAt_fromL`, then `readyEnter`'s live/crash | the batch | existing |
| 9 | T | none/new | 0 | S, E_k (k≤n) | `cutLag` (raised to the cut's last term if above) | `readyEnterAt_cutLag`/`_crashCutLag` | `cutWitM` | existing (sequential) |
| 10 | T | none | ≥1 | E_k (k≤n) | `cutLag`, term `t_s` or `τ < t_u` | **R**: `_cutLagDrop` with the clock bound (R6) + `ackDrop` (G4) | `dropW` (no T), `winRank` of L' | **new (R)**; G3 |
| 11 | T | held | any | S, E_k | `cutLag` with base = snapshot | **R + R7** | as 10, plus the certificate by clock (G5) | **new (R, R7)** |
| 12 | T | any | any | H | entered from the lag state | as 8 | | existing |
| 10D | T | any | any | H_first (term-first) | `cutAtTV` with k=0 | `readyEnterAt_crashTV` (`durPersR_cut`) | none | existing (T1) |
| 11D | T | none/new, `j=0` | 0 | S, E_k (k<n) after H_first | `cutAtTV` | `readyEnterAt_crashTV` (`CrashOkTV`, `CutOk`) | `cutWitM` | existing (T1) |
| 12D | T | held or `j ≥ 1` | any | S, E_k (k<n) after H_first | `cutAtTV` | new `readyEnterAt_crashTVDrop` (`durPersR_cutTVDrop`) | `dropW` T = t_n | **new (D)** |
| 13D | T | any | any | E_n after H_first | entered (commit lags) | `readyEnterAt_live`/`_crash` | | existing |
| 14D | T | any | any | H (final) | commit only | none | | existing |

Rows 10–12 are the sequential driver's (R). Rows 10D–14D replace them under D. Rows 1–9 are the same in both.
**G1** (`k = n` lag cut) and **G2** (`openStorage` raise) are done (T3a). **G3** is rows 4, 5, 7, 10, 11, 12D. **G4**
(`ackAgree`) is row 10 with `k ≤ j`. **G5** (snapshot certificate) is row 11. **G6** (the restarted node's vote at
`T' ∈ (t_s, t_u]`) is why rows 10 and 11 need R and not a term bound.

**Live moves between the writes (no crash).** The writes run in the `dmu` hold that applies the `Ready`, so the
`RawNode` takes no other `Ready` before the enter. Nothing of the batch is minted (acknowledgements, votes, campaigns)
and none of its messages leaves before the enter. The node goroutine may step messages meanwhile. That changes only the
volatile state, never `rs.dur`. The client's write-point record moves:
- sequential (rows 1, 4–7, 9–11): `readyEnterAt_cut`/`_cutDrop` (K) or `_cutLag`/`_cutLagDrop` (V, T) at each image, then the
  enter: `readyEnterAt_live` at E_n (K) or `readyEnterAt_fromL` + live enter at H (V, T);
- D (rows 10D–14D): no live move at a `tv` point (crash-only, S0). The record stays at `WritePt.init` until E_n's
  `readyEnterAt_live`. A crash moves `init` to the storage's point with `_crashTV`/`_crashTVDrop`.

The drop-witness laws need the witness against the same `D0` throughout the batch. `rawDrop`'s `D` is `rs.dur`, which
moves only at the enter, so the witness handed out with the batch serves every image.

## 7. What the `RawNode` carries at the `Ready`

`rawDrop γ id rs ls := ⌜uint.nat u ≤ rs.dur.last⌝ -∗ dropW γ rs.dur u (T)`, persistent, with `u = ls.inprogress` (the
packet's "T3b" maintenance table: `truncateAndAppend` below `u` mints it from the new entry's `cutWitV` clause B;
`restore` keeps the old one; the cut and the restart make it vacuous). The hand-out adds `DropOk`'s bounds (`ReadyFacts`).

- **R**: `dropW` has no term bound and is `witE γ id D f false` forgotten (R6). No new volatile datum: `witE` already
  holds `leadFull γ L' X` with `D.term ≤ L'`, and `winRank` comes from `leadFull`.
- **D** (and helper c's laws for K/V in both designs): `dropW … T` with `T` the node's term. Helper c says `L'` must be
  recorded with its term at the truncating accept, from the message, because `witE` hides it. I think `witE`'s three
  cases bound `L'` by the node's term anyway: `L' = D0.term ≤ s.term` (`durWit`); `L' ≤ f.term' ≤ s.term` (`TermsLe`); or
  `ackFrag γ id L' i`, with `L' ≤ s.term` from `AcksTerm` once the fragment is matched against the maps. If so,
  `witE_dropW (T := s.term)` is a lemma and no message datum is needed. Not checked (section 9).

## 8. Estimate (item 5)

Unit: a helper session (~4–6 h of agent wall clock, ~3–6 M tokens). A full VM build of the `GhostState` cone takes up to
~25 min (packet: "15 s to 25 min"); gates 4–12 min.

**D** (for T3): D1 `durPersR_cutTVDrop` + `_crashTVDrop` (0.5 s, 1 build); D2 node-API laws with `DropOk` (K, V, TV) (0.5 s,
1 build); D3 `rawDrop` at the `RawNode` + hand-out + `readyCut`/`readyEnterAtI` (1–1.5 s, 2 builds; **riskiest of D**: the
truncation row needs `raft.Step`'s post to hand out the new log's `cutWitV`); D4 kvraft Go order + proof (1 s, 1–2
builds); D5 gates, tcb collections, copies, merge (0.5 s, 1 build). **Total ≈ 3.5–4.5 sessions, 6–7 full builds,
1.5–2.5 days, ≈ 15–25 M tokens.**

**R** (sequential driver kept): R-a clock, ranks, `winOrd`, registration (1 s, 1 build of everything); R-b `okL`/bounds
swap (R2, R3) through `StepGhost`, `Refinement`, `Enter`, `Traced*` (2–3 s, 3–4 builds); **R-c `lc_core` by
(t, rank, a), riskiest overall** (2–3 s, 2–3 builds: the far cases of the dynamic configuration and `win_fresh`'s repair 2
are where the measure could fail); R-d `ackDrop` + heartbeat + maintenance (1–1.5 s, 2 builds); R-e R7 (1.5–3 s, 2–3
builds, least certain); R-f cut laws (helper c's generalized) (1 s, 1 build); plus D2–D5's common part without the TV law
(3 s, 4 builds). **Total ≈ 12–16 sessions, 15–20 full builds, 5–8 days, ≈ 50–90 M tokens.** Prototype R-c first, on paper
then in Lean, before R-a and R-b: if the measure fails, R fails.

## 9. Points of uncertainty

1. **R5's measure.** I checked each `lc_core` edge in the current proof (table in R5). I have not written it. The
   dynamic far cases (`lc_far_older` applies `lc_adj` at the commit fact's witness; `lc_far_newer` at the campaign's
   certificate) are where a hidden edge might go up in commit term at the same rank. `win_fresh`'s repair 2 uses `lc_core`
   inside the registration itself (before the new rank exists).
2. **R7's reach.** Whether `commitIn`'s term (through `witsB … (tm + 1)` and `campDyn`) has readers other than
   `lc_far_newer` and `CommitCamp` that need `tm < T`. Without R7, R leaves row 11 (a `T` `Ready` whose snapshot `D0` holds)
   uncovered.
3. **R4's maintenance.** `ackDrop`'s "log is `t`'s leader's below `q`" must survive every same-term step (appends,
   snapshots, a restore below `q`?). I argued the main cases, not all of `StepGhost`'s 36 `ackAgree` sites.
4. **The section 2 counterexample is to provability, not to raft.** It shows the relaxed invariants admit a configuration
   in which Leader Completeness is false. It does not show that no cleverer term-valued invariant exists. I believe none
   does, since the real argument is about time, but this is an argument, not a proof.
5. **Section 7, D**: whether `witE` alone bounds `L'` by the node's term (the `ackFrag` case). If not, the `RawNode` must
   record the truncating message's term, as helper c says.
6. **Reachability of rows 4, 5 and 7** (a drop within one term): I argue that two leaders are needed, so they cannot be
   reached. The proof covers them regardless, through helper c's laws.
7. **The estimates**: the token and session figures are extrapolated from the packet's T2 estimates, not measured.
8. No Lean was written or checked for this note. I did not test the key definitions (`okL`'s new disjunct, `winOrd`,
   `ackDrop`) in a scratch module.
