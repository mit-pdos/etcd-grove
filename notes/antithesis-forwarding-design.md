# Forwarding (#44 joint step): statements and plan, round 1

Author: forwarding helper of the Antithesis lead (track b2). Worktree `/shared/etcd-grove-wt/antithesis-fwd`,
branch `antithesis-fwd`, off `origin/lean` `96911a86a9`. **Nothing committed**. The only edit in the tree is
`driver.go`'s `scopeForwarding = true`, kept local for the Go runs.
Code references are to the fork's raft at `RAFT_REV = d2c16c5` (`.lake/go-src/raft`, `git show d2c16c5:raft.go`).

## 0. Summary

* **Go.** With `scopeForwarding = true`, everything is accepted (§2): `go vet`, `go test -race` of every
  family and the reproducers, b2 at 1000 runs, and a probe of 400 forced-forward runs under `-race`.
  There are no rejections.
* **The task's list is not complete.** Three things it leaves out are needed. Each one blocks the proof
  without being a false statement:
  1. **Every `RawNode` apiSpec and absSpec**, and the specs of `readyWithoutAccept` and `acceptReady`,
     carry `md.forwarding = false`. In a run with `Mode.Forward` the harness's `md` has
     `forwarding = true`, so all of them must drop that conjunct, not only `Step`. This is mechanical:
     only `RawNode.Step` actually uses it (`stepTypes_sub`). Details in §1.2c.
  2. **`RawNode.Ready.form` drops the messages' proposal tickets.** `ownRawNodeReady_handout_at` returns
     `[∗list] q ∈ ms, stTks γ q.st`, but `RawNode__ReadyAbs.lean:287` discards them with `-`. A forwarded
     `MsgProp` can only reach the leader's `Step` with tickets, so `Ready.form` must hand them out
     (§1.2b). The harness also needs a raft law to copy them under `dup` (`stTks_persist`, §1.2d).
  3. **`node.step` reads `m.GetEntries()` after `n.rn.Step(m)`** (node.go:374-376), whenever the step
     succeeded on a `MsgProp`, batch or not. `RawNode.Step` consumes the whole message: at a follower raft
     keeps `m` in its outbox. So the harness owns no part of `m.Entries` afterwards. The one-line Go change
     in §1.4 needs the lead's approval. The alternative would be to split `msgPtsCC`'s `Entries` field
     out of raft's ownership.
* **Statements that look false today if forwarding is on** (each is fixed by a change below):
  * `MsgShape`'s `m.ty ≠ .readIndex → m.src ≠ m.dst` (`Sim/Rel.lean:836`). Real counterexample: the #44
    X→F→X trace. X proposes while it follows F. F then follows X and forwards X's proposal to X with
    `From = X`, so `src = dst = X`.
  * `PendOk`'s `.propose => q.src = id` (`Sim/Rel.lean:473`). A follower re-forwarding another node's
    proposal keeps that node's `From`.
  * `ProposeEnd`'s forward arm `Msg.mkV .propose id s.lead …` (`InputEnd.lean:265`). raft keeps a nonzero
    `From` (raft.go:515-517: `send` sets `From` only when it is `None`).
  * `Reach.input`'s / `ReachIn.input`'s `m.ty ≠ .readIndex → m.term ≠ 0`. A delivered `MsgProp` has term 0.
* **Estimate:** about 1.7k to 2.6k lines of proof changes. The Sim part is the largest: a leader's append
  in a `recv` drain is a new kind of write. Per-file numbers are in §3.

## 1. The statements

### 1.1 `ProposeEnd`'s forward arm (`Proof/go_etcd_io/raft/v3/Protocol/InputEnd.lean:264-266`)

```lean
  else if s.role = .follower ∧ s.lead ≠ W64 0 then
    s' = psendMsgs s [Msg.mkV .propose (if m.src = W64 0 then id else m.src) s.lead (W64 0) m.reject
                        m.index m.logterm m.commit m.rejecthint m.entries [] m.ctx]
  else s' = s
```

* I chose `if m.src = 0 then id else m.src` over a bare `m.src`. Go does exactly this (`send`: `if
  m.GetFrom() == None { m.From = new(r.id) }`), and it is the protocol model's `propForward` and
  `ReadIdxEnd`'s forward arm.
* With it, the three lifts lose their `From ∈ {0, id}` premise and hold unconditionally:
  `ie_handle_prop`'s `hsrc` becomes `rfl` after `simp only [propForward]`. The lifts are
  `ie_handle_prop`, `proposeEnd_of_stepEnd` and `recvEnd_of_stepEnd_prop` (`InputEndLift.lean:743,
  1526, 1537`).
* `RawNode.Propose`'s use is unaffected: its message has `From := id`, so the `if` reduces to `id`.
* The doc comment's "re-addressed" gains "with its sender kept (`From`, or the node's id if unset)".

Go check: stepFollower (raft.go:1735-1744) sets `m.To = new(r.lead)` and calls `r.send(m)`. Every other
field is kept, the term stays 0 (`send` stamps none on `MsgProp`), and `disableProposalForwarding` is
false in the harness's config. stepCandidate drops the proposal (1699-1701), as does a follower with no
leader. The leader arm is unchanged. A leader not in its progress map returns `ErrProposalDropped`, which
is `s' = s` (1316-1321).

### 1.2 `RawNode.Step`: admitting a network `MsgProp` (`Proof/go_etcd_io/raft/v3/RawNodeAbsSpecs.lean`)

#### 1.2a The form

There is a new pure predicate, beside `NetMsgOk` in `NetMsgOk.lean`. `NetMsgOk` itself is **not** changed.
Adding `MsgProp` to it would widen etcd's `node.Step` `netP`, whose forwarded proposals go through `fwdP`
with no tickets.

```lean
/-- (#44, antithesis forwarding) **A proposal from the network**, as `RawNode.Step` takes one a
follower forwarded: unstamped (`send` stamps no `MsgProp`, raft.go:540), any sender (raft.go:515-517)
and any `To` (`stepFollower` re-addresses it; a leader ignores it), a non-empty batch short enough for
`appendEntry`'s indices, normal entries (the conf-change entries' decoding, `ccEntsOk`, comes with B3),
no responses (`send`'s premise). -/
def NetPropOk (st : MsgSt) : Prop :=
  st.msg.Type' = MsgProp ∧ st.msg.Term' = W64 0 ∧ st.ents ≠ [] ∧ (st.ents.length : Int) < 2 ^ 61 ∧
    AllNormal st.ents ∧ st.resps = []
```

In `RawNode.Step.form`:

* The first premise
  ```lean
    NetMsgOk id st →
  ```
  becomes
  ```lean
    -- (#44, antithesis forwarding) or a forwarded proposal, in the scope at a mode with forwarding
    NetMsgOk id st ∨ (NetPropOk st ∧ ∃ md, S md ∧ md.forwarding = true) →
  ```
  At `sc = none`, `S` is empty, so the old spec's proof (`spec_of_abs.law`) and the `none` branch of
  the proof are unchanged.
* `"Hm"`: the entries' slice elements are owned for a proposal. `raft.Step.spec`'s `msgInC … (if
  MsgProp then own 1 else discard)` requires this.
  ```lean
      "Hm" ∷ (∃ c : MsgC, msgPtsCC ml (DFrac.own 1)
          (if st.msg.Type' = MsgProp then DFrac.own 1 else DFrac.discard) (needsCap st.msg) c ∗ …)
  ```
* There is a new conjunct, the proposal's tickets. This is the precondition the cluster's `dup` mode
  makes copyable (design §6.5):
  ```lean
      -- (#44, antithesis forwarding) a forwarded proposal's tickets (`entTk`, raft's `"Hents"`), which a
      -- leader consumes or, in a `dup` cluster, keeps (`propTk_set`)
      "Htks" ∷ stTks γ st ∗
  ```
  `stTks` is `emp` off `MsgProp`, so callers of other types frame `emp`.
* The scoped clause, the `%Ht` post and the `%Hend` post are unchanged:
  * `stepTypes md` already has `MsgProp` under `md.forwarding`.
  * `RecvEndR` at `absMsg .propose st.msg st.ents st.ctx` takes `RecvEnd`'s local arm, because the term
    is 0.
  * Its leader clause (`propBatch`) is what `RawNode.Propose` proves.
* `NetPropOk` needs no `From ∈ γ.reCfg` beyond the existing non-voters clause, which the harness proves
  as for other types.

Go check, `RawNode.Step` (rawnode.go:116-125):
* `IsLocalMsg(MsgProp)` and `IsResponseMsg(MsgProp)` are both false, so the call goes straight to
  `raft.Step`.
* `raft.Step` takes `case m.Term == 0` and then `r.step`.
* stepLeader panics on an empty batch (1313-1315). `NetPropOk`'s `ents ≠ []` excludes that.
* `appendEntry` clones each entry (830-838), so raft writes no entry of `m`. Only `m.To`'s cell is
  written (stepFollower) and the slots of refused conf changes are replaced (B3).

#### 1.2b `RawNode.Ready.form` and `RawNode.Ready.asyncForm`: hand out the tickets

New post conjunct, after `"Hmsgs_cred"`:
```lean
      -- (#44, antithesis forwarding) each proposal's tickets (`stTks`: a forwarded `MsgProp`'s, which
      -- its receiver's `Step` takes; `ownRawNodeReady_handout`'s, until now dropped)
      "Hmsgs_tks" ∷ ([∗list] q ∈ ms, stTks γ q.st) ∗
```
The proof names the pattern variable that `RawNode__ReadyAbs.lean:287` drops with `-`. The async proof
does the same.

#### 1.2c The scope premises: drop `md.forwarding = false`

These are the scope premises written as `md.snapshots = false ∧ md.confChanges = false ∧
md.forwarding = false ∧ md.async = false`. Each becomes `md.snapshots = false ∧ md.confChanges = false ∧
md.async = false`. The `apiSpec` form has the arrow `md.forwarding = false →` instead, and loses that
arrow. They appear in:
* `RawNodeAbsSpecs.lean`: Step, Tick, Campaign, Propose, HasReady, Ready, Advance (lines 301, 334, 365,
  397, 498, 601, 820);
* `RawNodeApi.lean`: all 28 apiSpecs and laws (lines 62-279);
* `Spec/go_etcd_io/raft/v3/RawNode__readyWithoutAccept.lean:85` and `RawNode__acceptReady.lean:67`;
* `RawNodeAt.lean:332` (`scAsync_of4`) and `RawNode__AdvanceAbs.lean:451`.

These are raft API spec changes. They strengthen the specs: the premises get weaker. Only `RawNode.Step`'s
proof uses the conjunct (`stepTypes_sub`, `StepEndNetK.lean:70`). There it becomes a case split:
`MsgProp` or `netTypesK`.

#### 1.2d A raft law the harness needs (`RawNodeApi.lean`, or `ApiVocab.lean` beside `stTks`)

```lean
/-- (#44, antithesis forwarding) **In a `dup` cluster a message's tickets are persistent**
(`propTk_persist`): a network may step every copy of a forwarded proposal. -/
theorem stTks_persist (γ : RaftNames) (st : MsgSt) (h : γ.dup = true) :
    stTks (GF := GF) γ st ⊢ □ stTks γ st
```
The proof is `entTk`'s case split, either `emp` or `propTk_persist`, under a big separating
conjunction. `Ghost.lean` is not an API module, so the harness should get the law from an API module.

### 1.3 The Sim (`Proof/.../antithesis/Sim/`)

* **`Reach.input`** (`Stmts.lean:165`) and **`ReachIn.input`** (`Scope.lean:114`):
  ```lean
      (∀ m, inp = .recv m → m ∈ net ∧ m.dst = nodeId n ∧
        (m.ty ≠ .readIndex → m.ty ≠ .propose → m.term ≠ W64 0)) →
  ```
  The same edit applies to the lemma premises that copy this clause: `ReachP` (`Scope.lean:492`),
  `ReadyKind.lean:316`, `Outbox.lean:475`, `Quiet.lean:321` (its `hm0`) and `HarnessStep.netFacts_recv`.
* **`PendOk`'s `.propose` arm** (`Rel.lean:473`). Its sender is any node, and its body is what
  `NetPropOk` and `NetFacts`' bounds need at the send:
  ```lean
    | .propose => q.term = W64 0 ∧ (∃ j : Fin N, q.src = nodeId j) ∧ q.entries.length = 1 ∧
        q.index = W64 0 ∧ q.logterm = W64 0 ∧ q.commit = W64 0 ∧ ∀ e ∈ q.entries, e.Term' = W64 0
  ```
  * `length = 1` holds of `propMsg` and `propConfMsg`, and the forward keeps it.
  * The zero numbers and entry terms are `propMsg`'s, also kept by the forward. If `MsgBounds`'s
    `OutNums` already gives the `2^61` bounds, the number clauses can go. It may: `outNums_propose`
    takes `MsgNums K m` of the cause.
* **`NetOk`/`NetOkD`'s message clause.** Add the same body for `.propose` in `net`, so that a received
  proposal's forward re-establishes `PendOk`:
  ```lean
    (m.ty = .propose → m.term = W64 0 ∧ m.entries.length = 1 ∧ m.index = W64 0 ∧ m.logterm = W64 0 ∧
       m.commit = W64 0 ∧ ∀ e ∈ m.entries, e.Term' = W64 0)
  ```
  This is a new conjunct of `NetOk` (or of `MsgShape`). The src/dst/type clauses already cover
  `.propose`.
* **`MsgShape`** (`Rel.lean:835-837`):
  ```lean
    (m.ty = .app → AppPayloadOk m) ∧ (m.ty ≠ .readIndex → m.ty ≠ .propose → m.src ≠ m.dst) ∧
      ((m.ty = .propose ∨ m.ty = .readIndex) → m.term = W64 0)
  ```
  This is needed. The X→F→X trace makes `src = dst` real for a forwarded proposal.
* **The drain's cause facts.** `MsgBounds.lean:511, 548, 564` (`hm : … m.ty ≠ .propose …`) lose
  `m.ty ≠ .propose`. Their `(m.ty = .readIndex → MsgNums K m)` becomes `(m.ty = .propose ∨ m.ty =
  .readIndex → MsgNums K m)`.
* **The write kinds.** `ReadyKind.prop` (`ReadyKind.lean:410`) is the only kind of a leader appending
  proposed entries, and it requires `v.byE = "propose"`. Generalize it to
  ```lean
    | prop (es : List EntryM) :
        (v.byE = go!"propose" ∨ (v.byE = go!"recv" ∧ ∃ m, v.cause = some m ∧ m.ty = .propose)) →
        v.ps.role = .leader → es ≠ [] → …
  ```
  `ReadyProp.lean`'s binding lemmas then take the `recv` case, where `Pending[n] = [the prop]`
  (`onDisk`'s `if by = recv then pending else []`). The binding reads that list only through `isApp`
  (false for `prop`) and the leader's `f()`, which ignores it. The Go runs agree: §2's probe has
  thousands of leader writes after a `recv` of a proposal, all accepted.
* **No change needed:**
  * `MsgMask`: it already allows `.propose`.
  * `NetOk`'s src/term clause: the forward keeps a node as sender, at term 0.
  * The binding's `Send` (binding.go:1038-1043, B 524/586): `isForwarded("prop")` admits a non-own
    `From`. `To` is the sender's leader, a server other than itself (`PendOk`'s `dst ≠ id`). Then
    `isUnmodelled("prop")` returns ok.
  * The binding's `Recv` (binding.go:229-242): it checks `To` only. `IsReq` is false for `prop`, and the
    harness reports `To = n.id`.

### 1.4 The harness (`Proof/.../antithesis/HarnessRun.lean`; spec texts unchanged)

`Cluster.send.specB2`, `node.step.specB2` and `Cluster.deliver.specB2` keep their text. They change
through these definitions:

* **`NetFacts`** (`HarnessRun.lean:118`). Its first conjunct becomes
  `(NetMsgOk st.msg.To' st ∨ NetPropOk st) ∧ …`. The rest is unchanged: `netTypes R.md` already has
  `MsgProp` under forwarding.
* **`netMsg`** (`:232`). It gets `msgPtsCC ml (DFrac.own 1) (if st.msg.Type' = MsgProp then DFrac.own 1
  else DFrac.discard) (needsCap st.msg) c` and one more conjunct, `□ stTks γ.raft.raftNames st`.
* **`sendFacts`** (`:252`). The first arm `⌜st.msg.Type' = MsgProp ∧ γ.mode.Forward' = false⌝` stays.
  The protocol arm gains `□ stTks γ.raft.raftNames st`. `sendFacts` stays persistent, and
  `node.sendMsg.specB2` is unchanged.
* **`Cluster.send`'s proof.**
  * With `Forward' = true`, a `MsgProp` takes the protocol arm. `NetPropOk.resps` gives `st.resps = []`
    for the clone.
  * Each delivered clone keeps the elements at `own 1`: `cloneMsg.law` gives `own 1 own 1`. This needs a
    variant of `msgPtsCC_clone_net` that freezes the elements only off `MsgProp`.
  * The copy of `□ stTks` is free.
  * The unreachable report goes to `node(m.GetFrom())`. For a forwarded proposal that is the proposer,
    not the forwarder. It is harmless: `ReportUnreachable.form` takes any `to` and keeps the state, and
    the Sim's `.unreachable` step is the identity.
* **`node.step`'s proof.** It gets a third case, `MsgProp`, besides protocol and transfer messages:
  * The proposal is not a transfer request, timeout or snapshot.
  * It calls `wp_Step` with `.inr ⟨NetPropOk, γ.R.md, rfl, forwarding⟩`, `"Htks"` from `□ stTks` and
    `"Hm"` at `own 1`.
  * The Sim's `Reach.input` takes the `propose` exemption.
  * `wp_input` takes the entries per §1.4b.
* **The drain's send side** (`DrainB1Send.lean`, `DrainB2Send*.lean`, `DrainB2ParReqWp.lean`):
  * For a `MsgProp` of the `Ready`, prove the protocol arm of `sendFacts`. `NetPropOk` comes from
    `SentMsgShape` (term 0, no responses), `PendOk`'s body and `MsgMask`'s normal entries.
  * `□ stTks` comes from the new `"Hmsgs_tks"` through `stTks_persist`, at the cluster's `dup = true`
    (`RunClusterAlloc.lean:231`).
  * The per-message `[∗list]` of tickets has to be carried through the drain loop's message invariants
    until `sendMsg`. Made persistent at the `Ready`, it can join the persistent per-message facts there.

#### 1.4b The Go change in `node.step` (needs the lead's approval)

`node.go:372-377` today:
```go
	var ents []*pb.Entry
	if err == nil && prop {
		ents = m.GetEntries()
	}
	n.input("recv", ents)
```
proposed:
```go
	var ents []*pb.Entry
	if err == nil && prop && batch { // what note reports; without batching input ignores it
		ents = m.GetEntries()
	}
	n.input("recv", ents)
```
* **Behaviour is identical.** `input` calls `drain(by)` and ignores `ents` when `!Mode.Batch`
  (node.go:381-387).
* **Why it is needed.** After `RawNode.Step` the harness owns nothing of `m`: a follower keeps it in its
  outbox, and the `Ready` later hands it out whole. So `m.GetEntries()`, and the `entsRO` that
  `wp_input` takes, cannot be proved after the step.
* **Batch mode (B2.5) still has the problem.** It would need raft to return the message's ownership
  when it did not forward it (the leader's path). That is a later `raft.Step` post strengthening.
* **The alternative without a Go change** is to give raft's `msgPtsCC` a separate fraction for the
  `Entries` field, so that `Step` can return `↦□` of it. That reworks `msgPtsCC`/`msgInC` everywhere,
  which is far larger.

### 1.5 The driver

* `driver.go:45`: `scopeForwarding = true`, then retranslate (`etc/goose.py --project antithesis`, the
  top-level helper's file).
* `driver.go:39`'s comment changes to "B3's features stay off". The `MsgProp` drop in `Cluster.send`
  (driver.go:417) stays: it is the `!Mode.Forward` arm, and each run still draws `Forward` per run
  (`may`).
* `HarnessBase.b2Scope` (`Forwarding' := true`) and the Sim's `mskB2` (`forwarding := true`) follow.
  `InMask.b2`'s third conjunct goes; none of its 8 users reads it, all bind it with `-`.
* **The top-level statement is not changed here.** Its text names `MainScope()`, so it would then cover
  forwarding without a text change. Only `TopLevelRobustness.lean:74-77`'s scope prose would need
  updating, and that is the lead's call.

## 2. Go results (`scopeForwarding = true`, local)

* **`go vet ./...`:** clean.
* **`go test -race -count=1 ./... -run 'TestModes|TestReproducers'`:** PASS (`go-race.log`).
  * b1 100/100, b2 100/100 (`forward` 51/51), full 100/100 (`forward` 50/50), durable 100/100, snapconf
    and asyncsnapconf pass, reproducers unchanged.
* **`RUNS=1000 go test -run 'TestModes/b2$'`:** 1000/1000 accepted, `forward` 492/492, `deliveries=2`
  506/506 (`go-b2-1000.log`).
* **Probe**, 400 runs under `-race`, b2 scope with `Forward` forced on, at least half of them with
  duplication. It was a scratch test (`zz_fwdprobe_test.go`), deleted afterwards (`go-probe.log`).
  * 400/400 accepted (302 runs with duplication).
  * 17666 proposal sends, 40 of them re-forwards of another node's proposal (`From ≠` sender).
  * 11659 proposal receipts, followed by 11617 leader writes: appends of forwarded proposals, duplicates
    included.
  * 0 receipts with `From =` receiver. The X→F→X shape is rare and the probe did not reach it, so
    `MsgShape`'s relaxation rests on the #44 trace (ledger), not on these runs.
* The local `scopeForwarding = true` edit is reverted and the tree is clean.

## 3. Proof work, per file (estimate in changed lines)

`etc/importers.py --uses` lists (full lists in `uses.txt`):

| change | files that break (by `--uses`) | work |
|---|---|---|
| `ProposeEnd` forward arm | `InputEndLift` (3 lifts), `RawNode__ProposeAbs`, `StepEndIp`; Sim: `Outbox` (`pendOk_propose`, `outOk_propose`, `leadHint_propose`), `MsgShape` (`outShape_propose`, `roOk_propose`, `dstIn_propose`), `MsgBounds` (`outNums_propose`), `ReadyKind`, `ReadyProp`, `MemKinds`, `Quiet`, `SelfMatch`, `CandLt`, `ReadNums`, `ReadyOD2`, `ReadyLeader`, `Scope`, `DrainB1ReadStates` | raft about 30; Sim about 150 (where `src = id` is read, use `m.src` a node) |
| `RawNode.Step.form` + `NetPropOk` | `RawNode__StepAbs` (a `MsgProp` branch: `raft.Step`'s `Hents`/`%Hprop`/`%Hnors` frame and `prop_tail`'s scope keep, both after `RawNode__ProposeAbs`'s macros; `stepTypes_sub` split); `RawNodeApi`; `StepEndNetK`; `RawNode.Step.spec_of_abs` proof | 250-350 |
| scope premise without `forwarding = false` | the 7 absSpecs' proofs, `RawNodeApi` (28), `readyWithoutAccept`/`acceptReady` specs and proofs, `AdvanceAbs`, `RawNodeAt`; harness: `IdleOpenB2`, `DrainB1Bounds`, `DrainB1Ext`, `DrainB2ParReqWp`, `DrainB2SyncWp`, `node__step`'s `hfw` | about 100 (mechanical) |
| `Ready.form` `Hmsgs_tks`, `stTks_persist` | `RawNode__ReadyAbs`, the async Ready proof, `RawNodeApi`; harness consumers of `Ready.form` (`DrainB1Phases`, `DrainB2Phases`, `DrainB2SyncWp`, `HarnessDur`) | 30 raft + 80 harness |
| `NetFacts`/`netMsg`/`sendFacts` | `HarnessStep` (the `hf` lemmas become `MsgProp` case splits: `netFacts_recv`, `netFacts_absMsg`, `msgOfSt_netFacts`, `evRecv_numsOk`, `netTypes_cases`), `CloneMsgLaw` (`netMsg_of_clone` at `own 1`), `Cluster__send`, `node__step` (a `MsgProp` case, about 120), `DrainB1Send`/`DrainB1SendWp`/`DrainB2SendWp`/`DrainB2ParReqWp` (the `MsgProp` arm of `sendFacts`, tickets through the drain) | 400-600 |
| Sim: `Reach`/`ReachIn` input clause, `PendOk`, `NetOk` body, `MsgShape`, cause facts | `Reach` 24 importers, `ReachIn` 29, `PendOk` 12, `MsgShape` 8; most read the clause only to pass it on; the real work is in `ReachD`, `SendD`/`Send` (`NetOk` on a forwarded send: `NetShape`, the body), `Quiet`, `Outbox`, `MsgBounds`, `MsgShape` | 300-500 |
| Sim: a leader's append in a `recv` drain | `ReadyKind` (`prop` generalized; `kind_propose` for `.recv`), `ReadyProp` (binding lemmas at `by = recv`, `Pending = [prop]`), `ReadyLeader`, `MemKinds`, `KindVote` (the kinds' case analyses), `ReadyMain`/`ReadyOD*` | 400-700 |
| driver + `b2Scope`/`mskB2` | `HarnessBase`, `MainScope`, `Sim/Scope` (`mskB2`), `CarryD` (`InMask.b2`), retranslation | 30 |

**Total: about 1.7k to 2.6k lines.** The rough order of the work:
1. raft (`ProposeEnd`, `Step.form`, the scope premises, the tickets);
2. the Sim statements and their proofs;
3. the harness, last, because it consumes both.

No new axiom or `sorry` is needed. The trust base is unchanged.

## 4. Open points for the lead

1. Approve the Go change §1.4b, or choose the `msgPtsCC` field split.
2. Approve the raft API changes in §1.2: `NetPropOk` and `Step.form`'s disjunct, `"Hm"`'s fraction and
   `"Htks"`; `Ready.form`'s `"Hmsgs_tks"`; the scope premises without `forwarding = false`;
   `stTks_persist`. Then coordinate with coordinator-E on #44, since they touch the RawNode API.
3. Decide `PendOk`'s body: `length = 1` plus zero numbers, or bounds only.
