# The restart at a partial membership (`i < bootLen`) and the ahead case (`σ.commit < i`): design

Agent PM-1 of etcd-grove-03, 2026-12-04. Design only, no Lean changed. Branch `etcd-crash-pm/2026-12-04` off
`etcd-crash-t7/2026-12-01` (`cf0ecf27f9`). Inputs: `notes/etcd-crash-t7.md` § CS-25, § CS-26, § T7-M "(2)/(3)",
§ GC-1, § T7-S1/T7-M6; GitHub lean `9806a2a3de` (the contract `.kept`/`.recover` is the same text there as on t7);
`notes/keepguard-optD/t10-t4-impact.md` §§3-4; Go at the etcd pin `18ab647b0` and raft `fab00c0`.

## START HERE

- **Main finding (raft), the riskiest item:** raft's restart spec **cannot** start a node from a prefix conf
  state. `NewRawNode.restartSpec` and `RestartNode.spec` take `confAt γ a m ∗ ⌜confStateIs csm m⌝`. In raft's model
  the membership at **every** index, 0 included, is the full boot configuration (`srv_confAt_simple`: "from the
  voters' at `0`"; `RNMode.dyn … c0`). So `csm` = the voters of the first `i < bootLen` members contradicts
  `confAt`. `node.ApplyConfChange.spec` has the same problem: it needs `confAt γ k v.membership`, so a replayed boot
  `AddNode` cannot take the node's view from the prefix to prefix+1. GC-1's "raft adds the voter" therefore has
  **no spec**. Raft needs a new node state, "boot-pending": the physical tracker is the boot prefix `k`, the ghost
  `cfg` is the full one, and the node cannot campaign. Go guarantees the last part: `hup` checks
  `hasUnappliedConfChanges`, and the boot entries `k+1..bootLen ≤ committed` are unapplied. This needs a new restart
  variant and a new `ApplyConfChange` variant, and it reaches the protocol refinement (`Protocol/CfgOverlap`,
  `StepRInv`, `RefinementDyn` read `rs.cfg`). See §2.4.
- **Second finding:** with a WAL snapshot `0 < σ.b ≤ i < bootLen`, `bootstrap` overwrites the snapshot's
  ConfState with the prefix (`bootstrap.go:107-118`). The rebuilt storage snapshot then fails `snapshotValid` (it
  needs the config at `σ.b`, the full one), which `restartStorage` requires. This is reachable in Go only if a
  first start's first apply batch is shorter than the boot log, so that `triggerSnapshot` (any `SnapshotCount`)
  fires below `bootLen`. That depends on raft's `MaxCommittedSizePerReady` split, which no premise bounds. The
  same holds for `.recover` with `σ.b < bootLen`. Plan: do `σ.b = 0` first (it covers CS-26's reachable example
  `i = 0`). For `σ.b > 0` there are two options: either raft accepts a stale-conf storage snapshot (followers drop
  it because their commit is at least `bootLen > σ.b`, but raft's model allows a commit-0 restart), or an image
  fact `σ.b = 0 ∨ bootLen ≤ σ.b` with a proof from the first batch (§1.4).
- **The contract:** one new proved conjunct `bootstrapCrashContract.prefix` (§1.2). Its pre is `.kept`'s, with
  AR-11 replaced by `uint.nat i < γ.cl.bootLen ∧ σ.b = 0`. Its post is `bootOkRP … (memRec γ.boot i L)`, a copy of
  `bootOkR` with membership `mb` (§1.1); `ps = γ.vs.take i`; `Hrest` unchanged (it already says `v3ConfStateIs D
  cs`, which is the prefix). Also `.ahead` for `σ.commit < i` (§1.3), the boot fix D at `bootFix σ i t`, with a
  raw `raftState` handoff. Not needed if the image fact holds: `.recoverPrefix`. The unsaved WAL `σ.commit <
  bootLen` stays a separate line, B4 (§1.5).
- **Rejoin:** `restModelB boot L` (§2.1) equals `restModel 0 boot L` once `bootLen ≤ |L|`. Every arm that differs
  is guarded by `|pre ++ G| < bootLen`. Before `bootLen` the log holds only boot `AddNode`s, so no normal entry
  (no `UpdateAttributes`, no `srvMemCover` use) runs in the window.
- **Classes (§3):** (a) internal: the contract cases (S5/S6 cores prove the contract), `bootOkRP`, NewServer's
  restart, the apply thread's invariant, the transport, and the raft node state (raft's API changes, copies
  regenerated). (b) Go claims: `bootClusterImageR.spec` at `i < boot.length` (a `?` Link law; could become a lemma
  via lean's new `memBucketsOk`); for `.ahead`, the interim `wal.Reopen.specSrv.law` producible after
  `catchUpWithBackend`'s writes. (c) top-level: none for the prefix case. `.ahead` touches B4's
  `srvDurLoop … (σview S σ)` tie (impact §3.3).
- **Estimate:** 11-17 sessions in total, raft first (§5): R0 probe 0.5; R1 raft boot-pending 4-6; C1 contract
  text and `bootOkRP` 1; C2 core `.prefix` 1-2; S1 apply thread and transport 2-3; S2 NewServer restart 2-3; S3
  `wp_proofArmC`'s bullet 0.5-1. `.ahead` is a separate track of 6-9 (raft boot law 3-4 is its own risk). The
  `σ.b > 0` sub-cases add 1 (image fact) or 2-3 (raft).
- **Owners (§4):** Upamanyu's workers own the contract, cores, `bootClusterImageR` and raft. etcd-grove-03 (t7)
  owns NewServerR/RAt/Crash. The apply-thread invariants were written under R2d' (03/81) and touched by Route B
  (Upamanyu, 11-25), and nobody is working on them now. Put new definitions in new modules (`InvRestartP.lean`,
  `RestModelB.lean`) so that no one edits `bootOkR`/`restModel` in place.

## 1. The contract cases (Lean drafts, against lean `9806a2a3de` = t7's `InvCrashImage.lean`)

### 1.1 `bootOkRP`: `bootOkR` with membership `mb` (new defs module `InvRestartP.lean`, beside `InvRestart`)

```lean
/-- The members `Recover` reads back from the backend at the image `(i, L)`: the boot log's first `i` members
below it (`L` is entries `1..i`, all boot `AddNode`s), the rest model's members once the boot log is applied. -/
def memRec [GooseExts] (boot : List EntryM) (i : w64) (L : List EntryModel) : GMap w64 apply.MemberM :=
  if boot.length ≤ uint.nat i then (restModel (W64 0) boot L).mem else memBoot (boot.take (uint.nat i))

-- bootOkRP cfg γ id N dir σ Hs i L D M b mb (Rw) (Kw): bootOkR's text with exactly three rows changed
"%Hraft" ∷ ⌜rnRestartCfg bv cv lok pv ∧ bv.heartbeat' = cfg.TickMs' * W64 1000000 ∧ bv.lg' = cfg.Logger' ∧
    cv.ID' = id ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ srvBootLogOk γ.vs γ.boot ∧
    ps = γ.vs.take (mb.size)  ∧ (∀ k, (mb !! k).isSome ↔ k ∈ ps)⌝ ∗
    -- dropped: `ps ≠ []`, `cv.ID' ∈ ps`, `γ.vs = ps` (at `i = 0` `Members()` is empty; GC-1: the reads of a
    -- missing local member are nil-safe). `γ.vs` is sorted (the boot log is built from `MemberIDs()`), so the
    -- first `i` boot ids, sorted, are `γ.vs.take i`: `Members()`'s `MembersByID` order.
"#Hmembers" ∷ …                        -- text unchanged: `ms.map Prod.snd = ps`, now the prefix's ids
"Hmem" ∷ membership.clusterMem bc.cl' mb -- was `(restModel (W64 0) γ.boot L).mem`
```

`Hrest` (`∃ cs, ⌜v3ConfStateIs D cs⌝ ∗ memStorRestarted … σ cs`) stays as it is. It is already Go's
`buildConfStateFromV3store`, which at `i < bootLen` gives the voters of the prefix. The consumer (NodeStart's
`walSnapCS_valid`/`srvMem_restartStorage` and RestartNode) is where things break (§2.4). The lemma
`bootOkR_eq : bootLen ≤ i → bootOkR … = bootOkRP … (memRec γ.boot i L)` holds by `memRec`'s first branch, plus
`γ.vs.take |memBoot| = γ.vs` and `cv.ID' ∈ γ.vs` from `.kept`'s current facts. So `bootOkR` can later become an
abbreviation. Do not edit it in place: 30+ importers would rebuild and the owners would collide.

### 1.2 `bootstrapCrashContract.prefix` (new third conjunct, `InvCrashImage.lean`)

This is `.kept`'s text (binders, both wands, the triple's pre) with these changes:

```lean
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      -- (PM-1) the bootstrap log NOT applied in the backend (CS-26/GC-1): `Recover` reads its first `i` members
      uint.nat i < γ.cl.bootLen ∧
      -- (PM-1, first step) no WAL snapshot inside the bootstrap log (§1.4: `σ.b > 0` waits for the image fact or raft)
      σ.b = 0 ∧
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧ … (bootCfgOk … threadBound: `.kept`'s, unchanged) ⌝ -∗
    … (the image wand, the pair wand: unchanged) …
    {{ … `.kept`'s pre, unchanged … }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOkRP cfg γ id N dir σ Hs i L D M b (memRec γ.boot i L) (Kw := Kw) ∗ monoNatAuthOwn γm 1 c) }}
```

The `restModel … L).mem` peerURLs premise can stay, but it is vacuous here (`L` has only boot entries). The
`clusterVerLogOk L` premise likewise. The `(⌜i = W64 0⌝ ∨ srvCIPair …)` wand is unchanged. `bootstrapCrashContract`
becomes `.kept ∗ .recover ∗ .prefix`; `bootstrapCrashContract.kept_of_core` gets a sibling `prefix_of_core`.

In the core (`BootRestartCore.lean`, `bootstrapRestartBranch`), case 1 passes through, except for two steps:
`Finalize`'s `Recover`, whose post is already the buckets' members (CS-26: `RaftCluster.Recover.spec` is right),
and `bootClusterImageR`, which on lean has `boot.length ≤ i` (G12b). It needs a prefix form (§3, class b):

```lean
-- bootClusterImageR.spec, the i < boot.length arm (or one law with conclusion at `memRec boot i L`)
  γk.c0 = W64 0 → imageRestAt γk boot i L D → uint.nat i < boot.length → srvBootLogOk ps boot → … →
  clusterBuiltR c cfg id cid ⊢ clusterBuiltR c cfg id cid ∗
    ⌜membership.clusterImageOk (schema.withMemBkts (backend.rbData P D)) (memBoot (boot.take (uint.nat i)))⌝
```

### 1.3 `bootstrapCrashContract.ahead` (`σ.commit < i`, the boot fix D; CS-25 steps 1-4, impact §3.1)

```lean
/-- (draft) Raft's records after `catchUpWithBackend` (`bootstrap.go:761`): A if the WAL holds entry `i` at the
backend's term `t`, the hard state's commit raised to `i`; B otherwise, a data-less snapshot record at `(t, i)`,
no entries, the hard state `⟨max Term t, if t ≤ Term then Vote else 0, i⟩`. -/
def bootFix (σ : StorContents) (i t : w64) (cs : ConfStateM) : StorContents :=
  if (σ.b < uint.nat i ∧ uint.nat i ≤ σ.last ∧ (σ.ents[uint.nat i - σ.b - 1]?.map (·.Term')) = some t)
  then { σ with hs := { σ.hs with Commit' := i } }
  else { hs := ⟨if uint.nat t ≤ uint.nat σ.hs.Term' then σ.hs.Term' else t,
                 if uint.nat t ≤ uint.nat σ.hs.Term' then σ.hs.Vote' else W64 0, i⟩,
         snap := some ⟨[], ⟨cs, i, t⟩⟩, base := ⟨t, i⟩, ents := [] }      -- field names to check
```

`.ahead` is `.kept`'s text with these changes:

- the pure premise `σ.b ≤ i ∧ i ≤ σ.commit` becomes `σ.commit < uint.nat i` (so `bootLen < i`, with no prefix
  interplay);
- the binders gain `(S : RaftState) (t : w64)`;
- the pre gains `raftState γ.cl.raft id S ∗ ⌜StorageHolds S σ⌝ ∗ ⌜metaTermOf D = t⌝` and `srvCIPair γ.cl i t`
  (it is no longer optional: `i > 0`);
- the post becomes `∃ S' σ' Hs', ⌜σ' = bootFix σ i t cs ∧ StorageHolds S' σ' ∧ walRead Hs' = some σ'⌝ ∗
  raftState γ.cl.raft id S' ∗ bootOkR … σ' Hs' i L D M b (Kw := Kw) ∗ monoNatAuthOwn γm 1 c`, where `cs` is the
  backend's conf state, the full one: `v3ConfStateIs D cs`.

The mid-`bootstrap` crash slot (T2/B4's C-I2-K) has to read back either `σ` or `σ'` (impact §4.5). Its callees:
`catchUpWithBackend.specAhead`, and the raft boot law (impact §4.1), which is in raft's API.

### 1.4 The sub-cases `0 < σ.b < bootLen` (`.prefix` at `σ.b > 0`, and `.recover` at `σ.b < bootLen`)

These are not drafted. There are two routes:

- **(F) the image fact** `σ.b = 0 ∨ bootLen ≤ σ.b`, a row of `wal.crashImageR`'s facts proved by the running
  WAL's snapshot rule. Every WAL snapshot is etcd's `triggerSnapshot` at a batch end's `ep.appliedi`, or a received
  snapshot whose index is at least the sender's batch end. It needs "a first start's first applied batch covers
  the boot log". Raft's first `Ready` after `Bootstrap` hands every boot entry as committed (`applyUnstableEntries`
  is true because `AsyncStorageWrites = false`), unless `MaxCommittedSizePerReady` (1 MiB) splits it, which
  happens around 5000+ boot members. So (F) needs a raft first-`Ready` fact plus a bound on the boot log's bytes
  (class b or a deployment premise). With (F), `.recoverPrefix` is impossible and `.prefix` keeps `σ.b = 0`.
- **(R) raft accepts the rebuilt storage snapshot with the prefix ConfState** (`snapshotValid` modulo conf below
  `bootLen`). The extra work is a raft fact that no node restores a snapshot below its commit, and that every node's
  commit is at least `bootLen`. That holds in etcd, where an unsaved WAL is discarded, but not in raft's generic
  model (#33 B1: a bootstrapped node may restart at commit 0). It is a cluster-wide premise, so it is costly.

Recommendation: (F), after the `σ.b = 0` line lands. If (F)'s bound is unacceptable, record the limitation in the
packet; do not take (R).

### 1.5 The unsaved WAL `σ.commit < bootLen` (CS-26 gap 2, T7-M (3))

This is unchanged from T7-M (3): a third outcome of `srvCrashImageAt_disk` that goes through `NewServer`'s first
start after `wal.Discard`. Go: `wal/unsaved.go`; the backend may be ahead (`i ≤ bootLen`) because the leader
applies in parallel with its first `Save`. B4 decides the producer. It is not part of this plan.

## 2. The proof generalization, module by module (`Proof/go_etcd_io/etcd/server/v3/etcdserver/` unless noted)

### 2.1 The rest model (new defs module `RestModelB.lean`)

```lean
/-- After a crash restart below the boot log: the buckets of `restModel`, the members the buckets' (Recover's),
growing with each replayed boot `AddNode`; the graceful model once the boot log is in. -/
def restModelB [GooseExts] (boot : List EntryM) (L : List EntryModel) : apply.RestM :=
  if L.length < boot.length then { restModel (W64 0) boot L with mem := memBoot (boot.take L.length) }
  else restModel (W64 0) boot L
theorem restModelB_of_le : boot.length ≤ L.length → restModelB boot L = restModel (W64 0) boot L
theorem restModelB_bk : (restModelB boot L).bk = (restModel (W64 0) boot L).bk
theorem restModelB_mem_sub : (restModelB boot L).mem ⊆ₖ memBoot boot            -- `mb ⊆ memBoot`
theorem restModelB_step : L.length < boot.length → L' = L ++ [m] → m = boot entry |L|+1 (an AddNode, valid on bk) →
  restModelB boot L' = restEntry 0 m (restModelB boot L)                          -- ccRest's add branch
```

The step lemma is where today's "re-add is a no-op on `mem`" becomes "add". `ccRest`'s condition reads only `r.bk`
(`ccValidOn r.bk m`), so the bucket side is literally `restModel`'s. `memRec boot i L = (restModelB boot L).mem`
for `|L| = i`.

### 2.2 The apply thread's rest invariant (`RestReplay.lean`, `ApplyRDefs.lean`, `InvApRes.lean`)

- `RestartPt` gains `pfx : Bool`: the restart point is below the boot log, set by NewServer from `i < bootLen`.
- `restReplay γr rp G` starts from `if rp.pfx then restModelB … (pre ++ A₀) else restModel …`. In the window
  (`|G| < |A₀|`), the boot entries are replayed with `ccRest false`, which is the identity
  (`AddMember(…, false)` logs "ignore already added member", `cluster.go:416-424`), so the window's members stay
  `memBoot (boot.take |A₀|)`. `restReplay_bk` is unchanged.
- `srvRestR`/`srvRestRM` get a middle arm: `|A₀| ≤ |G| ∧ rp.pfx ∧ |pre ++ G| < bootLen` gives `srvRest` at
  `restModelB`, written as `srvRestB`, `srvRest` with the model as a parameter (today `srvRest E γr G` fixes
  `restModel`; see `srvRestRp_restModel` at `ApplyRDefs.lean:187`). Past `bootLen`, `restModelB_of_le` gives back
  `srvRest`: the rejoin.
- `srvMemOk` (`InvApRes.lean:78`): its first conjunct holds of `restModelB` (`restModelB_mem_sub`). `srvMemCover`
  (every voter a member) is false in the middle arm, so guard it with `bootLen ≤ |pre ++ A|`. Its only use is
  `UpdateAttributes` of a normal entry, and no normal entry is below `bootLen` (`srvBootLogOk`: entries
  `1..bootLen` are the boot `AddNode`s).
- `srvRestOwn M γB c r` (`InvRest.lean:571`) is generic in `r`, so it does not change.
- `EtcdServer__applyAll.spec`'s premise at `:225` and `ApplyRDefs.lean:254/371` (members of `restModel`) are
  restated with `restModelB` under `rp.pfx`. The window lemmas are unchanged. Check `ApplyAllSnapLemmas.lean`'s
  five `.mem` uses: a snapshot made in the middle arm (`triggerSnapshot` at `ep.appliedi < bootLen`) carries the
  prefix members. That is exactly the §1.4 sub-case, and with (F) it is impossible here: (F) is about the running
  WAL, so the same lemma bounds the new snapshot's index.

### 2.3 The transport's peer set (`EtcdServer__applyConfChange.lean`, `InvApRes.lean`, `NewServerR.lean`)

- Today `applyConfChange` calls only `rafthttp.Transport.AddPeer_known` (`:417`, `:685`), from `Hpeer`: every
  non-self voter is already a peer. Generalize the invariant's peer row from `prs = γ.vs \ {self}` to `prs =
  keys(mem) \ {self}`. A replayed boot `AddNode` of an absent member then calls `rafthttp.Transport.AddPeer.spec`
  (`Spec/…/rafthttp/Transport__AddPeer.lean`, already general: `trLive … rs → trLive … (rs ++ [id])`, no extra
  resources in its pre). The URL premises (`plainPeerURL`, `owner h = id`, `member id`) come from `memberDirIs`
  of the boot member, as in NewServerR's initial loop (`:1593-1605`).
- NewServer's initial loop adds `ps \ {self}` with `ps = γ.vs.take i`. The loop invariant at `:1605` is already
  over the listed ids `L`, so this is a restatement, not new work.
- Check the budget rows: NewServerR `:813` and `:2044` count peer slots for `|γ.vs| - 1` AddPeers. The peers not
  added at boot must keep their slots, held by the apply thread until the replay adds them. If `trLive`'s pool
  already holds them, there is nothing to do; S1 verifies this first.

### 2.4 Raft (`Proof/go_etcd_io/raft/v3/`, raft's API `etc/api/raft.txt`, copies in `RaftTla/`, `RaftNoAx/`, `KvRaft/`)

Today's specs exclude the prefix restart (START HERE). The design follows.

- `RNState` gets `bpend : Option Nat`. `some k` with `k < bootLen` means the physical tracker
  (`ownRaftPhys`'s `trk`) is `stOf (simple (boot voters take k))`, while `cfg`/`capplied` stay the ghost
  (full) ones. The phys/ghost relation in `ownRaftPhys` (sealed) takes `bpend` into account.
- Step lemmas: with `bpend = some k` the node is gated. Its role stays follower: `hup` returns on
  `hasUnappliedConfChanges` (raft `fab00c0`'s rule: two config changes past `applied`, or one at or below
  `committed`), because boot entries `k+1..bootLen` are config changes in `(applied, committed]` with `bootLen ≤
  committed`. A pending node's follower steps (`MsgApp`, `MsgHeartbeat`, `MsgSnap`, votes, `MsgTimeoutNow`, which
  is gated, and `tickElection`, which may skip because the node is unpromotable) do not read `trk` except through
  `promotable`. So a `bpend` node refines like a non-promotable follower. The protocol refinement
  (`Protocol/StepRInv`, `CfgOverlap`, `RefinementDyn`) must accept a node whose `trk` differs from `cfg` while
  gated. The probe R0 checks whether that reduces to the follower case or touches the overlap invariant.
- `NewRawNode.restartSpecPfx` / `RestartNode.specPfx`: `restartSpec`'s premises with `confStateIs csm (bootPfx γ
  k)`, `σ.b = 0`, `k < γ.bootLen ≤ σ.rcommit`, and `confAt γ a m` (`m` full). The post is `rawNodeRestarted` with
  `bpend := some k`. This is a variant, not a twin: `restartSpec` is its corollary at `k = bootLen` (`bpend :=
  none`).
- `node.ApplyConfChange.specBoot`: `bpend = some k`, the entry at index `k+1` (boot `AddNode`). The returned `cs`
  is `confStateIs cs (bootPfx γ (k+1))` (Go returns the tracker's new conf state: `ep.confState`), and `bpend :=
  if k+1 = bootLen then none else some (k+1)`. The view `nodeConfig` is unchanged. The server's `ep.confState` row
  follows the prefix until `bootLen`.
- The server's NodeStart (`NodeStart.lean`: `walSnapCS_valid`, `srvMem_restartStorage`, the RestartNode call)
  selects `specPfx` when `i < bootLen`, with `confStateIs cs (bootPfx …)` from `v3ConfStateIs D cs` plus the
  bucket's prefix (`imageRestAt`). At `σ.b = 0` the snapshot-validity disjunct is its left side.

### 2.5 NewServer's restart (`NewServerR.lean`, `NewServerRAt.lean`, `NewServerCrash.lean`; t7)

- `NewServer.specRAtK`/`bootstrapAtR` take `bootOkRP … mb` with `mb := memRec γ.boot i L`. `bootstrapAtR_of_crash`
  gains the prefix case from `.prefix` (premises from the image: `srvCrashImageAt_disk`'s split adds `i < bootLen ∧
  i ≤ σ.commit ∧ σ.b = 0`).
- `wp_proofRG`'s uses of `γ.vs = ps` and `cv.ID' ∈ ps` (the AddPeer loop, `srvRestOwn`'s allocation at
  `restModel … .mem`, the local member's reads) are generalized. Go reads of a missing local member are nil-safe
  (GC-1: `Member(id)` nil, `IsLocalMemberLearner` false, `waitLeader` loops, `MustDetectDowngrade` only for `cv ≠
  nil`), but each Lean use of `cv.ID' ∈ ps` must be found. **Risk:** `adjustTicks` (one voting member gives a
  fast-forward), whose spec may count `|γ.vs|`.
- `wp_proofArmC`'s last bullet: its `i < bootLen` part (with `σ.b = 0`) is closed by the above. It keeps `σ.commit <
  i` (`.ahead` track), `0 < σ.b < bootLen` (§1.4), and `σ.commit < bootLen` (§1.5).

## 3. Classification

| Change | Class | Why |
|---|---|---|
| `bootOkRP`, `memRec`, `restModelB` and lemmas | (a) | new definitions; `bootOkR_eq` relates them |
| `bootstrapCrashContract.prefix` | (a) | the contract is proved (`wp_proofCrashContract`, S5/S6 cores); a new conjunct is a new core case. A statement change of a proved spec that other owners consume: coordinate and record in the packet, no #50 post (etcd crash ties rule) |
| `bootClusterImageR.spec` at `i < boot.length` | **(b)** | a `?` Link law (a Go claim: the buckets are an image of the first `i` members). Post on #50, or prove it from lean's `memBucketsOk` (B1, `0033b2b682`): then it becomes a lemma, class (a) |
| `RaftCluster.Recover.spec`, `v3ConfStateIs`, `MustReadMembersFromBackend` | none | already the buckets' members / the bucket's conf state |
| `clusterImageOk_restModel` (axiom) | none if (F) | its `boot.length ≤ L'.length` premise is met past `bootLen`; with (F) no snapshot is made below it |
| raft `bpend`, `restartSpecPfx`, `ApplyConfChange.specBoot` | (a) | proved inside raft, but raft's API changes (`etc/api/raft.txt`, `etc/gen-raft-tla.py`, `etc/copy-part.py`), and its owner must review |
| transport peer set, apply thread arm, NewServer | (a) | proofs and defs; `AddPeer.spec` exists |
| image fact (F) | (a), or **(b)** for the boot-log size bound | a deployment premise or a raft first-`Ready` law |
| `.ahead`: `bootFix`, contract case, `catchUpWithBackend.specAhead` | (a) | proved specs |
| `.ahead`: `wal.Reopen.specSrv.law` / `wal.restartOk` after writes on the read handle | **(b)** | interim WAL law (impact §3.7) |
| `.ahead`: raft boot law | (a), raft API | impact §4.1; the largest raft item of that track |
| `.ahead`: B4's `srvDurLoop … (σview S σ)` tie | **(c)**/(b) | incomparable statement in B4's dist law (impact §3.3); needs review and Upamanyu |
| unsaved WAL (§1.5) | (b) | `h_walUnsavedFiles` (`?`) and the fresh arm at a non-fresh directory |

No change to a top-level statement for the prefix case: `clusterStartDCC` and `NewServer.specC`'s post name no
`σ` or membership.

## 4. Who owns what (git log, origin/lean `9806a2a3de`)

- **Upamanyu's workers (S5/S6/AR-10 graceful, branch `ar10-graceful`, active 2026-12-04):** `InvCrashImage.lean`,
  `BootRestartCore.lean`, `Spec/…/bootstrapRestartBranch.lean`, `bootClusterImageR.lean`, NewServerRAt's graceful
  side, `catchUpWithBackend`. They own C1/C2 and `.ahead`'s contract.
- **Raft:** Upamanyu (282 of about 400 commits under `Protocol/`, `InvRaftPhys`, `CCApply`); Nickolai (`pb37-s5`,
  raft callers, 2026-12-03); Joseph (trace-check, `RaftTla` copies). R1 needs Upamanyu's approval and a window free
  of `pb37`.
- **etcd-grove-03 (t7 agents):** `NewServerR.lean` (also edited by Upamanyu's soundness fix 11-29 and Nickolai's
  nomode N2 11-28), `NewServerRAt.lean`, `NewServerCrash.lean`, `wp_proofArmC`. They own S2 and S3.
- **Apply thread:** `RestReplay.lean`, `ApplyRDefs.lean`, `InvApRes.lean` were written by R2d'/restart sessions
  under 03/81 (Frans identity) and touched by Route B (Upamanyu, 11-25). `EtcdServer__applyConfChange.lean`: Route
  B (Upamanyu). Nobody is active on them, so 03 can take S1 after telling Upamanyu.
- **Transport:** `Transport__AddPeer` was written by Frans and Upamanyu (10-27/11-01) and needs no change.

New modules (`InvRestartP`, `RestModelB`) avoid conflicts. In-place edits are needed in `InvCrashImage` (one
conjunct), `RestReplay`/`ApplyRDefs` (one arm), and raft.

## 5. Staged plan (riskiest first)

| Stage | What | Owner | Sessions | Gate |
|---|---|---|---|---|
| R0 | Raft probe: how `ownRaftPhys` ties `trk` to `cfg`; whether the refinement reads a follower's `cfg` (`CfgOverlap`, `StepRInv`); whether `hasUnappliedConfChanges`' Lean spec gives the gate at `bpend` | 03 (read-only) or raft owner | 0.5 | go/no-go on R1's shape |
| R1 | Raft `bpend`: phys relation, step lemmas, `restartSpecPfx`, `ApplyConfChange.specBoot`, regenerate copies | raft owner (Upamanyu) | 4-6 | hard stop: raft API change, review |
| C1 | `memRec`, `bootOkRP`, `bootOkR_eq`; `.prefix` text; `bootClusterImageR` prefix arm (post or proof via `memBucketsOk`) | Upamanyu's S5/S6 worker with 03 | 1 | statement review |
| C2 | Core proof of `.prefix` (`prefix_of_core`) | S5/S6 worker | 1-2 | |
| S1 | `restModelB` and lemmas; apply-thread middle arm; `srvMemCover` guard; transport peer row; `applyConfChange`'s add-peer branch | 03 | 2-3 | can run in parallel with R1 |
| S2 | NewServer restart at `bootOkRP` (`wp_proofRG`, NodeStart's `specPfx` call, the AddPeer loop, `adjustTicks`) | 03 (t7) | 2-3 | after R1 and C1 |
| S3 | `wp_proofArmC`: the `i < bootLen ∧ σ.b = 0` case closed | 03 (t7) | 0.5-1 | |
| F | Image fact `σ.b = 0 ∨ bootLen ≤ σ.b` (or the recorded limitation) | 03 | 1 (+ a post if a bound is needed) | decision |
| A | `.ahead`: `bootFix`, raft boot law (3-4), `catchUpWithBackend.specAhead`, `wal.restartOk` after writes, contract case, `specRAtK` split `σ`/`σ'`, B4 tie | Upamanyu (contract, raft) and 03 | 6-9 | separate track; impact §§3-4 |

Prefix line total: 11-16 sessions. It shrinks to about 7-10 if R0 finds the refinement treats a gated node as a
plain follower.
