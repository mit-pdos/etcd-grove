# d6 a3 de-risk: lemma 3a and the image sources (scratch-d6-3a aefabec4e8, not landed)

Lemma 3a does not close. As the draft states it, it is false. Binding `S` to the saved data makes it true of every reachable state, but it still can't be proved over today's protocol. I proved the mvcc lemma coordinator-E prefers, but it closes 3a only with an image of the saved data taken at the save, and the hook can't produce that image.

The scratch file is `/shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/mvcc/ScratchImageDet.lean`, committed as `aefabec4e8` on `scratch-d6-3a/2026-12-08`. It builds with no `sorry`. The worktree is back on `d6-a3/2026-12-08`. I found no bugs in the Go code.

## 1. Lemma 3a: does not close

**What `mvccImage` constrains.** `snap.imageOk D L c u` fixes the length of `L`. Its last revision is the maximum of three values read off `D`: the Key bucket's last revision, and the fin and sched compaction records. It is a real image of `L` cut at `c`, not just of `L`'s KV model. Two logs with the same KV model are equal logs, because mvcc's log only grows by non-empty revisions (`reach_shape`), so entries with no KV effect add nothing.

**Proved (scratch):**
- `imageOk_length`: two images in one `D` have logs of the same length.
- `imageOk_prefix_eq`: if `L <+: L'` and `D` is an image of both, then `L = L'`.

**Why the draft's statement is false.** Counterexample:
1. A save at `k` records `L`.
2. Entry `i > k`, a KV put, is applied. mvcc's End makes both commit steps before `tx.Unlock`.
3. The pending count stays below the batch limit, so the Unlock doesn't commit and no hook runs.
4. The lock's next holder (lessor, compaction, the next entry) has `obsInX` at the current `S` with `ci S = k` and `mvccImage S (L ++ [[put]])`, and `srvSavedAt γr k L` is still in hand.

`imageOk_length` then refutes `mvccImage S L`.

**With `S` bound to the saved data.** `kbIcLaw` quantifies over every `obsInX`, so the proof must refute `□ Hk S` in the state above. That needs a fact about the saved data's Key bucket at the save: `imageOk S L`, or the weaker "`L.length - 1` equals the bucket's last revision raised to the records". The hook can't mint either one:
- it holds only `Pk` and `batchLocked`, not `mvccW` or the views;
- in an Unlock-window commit, `W` only comes back from the caller's wand after the hook, once the read transaction is reset.

**The flag fallback alone doesn't close it either.** A "saved, not since written" flag works at clean states. At dirty states (the counterexample above), `kbIcLaw` must still produce `IC` given a persistent `□ Hk S`, and it can't. What would close it (design B):
- `Hk` one-shot: owned, not `□`, in `certK`'s left disjunct, and consumed by `certK_get`. This is a backend text change, and the 27 axioms that reach `kbIcLaw`/`BMode` would need re-review.
- A flag, `ghostVar` halves in `Pk` and in `winTieInv`. The hook sets it to clean `(k, σ.log)`; `au_end_tie` sets it to dirty at a KV bump or compaction.
- Evidence of mutual exclusion at the bump, so that the bump can't fire while a hook's `Hk` is outstanding. Either mvcc's commit AU is lent the lock resource `P` (an mvcc Spec change), or the hook takes the per-entry window token.
- B2's `kvNxAt` (`γs.ix`), so that the clean log is `kvModel` of the prefix at `mm.1`.

## 2. Sources for the other parts of `bkImg`

The rest buckets, `bkTermRow` and `confRowW` are pure facts about `S` itself. Minted into `□ Hk S` at the save, they stay true for good: the dirty-window problem is specific to the KV image.

| Part | Status | Source |
|---|---|---|
| stored index, term key | available in `kbIcLaw` today, no `Hk` needed | `Pk`'s `metaTMR` (`hkOwn` agreement, `metaIs S mm`) |
| `bkTermRow A S` | available today | `metaTMR`'s `□ srvCIPair cl mm.1 mm.2` plus Log Matching with `srvRLogLb A` (CIPairLog has the converse; this direction is ~30 lines) |
| rest buckets (`bkRestAtNAL`, `authBucketsAt`) — (b) | does not close today | see below |
| `confAt cl i m` | derivable | `srvRLogLb` plus raft's `confAt_noConf`/`confAt_decided`/`confAt_skipped` |
| `confRowW` — (b) | does not close without a spec change | see below |
| `crevOf ρo.kv A` vs `crevOk` — (c) | does not close alone | see below |

**Rest buckets, (b).** The hook knows `st.S` exactly, but nothing ties the tracked buckets (`γ.rbk`) to `restModel` at an index. A record minted at `writes_done` doesn't work: `writes_done` fires in `Q' ={⊤}=∗ P ∗ Post`, before the entry's writes. The record has to be minted after the writes (the save itself, or the next entry's post-lock hook), from the rest writers' rows (lessor, membership, `AuthRealInv`). This needs a new server invariant. Its value would be a persistent `restAt γA k R` that the hook reads into `Hk`.

**`confRowW`, (b).** The confState key is written by the hook after the save, from `BackendHooks.confState`, and `csInv` holds only `csOkN`. Closing it needs this spec change. I did not write it into any file.
- `isBackendHooks bh ix lg Ψ` with `csInv bh Ψ := ∃ cs d, hF "confState" bh ↦ cs ∗ hF "confStateDirty" bh ↦ d ∗ csOkN csIdMax cs ∗ □ Ψ cs`.
- `SetConfState.spec` takes `□ Ψ cs` in its pre.
- The server's instance: `Ψ cs := ∃ m j, ⌜∀ c, csIs cs c → confStateIs c m⌝ ∗ confAt cl j m`, plus a per-entry row in `consInv` that relates `j` to `p`/`ci`, so that at a save of `k` the stored value is the conf at `k` or `k+1`.
- Then `srvHk`'s `∀ vb` conjunct becomes `vb = encode cs`, and `confRowW` follows.

**`crevOf`, (c).** A tie `σ.crev = crevOf γk A` in `kvStoreInv`, on `kvNx`'s witness `A`, is plausible. It costs:
- `auCompact`'s builder extending the witness to `A ++ [compaction entry]` (the compaction entry has no KV effect, so `kvModel` is unchanged and `crevOf` advances);
- the same B2 index tie;
- the same 3a issue (`A` must be the prefix at `mm.1`), so the flag must also record `crev`.

Weakening `bkImg` to `crevOk` is only an option. `srvCrashImageAtK`, `NewServerR*`, `SnapApplyWalk` and `ImageOn` consume `crevOf` equalities (there are ~150 `crevOf` uses), and it touches lease-timing's G2. Not recommended.

## 3. No smaller certificate

`srvICF`'s only real consumer after a crash is `CrashImageKRFHolds` (around line 590). It unfolds `bkImgAny`, and through `imageRowsK` it fills every row of `srvCrashImageAtK`: the KV image at `crevOf`, `imageRestAt`, the pair, `confAt` and `confRowW`. That is the boot proof's input. `srvKB`, `RecPreK` and `KBStep` (`srvKBWF_step`/`_sync`) only pass `bkImgAny` along, plus the index floor. Weakening it moves the obligation into the restart proof; it doesn't remove it.

## Recommended plan

1. Mint the S-intrinsic parts in `srvHk` at the save (`bkTermRow`, stored index and term, `confAt`): about 150 lines, no spec change.
2. Rest buckets: a new `restAt` per-index invariant, minted after the writes, about 400–600 lines across the rest writers. Or a hook-side read of their rows, if the lessor, membership and auth invariants can be opened at mask ⊤ (I haven't checked).
3. `confRowW`: the `SetConfState`/`csInv` Ψ change plus the `consInv` row, about 200–300 lines. Spec change: needs E's OK and an axiom scan.
4. KV image (3a) by design B:

   | Piece | Est. lines |
   |---|---|
   | B2 `kvNxAt` via `WinTie` (`notes/etcd-dist-d6.md` ~4340) | 300–500 |
   | the flag in `winTieInv`/`Pk` | ~300 |
   | owned-`Hk` change in the backend (`certK`, `kbIcLaw`, `unsafeCommit`, `CommitK`) | 200–300 |
   | bump-time exclusion (lending `P` is an mvcc Spec change) | open: needs a decision first |

   The `crevOf` tie rides on the same flag and index (about 150 lines more).

The proved determinism lemma becomes useful only if a save-time image ever becomes available, for example by giving the hook `W` outside windows and handling window commits differently. As things stand, 3a, (b) and (c) are all open, and the deciding question is the bump-time exclusion in step 4.