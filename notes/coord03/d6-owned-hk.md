# d6: owned Hk and the window token (read-only at d6-a3 8a5ca25156)

**Q-owned and Q-token: answers (branch d6-a3, read-only; nothing built)**

Short version: an owned `Hk` does avoid D1, but only after B2's link (step a5) lands. You don't need an mvcc Spec change. The exclusion comes from `token γ.pend`, which is already in `Pk`. A law "at the hook's post state, in the committing thread" can be proved from what that thread holds, plus one owned `Hk`.

**Q-owned.** Paths below are relative to `/shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/`.

1. **`S` can't move.** From the hook (`storage/backend/batchTxBuffered__unsafeCommit.lean:143`/`161`) to `hBC` (`:291`/`:418`, inside which `certK_get` runs), `st'` is fixed and the batch lock is held. The frame `certK` splits is `obsInX … st'.S` (`:272-281`, `:290`/`:417`), so it is exactly the hook's post state.

2. **What can move.** The store's log `σ.log` moves only in `au_end_tie`'s commit step (`etcdserver/WinTie.lean:493-503`). That step takes the apply thread's `wStQ ¼` and `winTok`, not the lock. `au_compact` (`etcdserver/KVStoreCore.lean:707-712`) moves only `σ.crev` and `γs.cr`. So today nothing in the logic stops a bump between the hook and `certK_get`.

3. **Does the image law read `σ.log` at `certK_get`?** Yes. `srvIcKV` goes through `mvccImage_commitE` (`Spec/.../mvcc/EtcdBackend.lean:415-427`), which reads `σ` in `kvsN` and gives `σ.pending = none` plus `mvccImage S σ.log σ.crev`. The other law, `mvccImage_commit` (`:397-401`), is σ-free: from `W` and the views it gives `∃ L c u, □ mvccImage S L c u ∗ mvccStLb`, a fact about `S` only. But nobody can mint "`S` is an image of the saved log" at the save. The hook's pre is only `batchLocked ∗ Pk ∗ hookPre ∗ payIn` (`storage/backend/InvBackend.lean:1611-1620`), so it has no `W` and no views.

4. **Does the committing thread get `W` back before `certK_get`?** Yes, in both cases:
   - Outside a window, `W` is in the pre all along (Spec `batchTxBuffered__unsafeCommit.lean:50`).
   - In a window, the caller's wand is applied at `rtCm_prep` (proof `:251-252`). That is after `readTx.reset` (`:229`) and before `obsInX_of_lock` (`:290`).

   So minting "after the hook, before `certK_get`" happens at `kbIcLaw` itself: it already runs there with `W`, the views and `Pk`. No separate mint point is needed and no flag on `σ.log` is needed.

5. **Why `kbIcLaw` still fails as stated.** It quantifies over every `obsInX` (`InvBackend.lean:2190-2193`). That includes the dirty states between `writes_done` and the next save, where the stored index `mi` is below `eff` (`etcdserver/SrvIcLaw.lean:14-21`). There, the image law's conclusion (`IC`) is genuinely false, so a premise is unavoidable. This is a backend text change.

**Owned `Hk` without D1 (the decisive question).**
- **The token blocks the bump.** The server's `Pk` (`batchLockInv`, `etcdserver/InvApply.lean:716-718`) holds `token γ.pend`. The committing thread holds `Pk` from the hook (`wp_join`, `:124`) to `certK_get` (`obsInX` contains `Pk`). An entry can only go in flight by depositing that token (`hook_set_au`, `:788-795`; `flightInv`, `:196-199`).
- **B2 makes the bump need the in-flight state.** The link `ixLinkAt` keeps an eighth of the KV mirror in `consInv` (`etcdserver/SrvLink.lean:149-154`). It allows the prefix end `p+1` only when `pending = true` (`ixLinkOk`, `:142-144`). After a5, `au_end_tie` must update that eighth, so a bump requires an entry in flight, which is impossible while the committer holds the token. So `σ.log` at `certK_get` equals `σ.log` at the hook, with no mvcc change.
- **The stored index stays in range.** While `Pk` is held, `mi` is fixed (only the `Pk` holder's mirror half moves it), `eff` is fixed (`writes_done` needs `pending`, `:1233`), and `p` only grows. So the save's `mi ∈ [eff,p]` (`commitOk`, `:1322`, from `commit_save_au`, `:1516`) still holds at `certK_get`.
- **What `Hk` is for.** `Hk` only has to rule out the dirty states. It does not carry an image or a log.
  - Take `Hk S := ghostVar γh ½ (some …)`. The other half lives in `consInvAt` with the fact "`γh = some → mi ∈ [eff,p] ∧ ¬pending ∧ ci S = mi`".
  - `commit_save_au` mints it.
  - `kbIcLaw` consumes it and resets the flag. It must open `applyN` at mask `(⊤\db.ns)\cmtN`; I believe those names are disjoint but didn't check.
  - Nothing may leak `Hk`: in crash mode every path from the hook reaches `certK_get` (`:291`, `:418`), otherwise `hook_set_au` gets stuck.
- **Is the law provable from what the thread holds?** Yes. It holds `W`, `viewAtD`, `dlsOwn` and `fkdOwn` (in `obsInX`); `Pk` (token, mirror half, `srvRow`/`srvShareQ`); `kvsN` and `mvccN` at `kbIcLaw`'s mask (as `SrvIcLaw` does already); `applyN`; and `Hk`. The only thing threaded from the hook is `Hk`. That is d6-hk-text §2 with `□ Hk` replaced by an owned `Hk`, and the 27-axiom re-review still applies.

**Remaining gaps (not D1).**
- **(i)** The law needs the KV model to be the same for every prefix ending in `[eff,p]`, to get from the link's end to `mi`. `ixLinkOk` doesn't give that today. It needs a persistent row for each skipped entry saying its KV step is the identity (from `skipId`'s/`relink`'s `R`), an estimated ~100 lines.
- **(ii)** `au_restore_tie` (`WinTie.lean:652`), `ci_swap` and the retired-names commit (`Close`) need their own case.
- **(iii)** `srvLink` is not wired in yet: `InvServer.lean:88` says every user is at `TLink.triv` "until step a5".

**Q-token.**
- `winTok` is the apply thread's ½ of `γt.w`; the other ½ is in `winTieInv` (`WinTie.lean:397`, `:411`). It is a private resource of the apply thread's AU, not stored anywhere shared, so the hook can't take it.
- Commits run hooks with no apply-thread cooperation: the timer commit in the `backend.run` goroutine, `ForceCommit` from other threads, and an `Unlock` by the lessor, compactor, auth or membership at the batch limit.
- `commit_save_au` needs only `Pk`'s token, the mirror half and `applyRegd` (`InvApply.lean:1516-1524`). The hook never needs the apply thread.
- A scheme where the apply thread deposits `winTok` when idle fails. The apply thread has no evidence of the lock at the AU, so it may take the token back and then block physically while a timer commit runs.
- So Q-token doesn't work, and it isn't needed: `token γ.pend` plus B2's link is the exclusion.

**Cheapest closing path.**
1. Land a5 (`srvLink` in `consInv`). Extend `au_end_tie` to update the link's eighth, which requires the apply thread's `applyThread` half at `pending = true`. Add the identity row from gap (i). Estimate: the de-risk's 300–500 lines.
2. Do the owned-`Hk` backend change per d6-hk-text, minus `□`, with `Hk` as the `consInv` flag half above. Estimate about 700 lines, plus about 100 for the flag in `consInvAt` and its steps (`commit_save_au` sets it, `kbIcLaw` resets it, `hook_set_au` and `writes_done` keep it).
3. Prove `kbIcLaw_srvImgK` at `certK_get` with these steps:
   - The token rules out `pending`.
   - The link gives `σ.log = kvModel A`, with the prefix end in `[eff,p]`.
   - The flag gives `mi ∈ [eff,p]`.
   - `mvccImage_commitE` gives `mvccImage S σ.log`.
   
   Neither the de-risk's determinism lemma nor `srvSavedAt` is needed.

D1 and lending `P` in mvcc's Spec can be dropped. Gaps (i) and (ii), and rows (b) and (c) of the de-risk report, are still open.

### Critical Files for Implementation
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__unsafeCommit.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBackend.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/InvApply.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvLink.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/WinTie.lean