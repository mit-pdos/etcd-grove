# The crash image's auth row is pinned to the start state (B8 gap 1, 2026-12-11)

Question from the coordinator: why is `bkImg`'s auth row `authBucketsAt srvAuthSt0`, and what would make theorem A cover
clusters whose committed log changes auth (users, roles, `AuthEnable`)?

## (a) Why it is pinned

It is a simplification, and it is true only because of theorem A's class. No backend write path is missing.

- **Where it comes from.** `imageRestAt` (`etcdserver/InvImage.lean`) ends with `authBucketsAt srvAuthSt0 D`. `bkImg`,
  `srvCrashImageAt` and the restart's image certificate all go through it. The pin came in with no-mode N3 m5a, item 2
  (`AuthSrv.lean`'s `authStoreKit` docstring). The restart's auth-store kit takes the buckets "at the start's state"
  in mode `on`, and `authStoreKit_on` moves the boot authorities on to the history `[bootState, bump bootState]`.
- **Why it holds today.** Theorem A (`crash/EtcdBootCOff.lean`) is the first class: `d.cfg.auth = false`. Every crash
  producer and restart path assumes `ρ.rd.kv.au = false`: `MemberBoot`, `MemberBootNM`, `CompRealize`,
  `SlotRealize`, `RestartComp`, `CompFirst`, `CompImgPieces`, `CompLaws`, `SlotNewServerC/F`. The merged `kvInv`
  carries `γk.au = false → noAdminAbove γk.c0 L`. At `au = false` the off permits propose only plain requests,
  compactions, grants and revocations; the admin permits require `au = true` (STATUS, "No-mode N3 m5a"). So no auth
  entry ever commits, the auth buckets never change, and `srvAuthSt0` is the truth at every image point.
  `kvAuth_noAdmin` turns this into `kvAuth γk A = srvAuthSt0`. `bkImg_kvImgIn_fold` (`skel/MapsR.lean`) uses it.
- **Auth writes are not on an uncovered path.** Every auth write is the apply thread's, in the backend's batch
  transaction (`AuthBkHook.lean`, `authSchemaSrv`'s lend: while the writer holds the write token and its half of the
  history, the tracked auth buckets are `authBucketsAt` of the history's latest state). So the crash image covers
  the buckets physically. Only the certificate's row is pinned. The on-mode network snapshot image already tracks the
  real state: `srvImageOn` and `SnapRecvOn`'s `hauthI : authBucketsAt (kvAuth γr.kv A') …` (also `SnapApplyAuthM`,
  `SnapAuthRecover`).
- **So the real scope limit is "auth off", and it is wider than the row.** At `au = false` the model also excludes
  `UserAdd`/`RoleAdd`/`UserGrantRole` while auth is disabled. Real etcd allows these, and they are the usual way to
  set up `root` before `AuthEnable`. Fixing only `bkImg`'s row would leave theorem A's class excluding every admin
  entry.

## (b) Proposed fix and estimate

**b1: the row tracks the log** (the certificate change, about 3–5 days).

1. In `imageRestAt`, replace `authBucketsAt srvAuthSt0 D` with `authBucketsAt (kvAuth γk L) D`, at the same `L` as
   its lease and rest rows. A ledger entry comes first: `bkImg` is part of the crash skeleton's vocabulary, not a
   `Params` statement. About 176 mentions in about 30 files. Most only pass the row along; the rest are listed below.
2. **Producers** (`BackendKeep`'s `kbStep`/`kbSync`, `StopImage`, `SnapTakeRestart`, `BootRestartImg`,
   `CrashImageK*`, `KeepSlotRows`). At each commit point, take `authSchemaSrv`'s lend (`authBucketsAt st r`, with
   `st` the history's latest state) together with the apply thread's tie `st = kvAuth γk A`. The on-mode apply
   already has that tie (`SnapApplyAuthM`'s `.on` arm, `kvInvOn`). Today the producers get the row from
   `srvAuthSt0` and the absence of admin entries.
3. **Consumers.**
   - Restart: `authStoreKit`'s on-arm premise `authBucketsAt srvAuthSt0 r` becomes `authBucketsAt st r` for the
     recovered state. `authStoreKit_on` then starts the history at the recovered state instead of
     `[bootState, bump bootState]`.
   - `NewAuthStoreOn`'s initial-cache premise (the history has a state with no users) needs re-checking for a
     recovered history. The empty start state is still in it, but whether the cache invariant at restart accepts
     the empty map at a history whose latest state has users must be checked.
   - `authBucketsAt_st0_empty` and `imageRestAt_authAt` get `kvAuth` versions.
4. In the skeleton, `bkImg_kvImgIn` then gives `kvImgOf (kvFold γk A) …` directly, with no `noAdminAbove`.

b1 by itself changes no theorem's scope: theorem A stays auth-off, where `kvAuth = srvAuthSt0`.

**b2: a theorem-A class with auth on** (what "clusters whose log changes auth" needs; weeks: 2–3 by my estimate,
mostly crash-aware restart in mode `on`).

- Lift `d.cfg.auth = false` and `ρ.rd.kv.au = false` from the crash producers and the restart path listed in (a).
  The M views of `NewServer` exist since m5a, but the crash-aware member boot (`MemberBootNM`, the slot realizations)
  is written at `au = false`.
- Alternatively, let `au = false` deployments propose admin entries, so that disabled-auth user and role setup is in
  scope. That amends m5a's design (c), a coordinator-E ruling, and needs a ledger entry.

**tcb rows.**
- No axiom statement names `imageRestAt`, `bkImg`, `srvCrashImageAt`, `authStoreKit` or `authSchemaSrv`. I checked by
  grepping every `axiom` declaration's text. `NewAuthStore`'s axiom was deleted on 2026-12-10.
- Deep-fingerprint moves can still come through definitions inside invariants that axioms name (one axiom file names
  `kvInv`). I expect none from b1, but it must be measured with `tcb-report --check` before landing.
- If moves appear, the polarity is claim-more: the restart kit then admits any recovered auth state, not only the
  start's.
- b2 would move the rows of the first-class results' statements (`Hcls`'s `auth = false`). Those are premises, not
  axioms: a scope widening, reported separately.

## Gap 2 (`pre ++ A` vs `A`)

The crash producers I checked (CompRealize, SlotRealize, RestartComp, CompFirst, CompImgPieces) run at `ρ.rd.raft = ⟨_, [], W64 0⟩`, so `pre = []`. `bkImg_kvImgIn_fold` takes
`hpre : ρ.rd.raft.pre = []` and rewrites. No lemma about `pre`'s entries is needed.

## E's ruling (#92, 2026-12-11): the plan

- **S-AU** ("the deployment never commits admin (auth) requests", discharged by the m5a off permits) is a named scope
  limit of theorem A, to lift. It is in theorem A's header prose and `kveq.md`, beside S-R0/S-CH/S-C0/S-DG.
- **b1** (the image's auth row tracks `kvAuth γk L`) comes after M1 lands. It has not started.
- **b2** (theorem A with auth on, lifting S-AU) is its own milestone after M2.
- Until then, B8 discharges the auth gap with `bkImg_kvImgIn_fold`'s `noAdminAbove`, from S-AU.

## D11 (b) and S-AU (2026-12-12; ledger "the admin steps gated on S-AU's flag (β′)", E #92 7652279701)

- D11's batch-lock invariant is `Pr := if γk.au then True else srvPr`. The server's store runs the admin steps gated on
  `G := γr.kv.au = true`; at `au = false` they are vacuous, by `kvInv`'s `noAdminAbove` (S-AU), restart replay included.
- **The `au = true` branch makes no crash claim**: it sits at `Pr = True`, so nothing about the rest buckets' image is
  proved there. Lifting S-AU (b2) must move it to `srvPr`, and admin sessions write several keys, so per-write rights
  cannot meet `restImg`'s decoded arm 1 between writes. b2 needs a session-level right: (a1) the state-indexed update
  at `Unlock` in arm 1 (per-write rights kept for the boot arm), or (a2) an in-session disjunct in `restImg`; plus the
  12 admin store specs generic in `RbA`, the uber chain carrying the rights, and the per-admin-step image lemma.
  Estimate 1500-2500 lines. `isAuthStepsX_of_authInvT`'s callers at `G := True` keep their content meanwhile.
