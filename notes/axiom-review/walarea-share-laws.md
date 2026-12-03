<!-- Fresh review (2026-12-03) of ar10-rows/2026-12-03 @ c5e6ed4bb9 (with 033d1e6942): the WAL area's share returned by two "?" laws. -->
# Review: the WAL area's share in `wal.Create.specSrv` and `wal.Reopen.specSrv.law`

Verdict: **sound, with caveats** (two, neither blocking: C1 and C2 below). No Go counterexample and no
Lean proof of `False` exists. Every attack failed on resource accounting: each returned piece is one the
pre already gave up, or one that holds no resource. Lean was not run (this is a read-only review, and
whether things compile is the build's job). No index row was added to `README.md` and no row to
`notes/audit.md`, because the brief allowed this one file only.

## Target

Branch `ar10-rows/2026-12-03`, commits `033d1e6942` (Create, `wal.bootOk`) and `c5e6ed4bb9` (Reopen,
`wal.restartOk`, the images).

1. `wal.Create.specSrv` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean:67-82`). Its success post
   now also gives back `Fs.osPathS a.R a.r (own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (callKey a.R a.r) ½`.
   `bootstrapNewWAL.wp_proof` combines these with `□ walAreaOk` (`walAreaFreshA_ok`) to build `walAreaHeld h.toWalA 1`
   (`walAreaHeld_intro`, `storage/WalAreaFresh.lean:161`), and `wal.bootOk` carries it.
2. `wal.Reopen.specSrv.law` (`Proof/.../etcdserver/WalReopenLaw.lean:54-64`). Its post `wal.restartOk`
   (`WalApi.lean:908-923`, sealed) now holds `∃ qp, walAreaHeld h.toWalA qp`. The law gained the premises
   `InArea a.r a.dir "wal"` and `cleanAbsPath a.r`.

## Method

The `axiom` skill's attacks for too much ownership and for interacting triples. I traced every fraction
of the root's call permission and every copy of `walAreaRes` through these steps: the first start
(`walAreaFreshA` → `Create` → `wal.bootOk` → `srvStop.imagePart`), the graceful stop (`stop_cleanup_image`
→ `srvDiskImageAt`), and the restart (`bootstrapRestartContract` → `openWALFromSnapshot` → the Reopen law →
`wal.restartOk` → `NewServerR`'s `srvStop.imagePart`). I then checked the definitions of the pieces against
the invariants that hold their other halves.

## What the pieces are

- **`osPathS a.R a.r dq a.jr` holds no resource.** `osPathS` (`GooseLang/Ext/Fs/TreeSharedRes.lean:162`) is a
  root of `R` plus `osSpine j0 cs dq j`. For the root itself `cs = []`, and `osSpine j [] _ j' = ⌜j = j'⌝`
  (`:155-156`). Its fraction (own 1, or `qp`) is irrelevant: it can be duplicated in effect, and returning it
  creates nothing. The `∃ q, osPathS R r (own q) jr` inside `walNamesRes` (`wal/Inv.lean:2874-2888`) does not
  conflict with it either.
- **`walAreaRes a.jr` is exclusive** (`wal/CreateDefs.lean:163-170`): the program's half of the name claim
  `osNames jr N ½`, and `walSplitFrag Wn` (½ of `γnw`, whose other half is `walSplitAuth`, held by
  `walNamesRes` in the WAL invariant). Its names `N` cover every WAL name *except the registered ones* `Wn`.
  The claim on a registered (present) WAL's name is in the invariant (`nameShare`, `walNamesRes`), not in
  the program part. So `walAreaRes` cannot remove, rename or recreate the open WAL's directory `wal`.
- **`osCallPerm (callKey a.R a.r) ½`.** The root's whole permission is 1 (`walAreaFreshA`, `WalAreaFresh.lean:58-64`).

## Findings

**No unsoundness found.** Two caveats:

**C1. The Reopen law's post does not tie the share's area to `a`.** `wal.restartOk` says `∃ h, ⌜h.w = w⌝ ∗ … ∗
⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ ∃ qp, walAreaHeld h.toWalA qp`. It does not say `h.toWalA = a`, although
the law's docstring argues that it holds, and `wal.Create.specSrv` states `h.toWalA = a`. This is not a
soundness problem:
- The post is only weaker for it.
- The share and the open handle are at the same `h`, so later consumers agree with each other:
  `srvStop.imagePart` keeps it at `γrn.wal.h.toWalA`, and `stop_cleanup_image` names the image's files at
  that same area (`StopShutdown.lean:712-738`).
- An honest prover has the pieces only at `a`, so it must pick `h` over `a`.

No consumer today needs `h.toWalA = a`. **Suggested fix (optional):** add `⌜h.toWalA = a⌝` to the law's
post. This needs `wal.restartOk` to name the area, or a variant of it that does. Do it if a later row needs
to relate the restart's input area to the running WAL's area, as the first start's `srvKeepRow` did for
(B').

**C2. The crash-side placeholder is unprovable as stated.** It is not exported. `NewServer.wp_proofC`
(`NewServerCrash.lean:80-84`) supplies `srvCrashImageAt_disk`'s new premise
(`NewServerRAt.lean:179-180`) with a labelled `sorry`:

```
∀ (Hs : WalHist) (a : WalA GF), srvFilesCHA cfg.DataDir' id σ Hs D a -∗
  |={⊤}=> srvFilesCHA cfg.DataDir' id σ Hs D a ∗ ∃ qp, walAreaHeld a qp
```

From the files alone, at any `a`, this creates an exclusive `walAreaRes` and a second half of the call
permission. `srvFilesCHA` holds the files' half, and the share's half is nowhere in the crash image, so
this cannot be proved. It has to be *replaced* by the crash image carrying the share (the planned
`srvCrashRows_areaHeld`), not proved. Since a crash starts a new generation (`walHistH_crash` returns
files at `{h.toWalA with W := W'}`), the share must be the new generation's.

This is not a hole today: `wp_proofC` is not linked (`Link.lean` names no `NewServer.wp_proofC`), and the
`sorry` is listed. **Suggested fix:** keep the `sorry`, but record next to it that the premise's *form*
must change (the crash image's own share, at the post-crash area) before it can be retired.

## Checked and consistent

1. **The first start's call permission adds up to 1.** `walAreaFreshA` has 1. In layer 1's `Create.spec`
   (`Spec/.../wal/Create.lean:102-122`, proved: `Proof/.../wal/Create.lean:508`, with `sorry` only in the
   post-rename cleanup error arm), the success arm gives the open handle `walOpenWFI` ½ (a quarter for the
   handle, a quarter for the pipeline) and returns ½ to the client, together with `osPathS r qp` and
   `walAreaRes`. So the new conjunct of `specSrv` is exactly what layer 1 already returns. Before this
   change `specSrv` dropped it. After it, `walOpenedH` holds `storage.walOpen h 1`, and the share holds ½.
   `storage.walOpen` (`storage/WalRecs.lean:169-172`) is `walOpenWS` plus persistent facts. `walOpenWS_alloc`
   (`wal/HandleShared.lean:280`) takes only `walHdl`, which holds `walOpenWFI`, and no client permission. So
   the open WAL holds ½, the share holds ½, and nothing holds the full permission twice.
2. **The restart adds up to 1 too.** The image (`srvDiskImageAt`, `InvRestart.lean:372-375`) holds the files
   (`walFilesC`: `walUnlockedTok`, `osCallPerm (callKey a.R a.dir) ½`) and the share (½).
   `openWALFromSnapshot.spec` (`Spec/.../etcdserver/openWALFromSnapshot.lean:59-69`) takes both. It returns
   `walReopened` (`OpenWalDefs.lean:278-288`: `walOpenWFI`, ½ inside, plus a bare ½ and `□ walAreaOk`) and
   gives back `osPathS a.r qp ∗ walAreaRes`. The law's pre is exactly that. Its post needs `walOpenWS` from
   `walOpenWFI` (the room gap is the law's existing reason), and `walAreaHeld` from `walAreaOk` (persistent),
   `osPathS`, `walAreaRes`, the bare ½ and the new pure premises. Nothing is used twice, so the new conjunct
   adds no proof obligation beyond what the pre provides, and the law is no less satisfiable than before.
   `bootRestart.okR` (`BootRestartCore.lean:159-216`) discharges the new premises from
   `walAreaHeld_facts` (`bootstrapRestartBranch.lean:209-210, 697`), which are true of the real area.
3. **The keys agree.** The files' and handle's halves are at `callKey a.R a.dir`, and the share's at
   `callKey a.R a.r`. These are the same key under `InArea` and `RootsOk` (`callKey_eq`,
   `TreeSharedRes.lean:59`). If they were not, the permissions would stay apart, which grants less, never
   more.
4. **A second `wal.Create`, or `walAreaRes` used twice, is impossible.** `specSrv`'s pre needs
   `walAreaFreshA`: permission 1, `walUnlockedTok`, `walCrashTok`, `dirDurable` and `walAbsent a.dir`. The
   first `Create` consumes `walAbsent`, and nothing returns it. The full permission comes back only after
   `Close`, which returns the handle's ½. Even then, layer 1's `Create` commits only when the real state
   has no WAL in the directory (Go's `Exist` returns true, so `Create` takes its error arm before the
   rename). A second copy of `walAreaRes` would make `½ + ½ + ½` of `γnw`, which is invalid. Every path
   moves exactly one copy along:
   - first start: `walAreaFreshA` → `specSrv` → `wal.bootOk` → `bootOk_startK` → `srvStop.imagePart`;
   - stop: `image_inputs` → the image;
   - restart: contract → callees → law → `restartOk_startRK` → `imagePart`.

   The callees on the restart path are the probes (`RestartWalProbe.lean`), `IsDirWriteable` and
   `openWALFromSnapshot`, each of which gives the share back.
5. **Nothing can remove or rename the WAL directory while it is open.** The name `wal` is registered once
   `Create` (or `ReadAll`) commits, and its claim is then the invariant's (point 4 above, and "What the
   pieces are"). `walAreaRes` covers only unregistered names and `nm.<sfx>`, so no fs operation on `a.r/wal`
   can be proved from it. With ½ of the permission, the holder can make shared-mode calls in the area
   while the WAL runs, which the file-system model allows, and no rename (a rename needs the whole
   permission). The running server's Go code makes no such call anyway: `srvStop.keep` is sealed
   (`StopApi.lean`), and only `srvStop.image_inputs` takes the share out, at stop.
6. **The new contract premise is consumed once.** `bootstrapRestartContract` (both cases,
   `InvRestart.lean:973-1058`) takes `srvFilesCHA … a ∗ ∃ qp, walAreaHeld a qp` at a new `∀ a`. That is a
   stronger pre, so the contract is weaker. Its producer, `srvDiskImageAt`, holds the share once, at the
   files' area, from the stop. The only other source would be the crash image, and it is C2's `sorry`.
   `NewServerCanonical`'s planned `srvDiskImageAt ⊢ srvCrashImageAt` drops the share, which is fine.
7. **No exported result depends on the crash-side placeholder.** `wal.Create.specSrv` and
   `wal.Reopen.specSrv.law` are `?` hypotheses of the server `Link` (`Link.lean:4069-4073`), and
   `NewServer.wp_proofC` with its two `sorry`s is unlinked.

## Verdict

**Sound with caveats.** The strengthened posts return only resources the pre already gave up (layer 1's
proved `Create.spec` returns the same pieces), or resources that hold nothing (`osPathS` at a root). The
call permission totals exactly 1 in every state (the open handle's ½ plus the share's ½). `walAreaRes`
stays a single copy, and it cannot touch the registered WAL directory. Caveats: C1, the Reopen post does
not state `h.toWalA = a` (weaker, harmless). C2, the unlinked crash-side `sorry` wand is false in its
present form, and must be replaced by the crash image carrying the share, not proved.
