# TORN's WAL invariant and the five axioms that reach it (axiom review AX-TORN, 2026-12-07)

**Reviewed**: branch `torn-wal/2026-12-07` at `dd7cfc3c22` (Lean last changed at `b7f489a565`, whose full build
the worktree holds), against `e791c20920`. All TORN changes to the WAL invariant are taken together: `WalLay.tgt`/`.pre`,
the target in `RestEnc`/`PendStopW`/`tailStop`, `TgtPre`/`RecOfOp`/`WalAbsD.tgtPre`, `LentE`'s target and `LentTgt`/`LentOkT`,
`walPreH`/`walPreAuth`/`walPreRes`/`PreTie`, `AltOk`'s `lay0.pre = lay.pre`, `CrashTo`'s targets (inside `CrashOkW`).
The five axioms the nomention scan found (`notes/torn-wal.md`, TORN-6 "Checks"):
`bootstrap.wp_proof_dist` (`Proof/.../etcdserver/bootstrapDist.lean:152`), `bootstrap.wp_proofOne` (`bootstrapOne.lean:80`),
`bootstrap.wp_proofRestart` (`bootstrapRestart.lean:104`), `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean:91`),
`etcd_dist.Serve_dist.wp_proof` (`Proof/.../examples/etcd/dist/ServeDist.lean:120`). No statement text changed: what
changed is what `walAreaOk` means.

## Verdict

**Survives, all five.** Serve_dist claims the same or less. The four bootstrap axioms claim more, through the
`walAreaOk` their posts hand out, and the extra content is true of Go. The reason in one line: everything TORN adds
is a ghost relation (`tgt`, `pre`, the `γpre` map) chosen existentially inside the invariant, plus one physical
restriction (`tailStop`'s target). On every path these axioms cover, the physical restriction holds vacuously
(Create's zeroed tail) or is kept by proved WAL specs (Open, ReadAll/ZeroToEnd, Reopen, Discard, Create, Unsaved).
No post fixes `tgt`, `pre` or a `walPreH` element. I found no way to get two `walPreH` values for one key under one `W`,
and no way to get a `walPreH` whose value the WAL's physical state contradicts. No Go counterexample was attempted:
there is no panic-side gap to aim at (the changes add no Go behaviour claim beyond the reader-stop restriction, and
that restriction is proved at every step that can make it bite).

## 1. Where the changed definitions sit

Chain (worktree paths under `Proof/go_etcd_io/etcd/server/v3/storage/wal/` unless noted):
- `walAreaOk` (`CreateDefs.lean:119`) contains `walInv`.
- `walInv` (`Inv.lean:3304`) is `inv walN ((∃ s, walInvBody … s) ∨ crashed ∗ walCrashTok)`.
- `walInvBody` (`Inv.lean:3262`) is `∃ Ls cl n F`, with `⌜WalsOk … Ls …⌝` and `walTailsRes … Ls F`.
- `WalsOk` (`Inv.lean:90`) gives, for each WAL, `WalAbsD d lay` and `WalFullOk`.
  - `WalAbsD` (`Abs.lean:914`) holds `tailStop`, whose target is now `walTgt (oldTgt lay)` (`Abs.lean:956`),
    and `tgtPre : NoAppend → TgtPre` (`Abs.lean:973`). `TgtPre`/`RecOfOp` are at `Abs.lean:422,428`.
  - `WalFullOk` holds `CrashOkW` (`Cut.lean:132`), which holds `AltOk` (`Cut.lean:116`, `lay0.pre = lay.pre`) and
    `CrashOkA`'s `CrashTo` (targets).
- `walTailsRes` (`Inv.lean:2231`) holds `walLentRes` (`Inv.lean:1439`), which holds `LentOkT`/`LentTgt` (`Inv.lean:965-970`)
  and `walPreRes` (`Inv.lean:1369`: `∃ P, walPreAuth P ∗ ⌜PreTie P Ls⌝`, `PreTie` at `:1365`).

Every new field or ghost value is bound inside `walInvBody`'s existentials: `Ls` (and so every `lay.tgt`/`lay.pre`),
`alt` (inside `CrashOkW`), `P` (inside `walPreRes`), `M` (the lent map, entries `LentE` with target).
The one physical change is `RestEnc` (`Abs.lean:392`). Before TORN, a record the reader accepts past the torn head
was `typ = 0 ∨ RecEnc`. Now it is `typ = 0 ∨ (RecEnc ∧ T y)`, with `T = walTgt (oldTgt lay)` (an entry record, or a
member of `oldTgt lay`). **So the new invariant body implies the old one on the physical side.** The ghost side adds
constraints, and every one of them is satisfiable by `tgt = []` (`TgtPre`, `PreTie` and `LentTgt` with target `[]`
are vacuous or trivial).

How each axiom reaches `walAreaOk`:
- **Received (pre):**
  - `wal.bootRes`/`memberAreasFresh` gives `walAreaFreshA a` (`storage/WalAreaFresh.lean:57-63`: `walAreaOk` at `a.W`
    with `walAbsent a.dir`). This is the pre of `dist` (through `wal.bootResLeftD`, `etcdserver/BootLeft.lean:273`),
    `One` and `Unserved`.
  - `walAreaHeld a` and `srvFilesRTA … a` (`etcdserver/InvRestart.lean:1141,1199`) are Restart's pre.
  - `memberUpL` (`dist/MemberLessor.lean:98`) is Serve_dist's pre: the server's facts, whose stop slot keeps the WAL.
- **Given (post):**
  - `bootOk`'s `wal.bootOk` (`etcdserver/WalApi.lean:748`): `∃ h : WalH`, with `storage.walOpen h`
    (`storage/WalRecs.lean:176`, `walAreaOk` at `h.W`) and `walAreaHeld h.toWalA`. It also holds `walCrashTok (W := h.W)`.
  - `bootOkR`'s `wal.restartOk` (`WalApi.lean:908`): the same, with `walHistH h (walRestartHist Hs)`.
  - Serve_dist's post is `True`.

**An invariant is neither covariant nor contravariant in its body**, so "receives = claims less" needs one more
step. Received: the axiom's code must keep the stronger body whenever it opens the invariant. The only code on
these paths that opens the WAL invariant is the WAL's own functions, proved against the new body (WAL `Link`:
`wal.wp_Create` :2609, `wal.wp_Discard` :2277, `wal.wp_Unsaved` :2687, `wp_Open` :2367, `WAL.wp_ReadAll` :2414,
`fileutil.wp_ZeroToEnd*` :991-1004; server: `wal.Reopen.specSrv.law_holds`, `wp_bootstrapWALFromSnapshotTorn`), all
built at `b7f489a565` with no `sorry` in the WAL `Link`. Given: the post asserts that an invariant with the new body
exists at `h.W`. The faithful witness is `h.W = a.W` (the pre's area), and the proved steps above keep its state.

## 2. Per axiom

### `bootstrap.wp_proofOne`, `bootstrap.wp_proofUnserved`: more, but true
- Pre: `walAreaFreshA a` (no WAL in `a.dir`). Post: `wal.bootOk`'s fresh WAL.
- Go path: `wal.Exist` is false, the first-start branch runs, `wal.Create`, no `Save` before `bootstrap` returns.
- Post's layout: `wal.wp_Create` (proved) builds it through `walTailsRes_create`, whose premise is
  `hnt : oldTgt lay = []` (`CreateAuLemmas.lean:206`). Create's layout has `tgt = []`, `pre = []` and F-Z.
- The new content of the post is then all trivial:
  - `tailStop`: zeros, so `pendStopW_zeros` holds at any target.
  - `TgtPre`: no record of `tgt` to constrain.
  - `PreTie`: holds without an element for `dir`, since `oldTgt = []`.
  - `LentTgt`: any lent token's `t = []`.
  - `AltOk`: no cut is pending.
- `bootstrap.wp_proofOne` is moreover `bootstrap.specOne_of_spec` (`BootOneDefs.lean:29`) of the linked `wp_bootstrap`
  (server `Link.lean:4519`), modulo `links_pending`'s hypotheses. Its WAL content is re-checked against the new body
  at every build.

### `bootstrap.wp_proof_dist`: more, but true
- As above. Its pre `bootResLeftD` adds the first-start leftovers: a blank WAL, `walNoSaveD` (`d.H = []`), with
  the clean-incarnation token, possibly after a crash.
- The new content stays trivial on that path.
  - The blank WAL's crash happened under a proved crash step (`walCrashCl`), at `NoAppend` and F-Z: the next
    layout's `tgt` is `crashTgtR = oldTgt lay = []`.
  - Go then `Discard`s it (`wal.wp_Discard`: the layout is deleted, `preMono_delete`) and `Create`s a new one (as above).
  - A `γpre` element the crash left for `dir` (`P0 = Ls'.fmap pre`, `Crash.lean:85-89`) stays in `walPreAuth`. That is
    harmless: `PreTie` constrains only layouts with `oldTgt ≠ []`, and the new layout has `oldTgt = []`.
  - Only a crash sets a non-empty `tgt` (`crashLay`, `CrashPure.lean:52-62`; `Create` and cuts give `[]`), and a crash
    starts a new `W'` with a fresh `γpre`. So no layout with a target exists in the generation the post describes.

### `bootstrap.wp_proofRestart`: more, but true
- Pre: `srvFilesRTA … a` (files maybe torn) and `walAreaHeld a`. The torn case is **received**: a layout with
  `oldTgt ≠ []` may be in the pre's invariant, and its stronger `tailStop` and `TgtPre` restrict which pre-states the
  axiom covers.
- Post: `wal.restartOk` at `∃ h`, holding `walHistH h (walRestartHist Hs)`, the reopened handle, and `walAreaHeld h.toWalA`.
- Go path, on the WAL: `wal.Open`, then `ReadAll` (`ZeroToEnd` on a torn tail restores F-Z before any append), then
  maybe `RecordSnapshotDrop` (an append: `NoAppend` turns false, so `tgtPre` is vacuous afterwards), then `Reopen`.
  Each step has a proved spec against the new body.
- **The statement is implied by a linked theorem**: `wp_bootstrapRestartContract : bootstrap.specRestartContract`
  (server `Link.lean:4547`; `specRestartContract` is `abbrev … := bootstrap.specRestart`, `Spec/.../bootstrapRestart.lean:70`),
  over `wp_bootstrapRestartBranchT`/`RecoverT` and the `links_pending` hypotheses. So whatever `walAreaOk` now
  means, the axiom is a theorem modulo those hypotheses, re-checked at `b7f489a565`.
- Two of those hypotheses reach the same invariant: `h_tornLaw` (`wal.ValidSnapshotEntries.tornLaw`,
  `Spec/.../ValidSnapshotEntriesTorn.lean:75`: `walFilesRT`, `walAreaHeld`, `walFilesTorn`) and `h_wal_Create_Srv`
  (`walAreaFreshA`). They are hypotheses, not axioms, so they are outside the scan. Both receive and return the area
  unchanged, and TORN's step 5 is what aims to discharge `tornLaw`. Neither makes a new claim the proved steps do not.

### `etcd_dist.Serve_dist.wp_proof`: same or less
- `walAreaOk` is reached only through `memberUpL` in the pre. The post is `True`, and forked threads give nothing back.
- `Serve`'s code (the gRPC server and handlers) never opens the WAL invariant. The WAL is written by the raft loop
  `Start` started (proved). The handlers' interaction with the server is that of the in-process
  `etcdstart.Serve.wp_proof`, proved against the same `memberUpL` and rebuilt over the new body.
- So the stronger pre only narrows the states covered.

## 3. The three specific attacks

**(a) A `walPreH dir H0` whose `H0` is not the WAL's real pre-crash history.**
- `walPreH` is obtainable only by opening the invariant (`walTailsRes_preGet`, `Inv.lean:2400`). It returns
  `∃ H0, walPreH dir H0 ∗ ⌜oldTgt lay ≠ [] → H0 = lay.pre⌝`. Or it comes from the crash export (`walCrashPre`, `Crash.lean:85`),
  which gives `H0 = lay.pre ∨ H0 = dd.H` at the old generation's state, at the next generation's `W'`.
- **On the axioms' posts**, every WAL layout in the described generation has `oldTgt = []` (Create's), or is a crash
  layout the proved crash set (`crashPre`, `CrashPure.lean:67`). In the first case the implication is vacuous, so the
  client learns nothing about `H0`: an arbitrary `H0` (e.g. `[]`) is harmless.
- `walPreH`'s only consumer, `ValidSnapshotEntries`' torn disjunct, uses `H0` only through `TornQ`
  (`VseTorn.lean:418`). `TornQ` requires `oldTgt lay ≠ []`, so an unconstrained `H0` constrains no returned list.
- **An axiom that creates or re-opens a WAL** (`Create` on the first start, `Reopen` on the restart) gives a layout at
  `tgt = []`. It does not give `walPreH` itself (the scan: no axiom mentions `walPreH`). The posts' `h.W` is
  existential: the axiom chooses it and the client cannot. A client argument must hold for every `h.W`, and its only
  guaranteed fact about `γpre` is `PreTie` of the layouts the post's fragments describe, which are `tgt = []`.
- Result: no attack.

**(b) Two `H0`s for one `dir`, so agreement gives `False`.**
- Within one `W`, all `walPreH (W := W)` elements come from the one authority `walPreAuth P` (`ghostMapAuth W.γpre 1 P`,
  `Ghost.lean:977`), held exclusively inside the invariant. New elements are inserted only for an absent key
  (`walPreAuth_get`). A proof cannot allocate under `W.γpre` without opening the invariant, and then it is bound by
  the authority. So `walPreH_agree` (`Ghost.lean:968`) can never be fed two different values for one key.
- Keyed by `dir` without incarnation: the one case where that could matter is a WAL discarded and re-created in the
  same generation. The element then names the boot WAL's `pre`. The new layout has `oldTgt = []`, so `PreTie` does not
  require the element to equal its `pre`, and any later step that tried to give it a target would be stuck at
  `PreTie`, never unsound. The note records this deviation (`notes/torn-wal.md`, step 3) and the guard
  (`TornQ`/`os ≠ []`) that makes it harmless.
- Across generations, the crash allocates a fresh `γpre` in `W'` (`walGhost_init` with `P0`), so there is no
  cross-generation agreement to break.
- Across the posts' existential `h.W` and the pre's `a.W`: different `γpre`, and no law relates them.
- Result: no attack.

**(c) Do `TgtPre`/`RecOfOp`/`LentTgt` constrain values the posts fix?**
- No post fixes `lay.tgt`, `lay.pre`, `alt` or `P`. What the posts fix are the history (`walHistH`: `d.H`), the
  handle's fragments, and the area.
  - The lent tokens a handle holds name their target existentially (`walTailPE`/`walTailPO`: `∃ t, walLentTokT … t`).
  - `RecOfOp`'s state `P = walLastHS (d.H…)` is determined by `d.H`. But `TgtPre` is quantified over `y ∈ lay.tgt`, so
    with the posts' `tgt = []` it does not bite.
- For a fixed `d.H` the conjunct is always satisfiable by the existential choice. It is forced to bite only where
  physical bytes past a torn head hold non-entry records. That happens only in a crash layout, in the restart's
  **pre**, and there it is the proved crash's content (`crashTo_start`, `lastSegRecs_suffix`).
- Result: harmless.

## 4. Is the physical restriction true of Go?

The new `RestEnc` target says: after a crash, a record the reader accepts past the torn head is
- an entry record,
- a type-0 record, or
- a record of an operation of the pre-crash history past the image's prefix (`TgtPre`).

None of the five axioms establishes this. The WAL's proved crash step does (`crashTo_start`), over the file extension's
trusted crash semantics (`GooseLang/Ext/Fs`, the stock-ext4 configuration). In Go terms: the bytes past the frames the next
generation finds are either bytes the previous generation `pwrite`d (its ops' frames, a suffix of the last segment's
records) or bytes that were already there (the old tail, carried as `oldTgt`); ext4 invents no non-zero records.
The axioms only receive this (Restart's pre) or hand out layouts where it is vacuous (Create's zeros, ZeroToEnd's).

## 5. Not tried, and side notes

- No Go program was written. The change adds no Go-visible claim to any axiom's statement beyond what proved specs
  give on the axioms' own paths, so there was no panic to aim for.
- **Pre-existing, not TORN's**: `wal.bootOk` and `wal.restartOk` existentially quantify `h : WalH`, so the post
  does not tie `h.W` to the pre's `a.W` (`WalApi.lean:734` says so). A client may then hold two `walInv`s for one
  area. Both use namespace `walN`, so they cannot be opened together, and I found no derivation of `False`. This
  is unchanged by TORN, and outside this review.
- The pending hypotheses `h_tornLaw` and `h_wal_Create_Srv` reach the same invariant (§2, Restart). They are outside
  the axiom scan, and they should be rechecked if TORN step 5 changes their statements.
