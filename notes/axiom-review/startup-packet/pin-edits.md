# The Perennial pin `9d4e66fab` and the unlanded branches

The pin landed first (`lean` 1d76c19bb90). What each step then needs besides `LANDING.md`'s routine. "The branch" is the branch being landed, "lean" what is landed
already, whichever is git's "ours" (`side.py branch|lean`). Files here: `pin_edits.py`, `pin_http1_link.py`, `parse_header.py`, `pin-http1.patch`, `pin-stdlog.patch`.

## Every step
At point 3 of the routine (conflicts resolved, generators not run yet), from the worktree: `python3 .../landing/pin_edits.py`. It renames
`time.ParseDuration.spec` to `time.ParseDuration.specText` in the files the branch adds or replaces (the old name is Perennial's now, with another
statement), and deletes `Spec/bytes/{Buffer__Cap,IndexByte}.lean` if the merge brought them back. Idempotent; it prints what is left to do by hand.
Then the generators in the routine's order: package and boot tables conflict or go stale in every step that adds a package (`bytes` imports `internal/bytealg`).
Take the pin's `lakefile.toml` and `lake-manifest.json` always.

## By step

| Step | Branch | Files | Edit |
|---|---|---|---|
| 1 to 4 | notes, logger, listenconfig, serve-fix | none | |
| 5 | p2-su-errlog | `etc/StdLogCheck.lean`, `etc/stdlog-check.py`, `etc/stdlog-tests/StdLogTests.lean`, `etc/stdlog-pins.txt` | After the two docstring patches: `patch -p1 < pin-stdlog.patch`, then `etc/stdlog-check.py --write-pins`. Five pins change: `Proof/log/Base.lean`, `Spec/log/{New,Logger__SetOutput,Logger__SetPrefix,Logger__SetFlags}.lean`; read them, no other may. |
| 6 | p2-su-cfg | `etcdmain/ParseLinked.lean` | Header conflict. The branch's side, but "functions Perennial does not translate at this pin (`strings.ToUpper`, `strings.ReplaceAll`, `time.ParseDuration`, `slices.Compact`)" is false for the first three: they are proved in Perennial, only not linked here. `parse_header.py` writes the true sentence (at every step from 6 on: `net.ParseIP` leaves it at step 7) |
| 6 | p2-su-cfg | `etcdmain/{ParseLinked,ParseGetLoggerLinked,StartLinked}.lean` | rename (`pin_edits.py`) |
| 7 | p2-su-parseip | `etcdmain/ParseLinked.lean` | the same conflict as in `LANDING.md`; the kept side has `specText` |
| 8, 9 | mlaw, rest | none | |
| 10 | p2-su-start | `embed/configureClientListeners.lean` | Not the pin but step 5b, which weakens a premise of `transport.NewListenerWithOpts.spec`: `patch -p1 < start-timeouts.patch` (one line). Without it the tree does not build |
| 10 | p2-su-start | `etcdmain/{ParseLinked,StartEtcdLinked}.lean`, `crash/m1/EtcdMainLinked.lean` | rename. After `side.py branch`, not before |
| 11 | p2-su-batch | `EtcdMainLinked.lean` | rename, after `git checkout 660516580d6 -- <file>` (that version has the old name) |
| 12 | p2-su-close | `StartEtcdLinked.lean`, `EtcdMainLinked.lean` | rename, after `side.py branch` |
| 13, 14 | v3c, lisnone | none | |
| 15 | p2-su-http1 | `etc/gen-link.py`, `etc/link-lean-first-cmux.txt` | Conflicts. `side.py branch` on both, that is **the conflicting hunks only**, then `pin_http1_link.py`. The whole file from the branch would lose what landed before it, such as step 5b's `Net.Proof.net.ListenConfig__Listen` in the `--transport` imports of `etc/gen-link.py`. The script leaves no `Spec.bytes.Buffer__Cap`, no `h_Buffer_Cap`; `Perennial.Proof.strings.Link` stays |
| 15 | | `cmux/Link.lean` | Conflict, generated: `etc/gen-link.py --cmux > T && cp T Proof/github_com/soheilhy/cmux/Link.lean` (it prints; never redirect onto the file itself) |
| 15 | | `Proof/bufio/{Reader__ReadSlice,ReadLineLinked}.lean`, `cmux/HTTP1Linked.lean` | `patch -p1 < pin-http1.patch`: `bytes.IndexByte` from Perennial, no `h_IndexByte` left |
| 15 | | `notes/decisions.md` | Conflict in cmux's entry: `side.py branch` (the hunk only), then `http1_decisions.py`: "until its pin `9d4e66fab`" where it says that Perennial does not translate `Buffer.Cap` and `bytes.IndexByte` (the replay's tree lacks this sentence) |
| 16 | p2-su-maininit | none beyond the routine | |
| 17 to 19 | omit, omit2, etaxioms | none | |
| any | p2-su-envis, httpproxy, preface | none | |

If 15 to 18 go before 11, nothing here changes: each edit goes with its own branch.

## `log.New`
No branch needs a proof changed: `log.New`'s post is stronger, and the users drop the logger's memory. Only `etc/stdlog-check.py` (step 5).

## Can wait, after step 12
Perennial's specs discharge five hypotheses: `lastIndexByte`, `toUpper`, `replaceAll`, `multiWriter`, `parseDuration` of `EtcdMainLinked` and the same ones in
`ParseLinked`, `ParseGetLoggerLinked`, `StartLinked`, `StartEtcdLinked`. The fifth is `time.ParseDuration.wp_proofText _root_.Perennial.time.wp_ParseDuration`, on `lean`
with the pin. The other four proofs are at the end of `Proof/StdPinLinked.lean` on the local branch `p2-su-perennial-trial-a` (its first part, `ParseDuration`, is
not needed any more). Then the rows `io.MultiWriter`, `bytes.IndexByte` and `log.New(io.Discard, ...)` of `notes/perennial-changes.md` close, where a branch added them.

## How this was checked
The joint head of the landing trial at aa52c366f03 (all 19 steps, then envis, httpproxy, preface) merged into the pin's branch, with the edits above and the
generators: branch `p2-perennial-9d4e-joint/2026-12-25` (ffcc95ee445, local, never to land). Full build passes (86581 jobs), `stdlog-check.py` passes there, and so do
`tier-check`, `omitted-inits` and `gen-init --check`. The steps were built one by one afterwards, on `lean` 1d76c19bb90 (`LANDING.md`, `ROWS.md`). Merging `lean` into the
branches also conflicts in `etc/tcb-baseline.txt` and the collections: that comes from what landed on `lean` since the trial's base, not from the pin, which moves no row.
In that trial those files took the branch's side only to build: do not copy them from it.

## Step 5b, p2-su-timeoutconn (cd9c332f86a)
Nothing beyond `LANDING.md`: after step 5 its merge has no conflict. It moves the etcd pin; every later step takes that pin. Rows: `ROWS-timeoutconn.md`.
