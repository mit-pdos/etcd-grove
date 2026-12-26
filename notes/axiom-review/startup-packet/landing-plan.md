# Landing the real start-up branches (p2-su-*), 2026-12-25

Replayed on `lean` 1d76c19bb90 (Perennial pin 9d4e66fab in) on the branch `p2-su-landtrial3/2026-12-25`, never to land; one merge commit per step. Two earlier trials,
on f080e8b0796 and 41231e0787b with the old pin, are superseded. The scripts are in this directory (`/shared/tmp/ps2/realmain/landing/`).

- `APPROVALS.md`: who approved what, and what each branch still waits for. It wins over the table below.
- `PIN-EDITS.md`: what each step needs besides this file because the Perennial pin moved.
- `ROWS.md`: the trust rows of each step, and how they differ from its request.
- `TEXT-EDITS.md`: the sentences and "not approved" marks to change, by step.
- `CELLS.md`: step 5c, and the further conflicts and `cells-N.patch` of steps 6, 9, 10, 11 and 16. REQUIRED: without them steps 9 and later land specs whose
  preconditions contradict each other (`rafthttp`'s timeouts). The replay with them: `p2-su-landcells/2026-12-25`, e7e5a5b245c.

**The sides.** `lean` is what is landed already, the branch is what is being landed. Landing day merges `lean` INTO the branch, so there git's "ours" is the branch. The replay merged the
other way round. Nothing below says "ours" or "theirs": `side.py branch|lean FILE...` resolves every conflict hunk of a file by that side and keeps what git merged outside the
hunks. Never take a whole file by a side (`git checkout --ours`) unless it is generated.

## The routine for every step
1. In the branch's own worktree, merge `lean`. `rerere` is on in this repository and knows the resolutions of the old-pin trials: `git -c rerere.enabled=false merge ...` keeps
   them out. (With it on, a replayed file is still listed as unmerged: read it before `git add`.)
2. Resolve the hand-written conflicts by the table below. For generated files take either side whole.
3. `git add -A`, then `python3 .../landing/pin_edits.py`, `drop_parseip.py` (steps from 7 on, NOT at step 6: there `net.ParseIP` has no proof yet and the edited file does not
   build) and `parse_header.py` (steps from 6 on). They are idempotent. Without the first two a merge can be clean for git and not build.
   Then, at steps 6, 9, 10, 11 and 16, `patch -p1 --no-backup-if-mismatch < cells-N.patch` (`CELLS.md`).
4. The transport package's Link is generated, but not by the scripts of point 5 (steps from 5b on):
   `etc/gen-link.py --transport > T && cp T Proof/go_etcd_io/etcd/client/pkg/v3/transport/Link.lean`. It prints; never redirect onto the file itself.
5. The generators, in this order: `etc/goose.py`, `etc/gen-init.py`, `etc/gen-specs-pkginit.py`, `etc/gen-driver-boottable.py`, `etc/gen-gryff-boot.py`. About 3 minutes.
   Generated: `Code/**/*.lean`, `GeneratedProof/`, `SpecPlan/Spec/PkgInit/`, and every `PkgTable`, `BootTable`, `Boot` (gryff), `Init`, `InitLinked`, `Initialize`, `PkgInitExt` file.
6. `etc/omitted-inits.py --check` (it needs no build). It is a gate from step 17 on. Before that it reports the two lines that step 17 deletes: `unique` from step 7 on, and `encoding/csv`
   from step 16 on.
7. `notes/STATUS.md`: the merge driver says "N entries dropped by one side are in no status-history" at some steps (6 at step 5b, 2 at step 10). It looks at one side's history only:
   all of them are in the merged `notes/status-history.md`. Checked at every step: no entry is lost. Entries beyond ten stay on the line; move them at the next update.
8. Build and gates on the VM. Compare the rows with the request and with `ROWS.md`. They move only because of the branches landed before: say so if one moves for another reason.
9. Record the rows (`--check --update`, and the collections) only when told, **always from this step's own gates run**: never copy a value from a request, another branch or `ROWS.md`.
   On a conflict in `etc/tcb-baseline.txt` or a collection keep `lean`'s side, and let the update write the values. Step 4 also records six lines in `etc/pin-baseline.txt`: `pin-check`
   fails with `6 new finding(s)` (`*net.TCPConn`'s ReadFrom, SyscallConn, WriteTo, in the two Serve axioms) on step 4 and every later step until then. E approved them with the Serve
   request (#102, `notes/axiom-review/serve-repair/request.md`).

## The order

| # | Branch | sha | Waits for | Replay commit |
|---|---|---|---|---|
| 1 | p2-su-notes | e81b185bca5 | nobody (notes) | 674bd131695 |
| 2 | p2-su-logger | aa3be268c72 | Frans | efe0643cd59 |
| 3 | p2-su-listenconfig | d9572caf7d9 | Frans | fdb33132e20 |
| 4 | p2-su-serve-fix | c2e9bf156c6 | Frans, Upamanyu (D27) | fa98523831a |
| 5 | p2-su-errlog, with three patches (below) | c684ef8aaf3 | E: approved. Lands with 4, not before | 3d9f9ac31fb |
| 5b | p2-su-timeoutconn | cd9c332f86a | E: approved (#102 8071466108). Steps 3, 4 | 01e8b2dbd32 |
| 5c | p2-su-raftcells | 20c2ea7e6e4 | nobody: untrusted, no row moves. Needs no other step | 08002da3f74 (landcells) |
| 6 | p2-su-cfg (contains p2-su-logctor, p2-su-main) | efa57589314 | Frans | c9ef8a498f0 |
| 7 | p2-su-parseip | e885e0340b4 | see its request | 73dc3ca37cb |
| 8 | p2-su-mlaw | 516c6890b48 | step 6 | de74b8b6993 |
| 9 | p2-su-rest | 456f7c8ba3a | step 6 | 9eb6b0e3f23 |
| 10 | p2-su-start | bddbf7c9349 | steps 6, 8, 9 | ce6d02b1484 |
| 11 | p2-su-batch | 8906fdaa4c0 | Upamanyu (FDLimit), Frans | 9d20d66e988 |
| 12 | p2-su-close | 0c441a18d8e | step 11 | 79414816306 |
| 13 | p2-su-v3c | db235f8a821 | step 12 | bdde89ec7c7 |
| 14 | p2-su-lisnone | 4fe3bbf0671 | E: approved. Step 4 | b2ecaaca4e4 |
| 15 | p2-su-http1 | 02c88e8b62e | E: approved; Frans | 87b8b33adb2 |
| 16 | p2-su-maininit | 5784bfa0eb5 | E: approved; Frans on the statements | 6265de50164 |
| 17 | p2-su-omit | 99139f05600 | build, gates, rows | 0e5bff70bd1 |
| 18 | p2-su-omit2 | 51db411bbcd | build, gates, rows | 03cc6734ddb |
| 19 | p2-su-etaxioms | 132b2b5d950 | goes into the EnableTracing packet | 51207b4e9e6 |
| 20 | p2-su-httpproxy | b50404c8a7f | E: approved | 06263ee5111 |
| 21 | p2-su-preface | 25064e273aa | E: approved; Frans (QuePaxa's Go commit 2078bb43ddb). Step 20 | c9b7d127e7a |

Not in the replay: the EnableTracing conversion (after 4) and p2-realmain.

If 11 waits longer than 15 to 18, these can go first: they do not build on it. The conflicts between 11 and 16 then fall on 11, with the same resolutions. That order was not tried.

## Step 5b, p2-su-timeoutconn
* It moves the etcd pin (`etc/goose.py`, `examples/**/go.mod` and `go.sum`, `etc/featuregate-allow.txt`) to the fork's 886590a69. Every later step keeps that pin: after each merge,
  `git grep -l 4fdcfabf5 -- examples etc/featuregate-allow.txt` prints nothing.
* Its comment corrections in `Proof/net/ListenerOk.lean` and `Proof/net/http/AxiomsCore.lean` are in the branch. One is not, as its text comes with step 5's `docstring-coverage.patch`:
  after the merge, `5b-peer-port.py` changes the paragraph "**Not covered: etcd's peer port, as `embed` builds it** ..." of `Proof/net/http/AxiomsCore.lean` (`TEXT-EDITS.md`,
  "p2-su-timeoutconn"). Before 5b the old text is the true one, so step 5's patch stays as it is.
* Rows: 12 fingerprints (`ROWS-timeoutconn.md`, `ROWS.md`). Record the landing's own gate values.

## Hand-written conflicts and their resolution

A step that is not listed has none. The order of the scripts is the routine's.

| # | File | Resolution |
|---|---|---|
| 2 | `etc/tcb-baseline.txt` and 12 collections (etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, k8s-all-single-process, k8s-dist, k8s-robust, lease-timing, putget-dist, robust-scaffold, server, v3rpc) | `side.py lean`. p2-su-envis, landed, moved the same rows: neither side's value is right any more. Then this step's own gates run |
| 5 | none; then apply | `patch -p1` with `/shared/tmp/ps2/p2-su-serve-fix/docstring-coverage.patch`, `/shared/tmp/ps2/p2-su-errlog/docstring-stdlog.patch`, `pin-stdlog.patch`; then `etc/stdlog-check.py --write-pins` (`PIN-EDITS.md`: five pins) |
| 5b | none; then | `5b-peer-port.py` |
| 6 | `etcdmain/ParseLinked.lean` | `side.py branch`; `parse_header.py` corrects the header |
| 7 | `etcdmain/ParseLinked.lean` | `side.py lean`; `drop_parseip.py` replaces `wp_ParseIP` by `_root_.Perennial.net.ParseIP.wp_linked`, in `StartLinked` and `ParseGetLoggerLinked` too |
| 10 | `etcdmain/ParseLinked.lean` | `side.py branch`; `drop_parseip.py` |
| 10 | `client/pkg/v3/transport/Link.lean` | generated: point 4 of the routine |
| 10 | `embed/configureClientListeners.lean` (no git conflict) | `patch -p1 < start-timeouts.patch`: step 5b weakened a premise of `transport.NewListenerWithOpts.spec` to a disjunction. **Without it the tree does not build** |
| 11 | `etcdmain/StartEtcdDefs.lean`, `etcdmain/StartEtcdLinked.lean`, `notes/real-startup-plan.md` | `batch_start.py`: `osutil.RegisterInterruptHandler` and `EtcdServer.StopNotify` are both proved, so neither is a hypothesis, a rule of the header or a row of the plan |
| 11 | `crash/m1/EtcdMainLinked.lean` (no git conflict) | `git checkout 660516580d6 -- <file>`: the fields fdLimit, stopNotify, selfCert, gitSHA go. Then the scripts of point 3 |
| 12 | `StartEtcdLinked.lean`, `EtcdMainLinked.lean`, the plan | `side.py branch` |
| 15 | `Code/net/http.toml` | both sides: `http1_toml.py` (functions `Serve` and `ParseHTTPVersion`; imports `strings`, `strconv`, `log`) |
| 15 | `etc/gen-link.py`, `etc/link-lean-first-cmux.txt`, `notes/decisions.md` | `side.py branch`, **the conflicting hunks only**; then `pin_http1_link.py` and `http1_decisions.py`. A whole file from the branch would lose step 5b's `Net.Proof.net.ListenConfig__Listen` in the `--transport` imports of `etc/gen-link.py` |
| 15 | `cmux/Link.lean` | generated: either side, then `etc/gen-link.py --cmux > T && cp T Proof/github_com/soheilhy/cmux/Link.lean`, after `pin_http1_link.py` |
| 15 | then apply | `patch -p1` with `http1-port-1-strings-init.patch`, `http1-port-2-HTTP1.patch` (two proofs that meet the Serve repair of step 4), `pin-http1.patch` |
| 16 | `notes/real-startup-plan.md` | `side.py lean`; then drop ", and for `etcdmain`'s initializer" |
| 17 | `etc/omitted-inits.txt` | `side.py branch` (the header); then delete the lines of the packages `encoding/csv` and `unique`, which steps 16 and 7 translate |
| 17 | `notes/real-startup-plan.md` | `omit_plan.py`: both sides, section 17 after section 16 |
| 18 | `Code/encoding/csv.toml`, `Code/github_com/spf13/pflag.toml`, `Proof/encoding/csv/Base.lean`, `etc/gen-init.py`, `etc/goose.py` | `omit2.sh`: the longer text of each (`lean`; `lean`; `lean`; the branch; the branch, but `lean` for the hunk with `"flag="`) |

## What the replay showed
- **Every step builds**, one by one, on `lean` 1d76c19bb90 (1 and 17 change no Lean file and were not built). Step 10 did not at first: `start-timeouts.patch` (above).
- The final tree (step 21, c9b7d127e7a, 86601 jobs) passes every gate but the trust rows, the collections and `pin-check` (the six lines of step 4, approved). No baseline was updated.
  `etc/goose.py --check` passes on it. `proof-names` passes and says that one listed exception is gone: `etc/proof-names-check.py --reuse --update` on landing day.
- Rows: `ROWS.md`. No step moves a row beyond its request. The recorded values are not those of the requests, because each branch was measured without the steps before it.
- **Landing direction** (`lean` merged into the branch), resolved by this file and `PIN-EDITS.md`, all 22 steps: the tree is the replay's, but for the order of the entries in `notes/STATUS.md`,
  `notes/status-history.md`, `notes/specs-only/ledger.md` and `notes/perennial-changes.md`. No entry is lost. At step 6 one entry (p2-su-serve-fix's) is in both STATUS.md and the history.
- Not in the replay's trees: `http1_decisions.py` (step 15, prose) and the edits of `TEXT-EDITS.md`.
