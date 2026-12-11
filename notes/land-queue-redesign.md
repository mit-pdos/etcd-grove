# Land queue redesign: GitHub's merge queue (proposal, 2026-12-11)

**Status: a proposal for Upamanyu's review.** Nothing is enabled: no setting, runner or ruleset has
changed. The Perennial pilot drafts are on Perennial's branch `merge-queue-pilot/2026-12-11` (`b559a55e2`):
`.github/workflows/merge-queue.yml`, `etc/land.sh ci` / `commit-review`, `etc/mq-trust-review-check.sh`,
`etc/runner/setup-vm-runner.md`. CODEOWNERS is out of scope (Upamanyu's call): trust approvals stay a
convention, with the mechanical part checked (§6).

## 1. In ten lines

1. Every landing becomes a pull request against `lean`, queued with `gh pr merge --merge --auto`. Only
   GitHub's merge queue moves `lean`: no lock, runner scripts or exclusive mode of our own.
2. The queue builds each entry on top of the entries ahead of it, then fast-forwards `lean` to exactly the
   commit it tested. The merge method is "merge": branch commits keep their SHAs.
3. The required check `verify` runs `etc/gates.sh` on that commit, on the build VM. A registered
   self-hosted runner has one persistent warm checkout per repository. A typical check takes about
   20–30 minutes (#91's runs); notes-only takes under 2. The 3.5–5 h cold build stays, non-blocking.
4. GitHub merges server-side, without our merge drivers. So the files every landing edits get
   collision-free formats: STATUS entries and ledger entries become one new file per landing, and the
   trust baseline becomes a per-landing **approval file** instead of committed fingerprints.
5. The trust check measures the composed commit and compares it with the base. Each changed constant's
   *own* text hash must appear in an approval file of the group. That hash doesn't depend on other
   landings, so the "second-lander rule" holds by construction: nothing to re-measure, nothing to re-OK.
6. Trust approvals: when a trusted path or a claim-more row changes, an `approved:` line has to name an
   approver from a list on `lean` and link their comment. The check enforces that the line exists and
   is well formed. That the comment really OKs this change stays a convention.
7. Security: VM jobs run only on `merge_group` (which only writers can trigger), never on
   `pull_request`. Fork-PR workflows need approval. The runner is a dedicated Unix user with no
   secrets. (Today's `lean.yml` runs fork PRs on the self-hosted `coqdev`: fix that now, §7.)
8. Disk: two warm workspaces replace the four land-queue mirrors (about 180 G). Every job checks disk
   first and reports a full disk as infrastructure. The VM still has to be up, so its idle check must
   count a running job (§8).
9. Migration: a Perennial pilot first (no shared-file problems there), with the queue optional through
   a bypass. Then etcd-grove's format changes, landed through today's queue. Then etcd-grove's queue
   runs alongside, and the old one retires.
10. Admins apply the settings in §9 exactly. Agents need only `gh`.

## 2. Today, and what hurts

Today's queue (reconstructed from #91; the runner scripts in `/shared/tmp/land-queue/` live on the land-queue
host and are not readable from here or on the VM): authors post `land-queue: <repo> <branch> <sha>` on #91 and
`land-queue.sh enqueue`; runners r1–r4 (`land-queue.sh run`, started by hand in some session) claim entries,
batch them, merge them onto `lean`, run `etc/gates.sh` on the VM in their own mirror
(`/shared/etcd-grove-wt/land-queue{,-2,-3,-4}`), and fast-forward `lean` (`lean-tested`) if `lean` has not
moved; otherwise they requeue. `etc/land.sh` (flock, ancestor check, append-only check, notes-only skip,
gates, ff) is the single-landing form. Perennial lands by `etc/land.sh push` from the author's checkout
(hooks refuse other pushes; the review verdict is a file in the author's git dir).

| pain (#91, 12-09..12-11) | cause | with the merge queue |
|---|---|---|
| landings lose the race on shared trust rows, again and again (authnpos: three OKs, four lost races); "exclusive mode" bolted on | a branch's committed rows are deep fingerprints, which another landing's change to anything they reach changes | the queue fixes the order; approvals by own-text hash compose (§5.1); no exclusive mode |
| an invisible runner r1 on an old script, unstoppable, landing ahead of an exclusive entry | runners are processes in someone's session namespace; the script is loaded once | runners are registered, listed and removable in Settings; the code run is the workflow file of the commit under test |
| `lean` moved under running gates (docs-only pushes), 20–40 min lost per batch | anyone with push could move `lean` | only the queue moves `lean` (ruleset) |
| VM disk full, landings refused as "failed"; corrupt runner trees, a stray untracked file in a runner's goose clone failing everyone | four mirrors plus 87 lead mirrors on a 2 T disk; no cleanup of the runner trees | two workspaces; a disk precheck that says "infrastructure"; `git clean` of untracked files each run (§8) |
| conflicts on STATUS's "Last updated" line, `etc/tcb-baseline.txt`, `etc/tcb-collections/*.txt` | every landing edits the same lines | one new file per landing; no committed fingerprints (§5) |
| composed rows re-measured and re-OKed after every other landing ("second-lander rule") | the same deep fingerprints | the check measures the composed commit itself; approvals don't mention fingerprints |
| a land request posted but never enqueued; a queue entry at a stale SHA | the post and the enqueue are separate steps | the PR is the request; its head is the SHA |

## 3. How the merge queue works here

**Author flow (both repositories).** Branch, commit, push, `gh pr create --base lean`, and
`gh pr merge --merge --auto` (queue it when the PR's own checks pass). The queue creates
`gh-readonly-queue/lean/pr-<N>-<sha>`: `lean` (or the entry ahead) merged with the PR. It runs the required
checks on that commit (`merge_group` event, `merge_group.base_sha`/`head_sha`), and on success moves `lean`
to it. If a check fails or the PR conflicts with what is ahead, the PR is removed, with the reason in its
timeline. The author merges `origin/lean`, fixes, pushes, and queues again (`etc/mq-requeue.sh` does the
mechanical part, §5). The PR description holds today's packet: approvals, rows, text check. #91 keeps only
discussion.

**Merge method: merge** (ruleset `merge_method: MERGE`). History stays today's: the branch's commits with
their SHAs (cited in notes and on #91), plus one merge commit per landing. Squash and rebase rewrite SHAs:
no.

**Groups.** Entries are cumulative: entry k is tested as base + entries 1..k. Settings to start with:

- **build concurrency 1**: one warm workspace per repository, so one group builds at a time. Each build
  is incremental on top of the last landed commit. Throughput is one landing per check, about 50–70 a day
  at 20–30 minutes, above today's 10–25.
- **group size 1–5, wait 0**: with concurrency 1 this rarely batches. It lets entries that already passed
  merge together.
- **only merge non-failing PRs (ALLGREEN)**: every entry's own commit must pass. A failure removes exactly
  that PR, and the entries behind it rebuild without it.
- **status check timeout 360 min** (the maximum) for etcd-grove, 120 for Perennial.

Raise concurrency to 2 (two workspaces, speculative builds of entry k+1 while k builds) only if the queue
backs up. That doubles VM use for the second slot.

**Failure handling.** A failed check, a conflict, a timeout and a lost runner all remove the PR. Real
failures go back to the author, as today. For infrastructure failures (disk, VM down, runner lost), the job
prints `infrastructure:` and the author re-queues with the same command. The etcd-grove job retries the known Lake
flakes (`invalid header`, `the build is not up to date`) once inside the run, as `land-queue.sh` does today,
so they don't reach the queue. Automatic re-queueing by a bot is possible but not proposed: events caused
by a job's `GITHUB_TOKEN` start no workflow runs, so the bot would probably need a personal token.

## 4. The required checks

**etcd-grove `verify`** (self-hosted, labels `self-hosted, etcd-grove-vm`, `merge_group` only):

- `actions/checkout` with `clean: false` into the persistent workspace, then `git clean -ffd` (untracked,
  not ignored: `.lake/` stays warm);
- a disk precheck (≥ 60 G free on `/mnt/rocq`, else `infrastructure:` and fail);
- what `etc/land.sh` checks besides the gates, moved into a `gates.sh` section so that local runs and the queue
  share it: append-only files against `merge_group.base_sha`, and the notes-only fast path;
- `etc/gates.sh` with the caches pointed at the runner user's own disk (`TCB_CACHE`, `GATES_GO_TMPDIR`,
  `GATES_TMPDIR`, the model-param cache, the Lake artifact cache); no `/shared/tmp` path;
- the trust check `etc/tcb-report.py --check-delta $BASE` (§5.1) in place of `--check`;
- the build report on the summary page (as `lean.yml`).

**How long.** In #91, a queue gate run took 20–30 minutes (12-10: "each gate run takes 20–30 minutes"). The
split measured in `gates.sh` (2026-11-21): incremental build 9–26 min, checks 1–4 min. A warm single
workspace should be at the low end: there is no rsync to a mirror and no cold mirror after eviction.
Estimates: notes-only under 2 min, typical 15–25 min, a change near the bottom of the import graph (a
Perennial pin bump, raft `Protocol`) hours, which a 360-minute timeout may not cover. For those, run the
non-blocking cold build first (dispatch `lean.yml` on the branch) so the artifact cache is warm, then
queue.

**The cold build** (`lean.yml`, 3.5–5 h on `coqdev`) stays as it is, minus its `pull_request` trigger
(§7). It runs on push to `lean` (after each landing; GitHub coalesces) and nightly, and is never
required. It catches what incremental builds hide (a stale `.olean`, a cache bug).

**`trust-review` / `trust-approval`** (GitHub-hosted, on `pull_request`; passes at once on `merge_group`,
because the PR passed it to enter the queue): §6.

**Perennial `verify`** (pilot, drafted): `LAND_BASE=<group base> etc/land.sh ci` runs exactly what
`land.sh prepare`/`push` run: `gen-link`/`meta-lib --check`, the changed modules, `Perennial` and the
regression tests when framework files change, `go test ./goose/...` and the semantics tests when goose
changes, modelcheck with go1.26.11 and `GOTOOLCHAIN=local` when goose or `Perennial/Code` changes, and the
witness gate on base..head. Then `lake build Perennial` and the regression tests always: cheap when warm.
A cold Perennial build is 287 s on the VM, so expect 2–10 min.

## 5. The shared-file problem

GitHub builds the merge-group commit server-side. It does not run our merge drivers (`etcd-status`,
`etcd-history`: `etc/merge-status.py`), and whether it honors the built-in `union` driver
(`ledger.md`, `perennial-changes.md`, `axiom-review/README.md`) is unverified: test it in the pilot, and
don't rely on it. A textual conflict removes the PR. A clean merge can still be semantically stale
(composed rows). Files touched by commits on `lean`, 12-04..12-11:

| file | file-edits | proposal |
|---|---|---|
| `notes/specs-only/ledger.md` | 758 | `notes/specs-only/ledger/<date>-<slug>.md`, one file per entry; `etc/ledger.py` prints the ledger in order |
| `notes/STATUS.md` (the "Last updated" line) | 596 | `notes/status/<date>-<branch>.md`, one file per landing (the entry's text). `etc/status.py` prints the ten newest; the line becomes a pointer. STATUS's prose stays (real edits, rarely concurrent) |
| `notes/status-history.md` | 486 | frozen at the switch. The `notes/status/` directory *is* the history (nothing moves when an entry ages). The append-only check becomes "no file under `notes/status/` is modified or deleted" |
| `etc/tcb-baseline.txt`, `etc/tcb-collections/*.txt` (baseline lines) | 57 + 520 | approval files, no committed fingerprints (§5.1) |
| generated `*/Init.lean`, `*/Link.lean`, `PkgTable.lean`, `etc/link-lean-first-*.txt`, `issues/INDEX.md`, `nonissues/INDEX.md` | 391, 294, ~60, ~100, 40 | **kept** (Lean needs them in the tree; a conflict needs adjacent lines). The gates' generator checks catch a clean but wrong merge. A conflict ejects the PR, and `etc/mq-requeue.sh` merges `origin/lean` with the local drivers, reruns the generators (`gen-link`, `gen-init`, `issues-status --index`, `tcb-report --propose`), commits, pushes and re-queues |
| shrink-only baselines (`bounds-`, `tier-`, `mode-`, `iris-premise-baseline`, `*-allow.txt`) | ~70 | check "measured ≤ committed" (most do already); an `--update` is optional, and a stale-high line is harmless; a periodic PR tightens them |
| `notes/perennial-changes.md`, `notes/axiom-review/README.md` | few | fragments as the ledger, unless the pilot shows `union` works |

### 5.1 The trust base without committed fingerprints

Today, a row `axiom X FP` is X's *deep* fingerprint: a hash of its type and of every constant its meaning
reaches. Two landings that change different definitions reached by X both change X's row. They conflict,
and the composed value is neither side's. That is the whole second-lander problem, and no line format
fixes it while the deep FP is committed. So:

- **Committed: approvals.** `etc/tcb/approved/<branch>.txt`, one new file per landing, never edited after
  it lands. Each line names a change by its *own* text hash, not by deep FP:

  ```
  approved: coordinator-E https://github.com/mit-pdos/etcd-grove/issues/84#issuecomment-7595053927
  axiom EtcdServer.leaseTimeToLive.wp_proof change less text=8c1f… 
  def   serverStoreInv                      change less text=41aa…   # reached by 12 axioms
  axiom Lease_GrantOn_dist                  add    more text=77e0…
  sorry I_comp_crash                        remove
  coll  etcd-dist axiom Lease_GrantOn_dist  add
  ```

  `etc/tcb-report.py --propose BASE` writes the lines from the measured difference. The author adds
  the polarity (`less|more|same`, a judgment, as today) and the `approved:` lines.
- **Not committed: what is measured.** Each commit's fingerprints and memberships (`.lake/tcb.json`) are
  cached on the runner by commit, and a post-merge job publishes them to a branch `tcb-state` (one file
  per `lean` commit, outside the ruleset) for readers and for a local `--check`.
- **The check** (`--check-delta BASE`, in the merge group). Changed = every constant in the trust closure
  whose own hash differs between base and group (axiom statements, the definitions they reach, opaques),
  plus added or removed axioms, `sorry`s and opaques, plus axioms added to a collection. Each must match a
  line, with the same `text=`, in an approval file the group adds. Removals pass and are listed. A missing
  line fails, printing `--propose`'s output. An unused line fails too, so the ledger stays exact.
- **Why it composes.** A constant's own hash depends only on its own text. When A lands first, B's
  approved lines still match, and nobody compares the composed deep FP. This is coordinator-E's standing
  rule of 12-10 (#91 7597561668), mechanized: "a pure re-composition of approved rows needs no new OK;
  only new names, new text or a polarity change do". Names and text are in the line; polarity comes from
  a person.
- **The base's measurement** is the previous group's, cached under the commit `lean` was fast-forwarded to.
  On a miss (the first run, an admin push), the job measures the base in the same workspace before the
  group, which is incremental.
- **Work needed:** `tcb-report.py` already computes per-constant meaning hashes (its "reached
  definitions whose hash changed" report), so `--propose`, `--check-delta` and the `tcb-state` publish
  are the new parts. The collections keep their `roots`/`axioms`/criterion lines (hand-written, rarely
  edited). Their `missing`/`mention` lines are shrink-only (≤ committed).

## 6. Trust approvals without CODEOWNERS

What needs an OK today: claim-more rows, and trusted text (semantics, pins, environment assumptions, axiom
statements, top-level statement files, `models/`, Go model tables). Frans's OKs on trusted text are relayed
by etcd-grove-03. Proposal:

- `etc/trusted-paths.txt` on `lean`: globs (`TrustedCode/**`, `GooseLang/Ext/*/Impl.lean`,
  `Spec/**/TopLevelRobustness.lean`, `etc/goose.py`, `models/**`, `Code/**/*.toml`, ...). The check
  reads it, and `etc/trust-approvers.txt` (approver name → GitHub accounts allowed to post their OK, e.g.
  `frans: upamanyus-agent` for a relayed OK), **from the base commit**, so a PR cannot loosen either.
- **Check `trust-approval`** (GitHub-hosted, on `pull_request`). If the PR touches a trusted path, or
  its approval file has an `add`, a `more` line or an opaque, it requires an `approved:` line whose name
  is in the approvers file. The line's URL must point to an existing comment on an mit-pdos repository,
  posted by one of that approver's accounts (a read-only API call with the job's token).
- **Enforced:** an approval record exists for every change that needs one; it names a listed approver;
  its comment exists and was posted from an account allowed for them; the PR cannot edit the lists.
  **Convention, as today:** that the comment really OKs *these* rows, and that a relay is faithful (the
  agent accounts are shared by many sessions).
- Stronger, if wanted: also require a GitHub review "Approve" by a human account at the head SHA.
  GitHub records the commit, and new pushes can dismiss it. The cost is a click per landing by
  Upamanyu or Frans.
- **Perennial** (drafted): `trust-review` requires the `/review-trusted` verdict, committed by `etc/land.sh
  commit-review` as `reviews/trusted/<branch>.md`, when `trusted-delta.py --check` reports a tier-0 change.
  It applies the same conditions `mark-reviewed`/`push` check locally: `Verdict: OK`, every criterion
  (`CRITERIA.md` from the base), `Witness:` when the gate fires, and the PR's patch-id (with
  `reviews/trusted/` excluded, so a merge of `lean` keeps it). Who ran the review is not checked, as
  today.

## 7. Security

- **Both repositories are public.** Anyone can open a PR from a fork, and a `pull_request` job on a
  self-hosted runner runs the fork's code on that machine. The new workflows run VM jobs only on
  `merge_group` and `workflow_dispatch`, which only users with write access can cause. `pull_request` jobs
  run on GitHub-hosted runners with a read-only token and no secrets.
- **Today's exposure: fix it now, independently of this design.** etcd-grove's `lean.yml` runs on
  `pull_request` on the self-hosted `coqdev`. GitHub's default asks for approval only for *first-time*
  contributors, so a returning outside contributor's fork PR runs on `coqdev` unapproved. Drop its
  `pull_request` trigger (or guard the job with `github.event.pull_request.head.repo.full_name ==
  github.repository`), and set "Require approval for all outside collaborators".
- **The runner:** a dedicated Unix user (`ghrunner`), no sudo, and no access to `upamanyus`'s
  `~/work`, the VM's `/shared/*` (the existing queue, as root), or any ssh key or token. It is
  repository-level, so only that repository's jobs reach it, and has no repository secrets.
  `permissions: contents: read`. It is persistent: a job can leave state for the next, but only code a
  writer queued runs there, the same trust writers have today with push access to `lean`.
- **Residual:** a writer can add, on any branch, a workflow with a `push` trigger targeting the VM label.
  That is the same trust as today. To close it: a runner group limited to the selected workflow
  `merge-queue.yml`, if GitHub's workflow-ref pinning admits the queue's `gh-readonly-queue/*` refs (open
  question 6).

## 8. VM capacity and disk

- **Disk** (`/mnt/rocq` 2.0 T, 93–98 % full this week; refusals at 44–52 G free). The four land-queue
  mirrors (about 45 G each) become one warm etcd-grove workspace (about 60 G) and one Perennial workspace
  (about 3 G), plus the runner user's Lake and Go caches, trimmed daily. Each job checks disk first.
  The runner never deletes `.lake/` (a cold etcd-grove rebuild is hours).
- **CPU:** one etcd-grove build at `LEAN_NUM_THREADS=48` plus a Perennial one, inside the 192 cores, beside
  vmlake's two slots.
- **Availability** (blocking for the pilot). The VM is a spot instance and powers off after 30 idle
  minutes. Its idle check counts only ssh sessions, and a runner job has none, so the VM could stop
  mid-job. The VM's owner must make it count a running `Runner.Worker` (setup doc, step 5). While the VM is
  off, queued jobs wait, up to 24 h for self-hosted jobs, cut short by the 360-min check timeout. So
  someone must start it when the queue is non-empty (open question 3). A preempted job fails, and its PR
  is re-queued.

## 9. Migration and admin steps

**Phase 0 (now).** Review this proposal. Fix `lean.yml`'s `pull_request` exposure (§7).

**Phase 1: Perennial pilot** (no STATUS, ledger or baseline files, about 4 landings a day).
1. *VM owner:* register the runner per `etc/runner/setup-vm-runner.md` (Perennial branch), including the
   idle-check change. *Perennial admin:* the registration token.
2. Land `merge-queue-pilot/2026-12-11` through today's `etc/land.sh push`, after `/review-trusted`
   (`etc/` is tier 3; the workflow is new).
3. *Admin:* the ruleset below, **with a bypass for the Write role**, so `etc/land.sh push` still works and
   the queue is opt-in. Agents land a week of PRs through the queue; measure check times and failure
   causes.
4. *Admin:* remove the Write bypass. `land.sh push` then fails at the push; change it to point at the queue.
   Make `trust-review` required.

**Phase 2: etcd-grove formats** (landed through today's queue, each on its own): STATUS and ledger
fragments plus `etc/status.py`/`etc/ledger.py` and the CLAUDE.md text ("Before you finish", "Branches");
the approval files, `tcb-report --propose/--check-delta`, the `tcb-state` publish job; gates' cache paths
from the environment and the land.sh checks moved into gates; `etc/mq-requeue.sh`; `etc/trusted-paths.txt`
and `etc/trust-approvers.txt` with the `trust-approval` check.

**Phase 3: etcd-grove alongside.** Register the etcd-grove runner. Ruleset as below, with a bypass for
the account the land-queue runners push as, so r1–r4 keep landing. New landings go through the queue.
When `lean` moves outside the queue, the queued groups must be rebuilt on it (check in the pilot that
GitHub does this by itself). Compare for a week.

**Phase 4: retire.** Remove the bypass. Stop and retire r1–r4 and `/shared/tmp/land-queue`. `etc/land.sh`
becomes a local pre-check (no ff). Close #91, and delete the runner mirrors on the VM.

**Exact settings (each repository; Upamanyu or Frans as admin):**

- Settings → General → Pull Requests: *Allow merge commits* on (already); *Allow rebase merging* off
  (on in etcd-grove; optional, since the queue's method governs); *Automatically delete head branches* on.
- Settings → Actions → General: *Fork pull request workflows from outside collaborators* = **Require approval
  for all outside collaborators**; *Workflow permissions* = **Read repository contents and packages
  permissions**.
- Settings → Rules → Rulesets → New branch ruleset, name `lean`, enforcement **Active**, target branch
  `lean` (`refs/heads/lean`). Bypass: *Repository admin* (always); during phases 1.3 and 3 also the
  bypass above. Rules:
  - *Restrict deletions*, *Block force pushes*: on.
  - *Require a pull request before merging*: required approvals **0**; allowed merge methods **Merge**.
  - *Require status checks to pass*: `verify` (and `trust-review` / `trust-approval` once in use), source
    GitHub Actions; *require branches to be up to date* off (the queue makes it moot).
  - *Require merge queue*: merge method **Merge**; build concurrency **1**; minimum group size **1**;
    maximum group size **5**; wait time to meet the minimum group size **0**; *only merge non-failing
    pull requests* **on**; status check timeout **360** (etcd-grove) / **120** (Perennial) minutes.
  - The same as API JSON: Appendix B.

## 10. Open questions for Upamanyu

1. **Approval strength (§6):** the `approved:` line check alone (comment exists, posted from an allowed
   account), or also a GitHub review "Approve" click by a human account at the head SHA?
2. **Committed fingerprints (§5.1):** OK to stop committing deep fingerprints (`tcb-baseline.txt`, the
   collections' baseline lines) in favor of approval files plus the published `tcb-state`? It changes
   CLAUDE.md's "Trust base" and every author's routine.
3. **VM availability:** who starts the VM when the queue is non-empty? Options: keep it on during working
   hours, or a GitHub-hosted job on `merge_group` that starts it (a GCP credential as a repository secret
   that only that job sees). Either way, the idle-check change needs zeldovich.
4. **Runner host:** the VM is zeldovich's. Is a `ghrunner` user and 60 G for it acceptable to them? If
   not, a machine of ours can host the runner, with slower builds.
5. **STATUS format (§5):** OK to replace the "Last updated" line and status-history's moves with one
   file per landing?
6. **Hardening (§7):** worth restricting the runner to selected workflows, if GitHub supports it for queue
   refs? Verify in the pilot.
7. **Throughput:** start at build concurrency 1 (serial, no wasted builds), or 2 from the start?

## Appendix A. Data used

- #91 comments of 12-09..12-11 (gate times, exclusive mode 7597559464, invisible r1 7598886701, disk
  7593336646 and 12-10 14:00, Lake flakes 7590972696, second-lander rule 7597561668).
- `git log origin/lean --since=2026-12-04 --name-only` for §5's counts (counted per commit touching the
  file).
- `/shared/tmp/vm/README.md`: VM size, disk cap, idle shutdown, the 287-second cold Perennial build.
- `etc/gates.sh` (timings of 2026-11-21), `etc/land.sh`, `.github/workflows/lean.yml`; Perennial's
  `etc/land.sh`, `.agents/skills/{land,review-trusted}`, `etc/trusted-delta.py`.
- GitHub docs on merge queues and rulesets (the `merge_queue` rule's parameters, below; cumulative groups;
  removal on failure or conflict; `merge_group` must trigger the required checks; a skipped job counts as
  passing).

## Appendix B. The ruleset as API JSON

`gh api -X POST repos/mit-pdos/<repo>/rulesets --input ruleset.json` (admin token). The bypass actor IDs
of the built-in repository roles are believed to be `5` = admin, `4` = write, `2` = maintain: check the
bypass list in the UI after creating.

```json
{
  "name": "lean",
  "target": "branch",
  "enforcement": "active",
  "conditions": { "ref_name": { "include": ["refs/heads/lean"], "exclude": [] } },
  "bypass_actors": [
    { "actor_type": "RepositoryRole", "actor_id": 5, "bypass_mode": "always" }
  ],
  "rules": [
    { "type": "deletion" },
    { "type": "non_fast_forward" },
    { "type": "pull_request", "parameters": {
        "required_approving_review_count": 0,
        "dismiss_stale_reviews_on_push": false,
        "require_code_owner_review": false,
        "require_last_push_approval": false,
        "required_review_thread_resolution": false,
        "allowed_merge_methods": ["merge"] } },
    { "type": "required_status_checks", "parameters": {
        "strict_required_status_checks_policy": false,
        "required_status_checks": [ { "context": "verify" } ] } },
    { "type": "merge_queue", "parameters": {
        "merge_method": "MERGE",
        "max_entries_to_build": 1,
        "min_entries_to_merge": 1,
        "max_entries_to_merge": 5,
        "min_entries_to_merge_wait_minutes": 0,
        "grouping_strategy": "ALLGREEN",
        "check_response_timeout_minutes": 360 } }
  ]
}
```

(Perennial: `check_response_timeout_minutes: 120`. Phase 1.3 adds
`{ "actor_type": "RepositoryRole", "actor_id": 4, "bypass_mode": "always" }`.)

## Appendix C. The etcd-grove workflow, in outline

Not drafted as a file until Phase 2's formats exist. It is the Perennial draft's shape:

```yaml
on: { pull_request: { branches: [lean] }, merge_group: { branches: [lean] }, workflow_dispatch: {} }
permissions: { contents: read }
jobs:
  trust-approval:            # ubuntu-latest; PR: etc/trust-approval-check.py BASE HEAD; merge_group: pass
  verify:
    if: github.event_name != 'pull_request'
    runs-on: [self-hosted, etcd-grove-vm]
    timeout-minutes: 350
    env: { TCB_CACHE: ~/cache/tcb, GATES_GO_TMPDIR: ~/cache/gotest, GATES_TMPDIR: ~/cache/gates,
           MQ_BASE: "${{ github.event.merge_group.base_sha }}" }
    steps: disk precheck (60G) → checkout clean:false → git clean -ffd → elan/go1.27.3 →
           lake env true → etc/gates.sh (with the land.sh checks, --check-delta $MQ_BASE, one
           in-run retry of the known Lake flakes) → build report → publish tcb.json under the commit
```
