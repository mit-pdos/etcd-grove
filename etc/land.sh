#!/usr/bin/env bash
# Land the current branch on `lean`: the gates, then the fast-forward, under one lock, so that no
# other landing moves `lean` between them (notes/spec-first-plan.md, "Landing takes a lock").
#
#   etc/land.sh            from the branch's worktree; LAKE_PACKAGES / PERENNIAL_CHECKOUT as for
#                          etc/gates.sh
#   ETCD_GROVE_LAND_AUTOMERGE=1 etc/land.sh   if lean moved, merge it under the lock when the merge is
#                          clean (instead of stopping), so a waiting landing does not lose its turn
#   ETCD_GROVE_GATES=CMD etc/land.sh   runs CMD instead of etc/gates.sh (e.g. a wrapper that runs
#                          etc/gates.sh on a remote build machine); everything else is unchanged
#
# Under `flock $ETCD_GROVE_LAND_LOCK` (default /shared/tmp/etcd-grove-land.lock), held from the check
# through the fast-forward:
# 1. `lean` must be an ancestor of HEAD (else: merge `lean` first, outside the lock, and rerun);
# 1b. the append-only notes (notes/status-history.md) must not be shorter than on `lean`;
# 2. if the branch changes only files under notes/ and top-level *.md files (against `lean`; none
#    of them is read by a gate), the gates are skipped;
#    otherwise etc/gates.sh runs under the full-build lock (`flock $ETCD_GROVE_BUILD_LOCK`, default
#    /shared/tmp/etcd-grove-full-build.lock);
# 3. `git merge --ff-only` of the branch in the checkout that has `lean` checked out.
# Waits for the locks (a message says so); never pushes. Do not wrap it in `flock` of the build
# lock yourself: it takes that lock itself, and a second holder would wait on the first forever.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
land_lock=${ETCD_GROVE_LAND_LOCK:-/shared/tmp/etcd-grove-land.lock}
build_lock=${ETCD_GROVE_BUILD_LOCK:-/shared/tmp/etcd-grove-full-build.lock}
branch=$(git symbolic-ref --short HEAD) || { echo "land: not on a branch"; exit 1; }
[ "$branch" = lean ] && { echo "land: run from the branch's worktree, not lean"; exit 1; }
main=$(git worktree list --porcelain | awk '/^worktree /{w=$2} /^branch refs\/heads\/lean$/{print w}')
[ -n "$main" ] || { echo "land: no worktree has lean checked out"; exit 1; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "land: uncommitted changes"; exit 1; }

exec 9>>"$land_lock"
if ! flock -n 9; then echo "land: another landing holds $land_lock; waiting"; flock 9; fi
if ! git merge-base --is-ancestor lean HEAD; then
  if [ -n "${ETCD_GROVE_LAND_AUTOMERGE:-}" ]; then
    # Under the landing lock, so lean cannot move again before the gates: merge it here if the merge
    # is clean (the gates then check the merged tree, generated files included), else stop as below.
    if git merge --no-edit -q lean; then
      echo "land: merged lean ($(git rev-parse --short lean)) into $branch under the lock"
    else
      git merge --abort 2>/dev/null
      echo "land: lean ($(git rev-parse --short lean)) does not merge cleanly into $branch: merge lean, then rerun"; exit 1
    fi
  else
    echo "land: lean ($(git rev-parse --short lean)) is not in $branch: merge lean, then rerun"; exit 1
  fi
fi
# Append-only files (CLAUDE.md): a landing never shortens them (a6ace74079 cut status-history.md
# from 19021 lines to 2 by rewriting it, 2026-11-06).
for f in notes/status-history.md; do
  old=$(git show "lean:$f" 2>/dev/null | wc -l); new=$(git show "HEAD:$f" 2>/dev/null | wc -l)
  if [ "$new" -lt "$old" ]; then
    echo "land: $f is append-only, but $branch shortens it ($old -> $new lines); lean unchanged"; exit 1
  fi
  # and lean's text is a prefix of the branch's: lines are only added, at the end (2026-12-30: a merge
  # driver that kept the wrong side replaced one of lean's lines, the count unchanged)
  if ! cmp -s <(git show "lean:$f" 2>/dev/null) <(git show "HEAD:$f" 2>/dev/null | head -n "$old"); then
    echo "land: $f is append-only, but $branch changes lean's lines (lean's text is not a prefix); lean unchanged"; exit 1
  fi
done
if [ -z "$(git diff --name-only lean HEAD -- . ':!notes' ':(exclude,top,glob)*.md')" ]; then
  echo "land: notes and top-level docs only, gates skipped"
else
  exec 8>>"$build_lock"
  if ! flock -n 8; then echo "land: a full build holds $build_lock; waiting"; flock 8; fi
  ${ETCD_GROVE_GATES:-etc/gates.sh} || { echo "land: gates failed; lean unchanged"; exit 1; }
  flock -u 8
fi
git -C "$main" merge --ff-only -q "$branch" || { echo "land: fast-forward failed"; exit 1; }
echo "land: lean is now $(git rev-parse --short lean) ($branch)"
