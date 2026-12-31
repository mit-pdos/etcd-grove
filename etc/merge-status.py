#!/usr/bin/env python3
"""Git merge drivers for notes/STATUS.md and notes/status-history.md.

Nearly every merge of `lean` (both directions with origin/lean, and every branch re-merging lean)
conflicted only on STATUS.md's "Last updated" line and on status-history.md's tail. These drivers
merge both files the way CLAUDE.md says to by hand ("Before you finish, update notes/STATUS.md").
Set them up in a clone with `etc/setup-merge-drivers.sh` (`.gitattributes` names them; a clone
without the configuration gets git's normal merge).

  merge-status.py status  %O %A %B %P    STATUS.md: everything but the "Last updated" line is merged
                                         by `git merge-file` (a real conflict there keeps its markers
                                         and exits 1); the line is the union of both sides' entries
                                         (an entry is its text; an entry one side edited, same
                                         date and title, is the edited text), minus the ones either
                                         side moved to status-history (in its history, or dropped
                                         by one side relative to the base), newest first (on a date,
                                         new entries, ours then theirs, ahead of the common ones),
                                         the ten newest kept. The line is found by its
                                         "**Last updated:** " prefix anywhere in the file (a side may
                                         add or remove text above it); if one version has no such
                                         line, or more than one, the whole file is merged by git
                                         merge-file and the driver reports a conflict (exit 1).
  merge-status.py history %O %A %B %P    status-history.md, append-only: one side's text whole (lean's
                                         side: theirs when merging lean into a branch, else ours;
                                         `lean_side`), then the lines the other side added beyond the
                                         base that it lacks, in that side's order, then the entries the
                                         STATUS merge evicts: a diff against lean only adds lines, at
                                         the end; exits 1 (git merge-file's result) if a side dropped
                                         the last copy of a line or edited one.
  merge-status.py --selftest             replays this week's real merges of the two files and some
                                         synthetic cases.

The entries beyond ten (and base entries a side dropped that no history has) go to
status-history.md only where the history driver runs: a driver writes only its own file, and git
runs the history driver only when both sides changed the history differently. Both drivers compute
the same plan (`plan`) from the three commits (under `git merge`: ours HEAD, theirs the one
`GITHEAD_<oid>` variable git sets, the base their merge-base, each checked against the driver's
input files). Otherwise (both sides moved the same entries, the common case; theirs' history wins;
a rebase or cherry-pick) the evicted entries stay on the "Last updated" line, beyond ten, with a
warning, and the next STATUS update moves them (CLAUDE.md keeps ten).
"""

import os
import re
import subprocess
import sys
import tempfile

STATUS_PATH = "notes/STATUS.md"
HISTORY_PATH = "notes/status-history.md"
PREFIX = "**Last updated:** "
KEEP = 10
SPLIT = re.compile(r"; (?=\d{4}-\d{2}-\d{2} \()")
KEY = re.compile(r"(\d{4}-\d{2}-\d{2}) \((\*\*.*?\*\*)")
MASK = "@@etcd-merge-status: the Last updated line@@"


def warn(msg):
    print(f"merge-status: {msg}", file=sys.stderr)


# ---------------------------------------------------------------- entries


def lu_lines(lines):
    """The indices of the lines starting with the "Last updated" prefix."""
    return [i for i, l in enumerate(lines) if l.startswith(PREFIX)]


def find_lu(lines):
    """The index of the "Last updated" line: None unless exactly one line has the prefix."""
    ix = lu_lines(lines)
    return ix[0] if len(ix) == 1 else None


def entries_of(line):
    body = line.rstrip("\n")[len(PREFIX):]
    return [e for e in SPLIT.split(body) if e] if body else []


def date_of(e):
    m = re.match(r"\d{4}-\d{2}-\d{2}", e)
    return m.group(0) if m else ""


def key_of(e):
    m = KEY.match(e)
    return (m.group(1), m.group(2)) if m else None


def hist_line(e):
    return "- " + e


def normalize_edits(base, side):
    """Map a side's edits of base entries (same date and title, other text) back: returns the side
    with each such edit replaced by its base entry, and {base entry: edited text}."""
    bset = set(base)
    gone = [b for b in base if b not in set(side)]
    bykey = {}
    for b in gone:
        k = key_of(b)
        if k is not None:
            bykey.setdefault(k, []).append(b)
    out, edits = [], {}
    for e in side:
        k = key_of(e)
        if e not in bset and k in bykey and bykey[k]:
            b = bykey[k].pop(0)
            edits[b] = e
            out.append(b)
        else:
            out.append(e)
    return out, edits


def merge_entries(base, ours, theirs, history_lines):
    """The merged "Last updated" entries, newest first, and the base entries a side dropped that
    no history has (lost by that side: they go to the history with the entries evicted)."""
    ours, ed_o = normalize_edits(base, ours)
    theirs, ed_t = normalize_edits(base, theirs)
    hist = set(history_lines)
    bset, oset, tset = set(base), set(ours), set(theirs)
    moved = {b for b in base if b not in oset or b not in tset}

    def final(e):
        if e in ed_o and e in ed_t and ed_o[e] != ed_t[e]:
            return [ed_o[e], ed_t[e]]
        return [ed_o.get(e, ed_t.get(e, e))]

    new = [e for e in ours if e not in bset] + [e for e in theirs if e not in bset and e not in oset]
    common = [e for e in ours if e in bset and e not in moved]
    # newest first; stable: on a date, new entries (ours, then theirs) ahead of the common ones,
    # each in its side's order (an older new entry does not push out a newer common one)
    merged = sorted(new + common, key=date_of, reverse=True)
    out, seen = [], set()
    for e in merged:
        for f in final(e):
            if f in seen or hist_line(f) in hist:
                continue
            seen.add(f)
            out.append(f)
    lost = [f for b in base if b in moved and hist_line(b) not in hist
            for f in final(b) if hist_line(f) not in hist and f not in seen]
    return out, lost


# ---------------------------------------------------------------- git helpers


def git(*args, input=None, check=True):
    r = subprocess.run(["git", *args], input=input, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r


def show(commit, path):
    r = git("show", f"{commit}:{path}", check=False)
    return r.stdout if r.returncode == 0 else None


def merge_file(o, a, b, labels=("ours", "base", "theirs")):
    """git merge-file -p on three texts: (text, clean)."""
    with tempfile.TemporaryDirectory(prefix="merge-status.") as d:
        ps = []
        for n, t in zip("oab", (o, a, b)):
            p = os.path.join(d, n)
            with open(p, "w") as f:
                f.write(t)
            ps.append(p)
        r = subprocess.run(["git", "merge-file", "-p", "-L", labels[0], "-L", labels[1],
                            "-L", labels[2], ps[1], ps[0], ps[2]], capture_output=True, text=True)
        if r.returncode < 0 or r.returncode > 127:
            raise RuntimeError(f"git merge-file: {r.stderr.strip()}")
        return r.stdout, r.returncode == 0


def merge_commits():
    """(ours, theirs, base) of a `git merge` in progress, or None."""
    heads = [k[len("GITHEAD_"):] for k in os.environ if k.startswith("GITHEAD_")]
    if len(heads) != 1:
        return None
    r = git("merge-base", "HEAD", heads[0], check=False)
    if r.returncode != 0 or not r.stdout.strip():
        return None
    return ("HEAD", heads[0], r.stdout.split()[0])


# ---------------------------------------------------------------- the two merges


def added_lines(o, x):
    """The lines x added beyond the base o, in x's order: x's tail if x extends o; the inserted lines
    (in place order) if x only inserted; else (x moved lines or dropped duplicate copies) x's lines
    beyond o as a multiset, their last occurrences."""
    import difflib
    from collections import Counter
    if x.startswith(o):
        return x[len(o):].splitlines(True)
    ol, xl = o.splitlines(True), x.splitlines(True)
    out = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, ol, xl, autojunk=False).get_opcodes():
        if tag == "equal":
            continue
        if tag != "insert":
            break
        out.extend(xl[j1:j2])
    else:
        return out
    extra = Counter(xl) - Counter(ol)
    tail = []
    for l in reversed(xl):  # the last occurrences: the lines x appended
        if extra[l] > 0:
            extra[l] -= 1
            tail.append(l)
    return list(reversed(tail))


def merge_history(o, a, b, keep="ours"):
    """Append-only union: (text, clean). The kept side's text (keep: "ours" or "theirs") whole, then
    the lines the other side added beyond the base (added_lines) that the kept side did not add too,
    in the other side's order: so `git diff <kept side> <result>` only adds lines, at the end. (Until
    2026-11-28 ours was always kept, with the lines both sides inserted interleaved; merging lean into
    a branch whose history order differed from lean's then reordered lean's lines, which the land queue
    refuses as deletions: `driver` keeps the side that is lean's, `lean_side`.) A side that dropped
    the last copy of a base line, or edited one, conflicts (git merge-file's result)."""
    o, a, b = terminate(o), terminate(a), terminate(b)
    if any(not set(o.splitlines(True)) <= set(side.splitlines(True)) for side in (a, b)):
        return merge_file(o, a, b)[0], False
    k, x = (a, b) if keep == "ours" else (b, a)
    kept = {l for l in added_lines(o, k) if l.strip()}
    return terminate(k) + "".join(l for l in added_lines(o, x) if not (l.strip() and l in kept)), True


LEAN_REFS = ("refs/remotes/origin/lean", "refs/heads/lean")
PUBLIC_REPO = re.compile(r"github\.com[:/]mit-pdos/etcd-grove(\.git)?/?$")
FETCHED_LEAN = re.compile(r"^([0-9a-f]{40})\t[^\t]*\tbranch 'lean' of (\S+)$")


def lean_commits():
    """The commits that tell lean's side: the refs LEAN_REFS, `lean` of every remote whose URL is the
    public repository, and the `lean` a fetch over a URL left in FETCH_HEAD (`git fetch
    https://github.com/mit-pdos/etcd-grove lean`, which updates no ref: the sessions fetch so). Until
    2026-12-30 only LEAN_REFS: a branch merging a lean fetched that way, with both refs stale, kept the
    branch's history whole and put its lines above lean's last ones (land03-axsnap, #91 8223588136)."""
    refs = [r for r in LEAN_REFS if git("rev-parse", "--verify", "-q", r, check=False).returncode == 0]
    for r in git("remote", check=False).stdout.split():
        urls = git("config", "--get-all", f"remote.{r}.url", check=False).stdout.split()
        ref = f"refs/remotes/{r}/lean"
        if any(PUBLIC_REPO.search(u) for u in urls) and ref not in refs and \
                git("rev-parse", "--verify", "-q", ref, check=False).returncode == 0:
            refs.append(ref)
    fh = git("rev-parse", "--git-path", "FETCH_HEAD", check=False).stdout.strip()
    try:
        with open(fh) as f:
            for line in f:
                m = FETCHED_LEAN.match(line.rstrip("\n"))
                if m and PUBLIC_REPO.search(m.group(2)) and m.group(1) not in refs:
                    refs.append(m.group(1))
    except OSError:
        pass
    return refs


def lean_side(ours, theirs):
    """Which side of a merge of commits ours and theirs the history merge keeps whole: "theirs" if
    theirs is lean's (an ancestor of, or equal to, one of lean_commits) and ours is not (a branch
    merging lean in, or the land queue's batch merging lean again before landing), else "ours" (the
    queue merging a branch into its batch, made from lean; a rebase onto lean). So the result extends
    lean's text in either direction, and `git diff lean...BRANCH -- notes/status-history.md` only adds
    lines. Both sides lean's (lean and origin/lean diverged): ours. Neither side known as lean's: ours,
    with a warning (lean's refs may be stale: etc/land.sh then refuses a history that does not extend
    lean's)."""
    refs = lean_commits()

    def is_lean(c):
        return any(git("merge-base", "--is-ancestor", c, r, check=False).returncode == 0 for r in refs)
    lo, lt = is_lean(ours), is_lean(theirs)
    if not lo and not lt:
        warn(f"{HISTORY_PATH}: neither side is a commit of lean ({', '.join(r[:12] for r in refs) or 'no lean ref'}):"
             f" kept ours whole; if theirs is lean, fetch it into origin/lean and merge again")
    return "theirs" if lt and not lo else "ours"


def terminate(text):
    return text + "\n" if text and not text.endswith("\n") else text


def append_history(text, entries):
    """text with the entries appended (those it lacks), oldest first."""
    have = set(text.splitlines())
    es = sorted(reversed([e for e in entries if hist_line(e) not in have]), key=date_of)
    return terminate(text) + "".join(hist_line(e) + "\n" for e in dict.fromkeys(es))


def status_entries(o, a, b, history_text):
    """merge_entries of three STATUS texts, or (None, []) unless every version has exactly one
    "Last updated" line."""
    vs = [t.splitlines(True) for t in (o, a, b)]
    idx = [find_lu(v) for v in vs]
    if None in idx:
        return None, []
    return merge_entries(*(entries_of(v[i]) for v, i in zip(vs, idx)), history_text.splitlines())


def plan(st, hi, keep="ours"):
    """What the merge of the commits with STATUS texts st and history texts hi (base, ours, theirs
    each) does: a dict with
      history  the history the merge commits (git's trivial result, or the history driver's, which
               holds the evicted entries);
      hclean   the history merged without conflict;
      entries  the merged "Last updated" entries, newest first (None: no such line);
      evicted  the entries beyond KEEP that no history has yet;
      lost     the base entries a side dropped that no history has;
      where    where the evicted and lost entries go: "history" (the history driver appended
               them), "line" (no history driver runs: the evicted kept on the line; the lost ones
               are left out, as the side that dropped them did).
    keep: the side whose history the history merge keeps whole (merge_history)."""
    ho, ha, hb = hi
    driver = not (ha == hb or ho == hb or ho == ha)
    if driver:
        h, hclean = merge_history(ho, ha, hb, keep)
    else:
        h, hclean = (hb if ho == ha and ha != hb else ha), True
    es, lost = status_entries(*st, h) if st is not None else (None, [])
    have = set(h.splitlines())
    evicted = [e for e in (es or [])[KEEP:] if hist_line(e) not in have]
    where = None
    if evicted or lost:
        if driver and hclean:
            h, where = append_history(h, evicted + lost), "history"
        else:
            where = "line"
    return {"history": h, "hclean": hclean, "entries": es, "evicted": evicted, "lost": lost, "where": where}


def merge_status(o, a, b, entries, extra=()):
    """The merged STATUS text: (text, clean). entries: the merged "Last updated" entries (None:
    merge the whole file with git merge-file); the first KEEP and extra are written. A version
    with no "Last updated" line or more than one (when not all three have none) is a conflict:
    the whole file merged by git merge-file, reported unclean."""
    if entries is None or any(find_lu(t.splitlines(True)) is None for t in (o, a, b)):
        text, clean = merge_file(o, a, b)
        counts = [len(lu_lines(t.splitlines(True))) for t in (o, a, b)]
        if counts == [0, 0, 0]:
            return text, clean
        warn(f"\"Last updated\" lines in base/ours/theirs: {counts} (each needs exactly one): "
             "merged by git merge-file, left as a conflict")
        return text, False
    masked = []
    for t in (o, a, b):
        ls = t.splitlines(True)
        ls[find_lu(ls)] = MASK + "\n"
        masked.append("".join(ls))
    text, clean = merge_file(*masked)
    return text.replace(MASK, PREFIX + "; ".join(list(entries[:KEEP]) + list(extra)), 1), clean


# ---------------------------------------------------------------- the drivers


def read(p):
    with open(p, encoding="utf-8", newline="") as f:
        return f.read()


def write(p, t):
    with open(p, "w", encoding="utf-8", newline="") as f:
        f.write(t)


def driver(mode, po, pa, pb, path):
    o, a, b = read(po), read(pa), read(pb)
    commits = merge_commits()
    other = HISTORY_PATH if mode == "status" else STATUS_PATH
    triple, keep = None, "ours"
    if commits is not None:
        ours, theirs, base = commits
        keep = lean_side(ours, theirs)
        if [show(base, path), show(ours, path), show(theirs, path)] == [o, a, b]:
            triple = [show(base, other), show(ours, other), show(theirs, other)]
            if None in triple:
                triple = None
    if mode == "history":
        if triple is not None:
            p = plan(triple, (o, a, b), keep)
            out, ok = p["history"], p["hclean"]
        else:
            out, ok = merge_history(o, a, b, keep)
        if not ok:
            warn(f"{path}: a side deleted or edited lines (it is append-only); merged by git merge-file")
        write(pa, out)
        return 0 if ok else 1
    if triple is not None:
        p = plan((o, a, b), triple, keep)
    else:  # no commits (rebase, cherry-pick): ours' history, from the working tree
        try:
            hist = read(HISTORY_PATH)
        except OSError:
            hist = ""
        es, lost = status_entries(o, a, b, hist)
        have = set(hist.splitlines())
        ev = [e for e in (es or [])[KEEP:] if hist_line(e) not in have]
        p = {"entries": es, "evicted": ev, "lost": lost, "where": "line" if ev or lost else None}
    extra = []
    if p["where"] == "line":
        extra = p["evicted"]
        if p["lost"]:
            warn(f"{path}: {len(p['lost'])} entries dropped by one side are in no {HISTORY_PATH}: left out")
        if extra:
            warn(f"{path}: {len(extra)} entries beyond {KEEP} kept on the \"Last updated\" line (the merged "
                 f"{HISTORY_PATH} would not have them): move them to {HISTORY_PATH} by hand")
    out, ok = merge_status(o, a, b, p["entries"], extra)
    if not ok and p["entries"] is not None:
        warn(f"{path}: conflict outside the \"Last updated\" line")
    write(pa, out)
    return 0 if ok else 1


# ---------------------------------------------------------------- selftest


REPLAY_BRANCHES = ["lean", "merge-origin7", "k8s-7g", "auth-lease-s4"]
# (2026-11-21) explicit times: git reads a bare date as that day at the current time of day, so the
# window grew past midnight and took in that night's merges (ea5de40e16, resolved by hand at the time;
# its two entries are in the history since), failing every landing from 00:15 on
REPLAY_SINCE, REPLAY_UNTIL = "2026-11-18 00:00:00 -0500", "2026-11-21 00:00:00 -0500"
# merges replayed by name, where git has them: 780c2c5a43 (2026-11-21, origin/lean 4be441d3af into
# lean) is the first where a side (theirs) added a paragraph above the "Last updated" line; its
# committed STATUS had a corrupted header, repaired by hand in c9fd9b60b1
REPLAY_NAMED = ["780c2c5a4375cb0e9c4c0bada796128122c46c37"]


def side_entries(t):
    ls = t.splitlines(True)
    i = find_lu(ls)
    return entries_of(ls[i]) if i is not None else []


def check_result(st, hi, s, h, evicted, where):
    """The selftest's checks of a merged STATUS s and committed history h: a list of problems."""
    pr = []
    if "<<<<<<<" in s or "<<<<<<<" in h:
        pr.append("conflict markers")
    got = side_entries(s)
    if (len(got) > KEEP and where != "line") or (len(got) < KEEP and evicted):
        pr.append(f"the line has {len(got)} entries")
    hl = set(h.splitlines())
    for t in st[1:]:
        for e in side_entries(t):
            if e not in got and hist_line(e) not in hl and \
                    not any(key_of(e) is not None and key_of(g) == key_of(e) for g in got):
                pr.append(f"entry lost: {e[:60]}")
    for side in hi[1:]:
        if not set(side.splitlines()) <= hl:
            pr.append("history lost lines")
            break
    return pr


def replay(m):
    """Replays merge commit m: None if git would not run the STATUS driver, else a dict."""
    ps = git("rev-list", "--parents", "-n1", m).stdout.split()[1:]
    if len(ps) != 2:
        return None
    r = git("merge-base", ps[0], ps[1], check=False)
    if r.returncode != 0:
        return None
    base = r.stdout.split()[0]
    st = [show(c, STATUS_PATH) for c in (base, ps[0], ps[1])]
    hi = [show(c, HISTORY_PATH) for c in (base, ps[0], ps[1])]
    if None in st or None in hi or st[1] == st[2] or st[0] in (st[1], st[2]):
        return None
    p = plan(st, hi)
    h = p["history"]
    s, sclean = merge_status(*st, p["entries"], p["evicted"] if p["where"] == "line" else [])
    res = {"m": m[:10], "where": p["where"], "sconflict": not sclean, "hconflict": not p["hclean"]}
    if not p["hclean"]:
        res["problems"] = []
        return res
    res["problems"] = check_result(st, hi, s, h, p["evicted"], p["where"]) if sclean else []
    res["short"] = len(side_entries(s)) < KEEP
    res["over"] = len(side_entries(s)) > KEEP
    res["committed"] = side_entries(show(m, STATUS_PATH))
    res["got"] = side_entries(s)
    res["text"] = s
    res["st"] = st
    return res


def check_header(r):
    """A replayed merge's header: one "Last updated" line, and every line a side added above it
    kept (in the side's order) above the merged one: a list of problems."""
    s = r["text"].splitlines()
    pr = []
    if len(lu_lines(s)) != 1:
        return [f"{len(lu_lines(s))} \"Last updated\" lines"]
    above = s[:find_lu(s)]
    base = r["st"][0].splitlines()
    bab = set(base[:find_lu(base)])
    for t in r["st"][1:]:
        ls = t.splitlines()
        added = [l for l in ls[:find_lu(ls)] if l not in bab and l.strip()]
        it = iter(above)
        if not all(any(l == x for x in it) for l in added):
            pr.append("a line a side added above the \"Last updated\" line is lost or moved")
    return pr


def synthetic():
    fails = []
    E = [f"2026-11-{d:02d} (**e{d}**: text {d})" for d in range(1, 20)]
    body = "a\nb\nc\nd\ne\n"

    def st(es, body=body):
        return "# Status\n\n" + PREFIX + "; ".join(es) + "\n" + body

    def hist(es, pre=""):
        return "# History\n\n" + pre + "".join(hist_line(e) + "\n" for e in es)

    def run(sts, his):
        p = plan(sts, his)
        h = p["history"]
        s, c = merge_status(*sts, p["entries"], p["evicted"] if p["where"] == "line" else [])
        return p, s, c, h

    base = list(reversed(E[0:10]))       # e10 .. e1
    ours = [E[10]] + base[:9]            # e11, e10..e2 (e1 moved)
    theirs = [E[11]] + base[:9]          # e12, e10..e2 (e1 moved)
    want = [E[11], E[10]] + base[:8]
    # both add one and move the same entry: identical histories, so no history driver runs
    p, s, c, h = run((st(base), st(ours), st(theirs)), (hist([]), hist([E[0]]), hist([E[0]])))
    if not (c and side_entries(s) == want + [base[8]] and p["where"] == "line" and h == hist([E[0]])):
        fails.append(f"both add one, same move: {p['where']} {side_entries(s)}")
    # ... with otherwise different histories: the history driver appends the evicted entry
    p, s, c, h = run((st(base), st(ours), st(theirs)), (hist([]), hist([E[0]], "x\n"), hist([E[0]], "y\n")))
    if not (c and side_entries(s) == want and p["where"] == "history" and h.count(hist_line(E[0])) == 1
            and h.splitlines()[-1] == hist_line(E[1])):
        fails.append(f"both add one, histories differ: {p['where']} {h!r}")
    # theirs' history wins (ours did not change it): the evicted entry stays on the line
    p, s, c, h = run((st(base), st(ours), st(theirs)), (hist([]), hist([]), hist([E[0]])))
    if not (c and p["where"] == "line" and side_entries(s) == want + [base[8]]):
        fails.append(f"theirs' history: {p['where']} {len(side_entries(s))}")
    # an entry one side dropped is moved, even if no history has it
    p, s, c, h = run((st(base), st(base[:9]), st(theirs)), (hist([]), hist([]), hist([E[0]])))
    if base[9] in side_entries(s):
        fails.append("an entry dropped by one side came back")
    # a real conflict elsewhere still conflicts, with the line composed
    hi = (hist([]), hist([E[0]]), hist([E[0]]))
    p, s, c, h = run((st(base), st(ours, "a\nB1\nc\nd\ne\n"), st(theirs, "a\nB2\nc\nd\ne\n")), hi)
    if c or "<<<<<<<" not in s or side_entries(s) != want + [base[8]]:
        fails.append("a real conflict elsewhere was not kept")
    # changes elsewhere on both sides merge cleanly
    p, s, c, h = run((st(base), st(ours, "a\nB1\nc\nd\ne\n"), st(theirs, "a\nb\nc\nd\nE2\n")), hi)
    if not c or not s.endswith("a\nB1\nc\nd\nE2\n"):
        fails.append("a clean change elsewhere was not merged")
    # an edited entry (same date and title) replaces the base text
    ed = base[3].replace("text", "edited text")
    p, s, c, h = run((st(base), st(base[:3] + [ed] + base[4:]), st(theirs)), (hist([]), hist([]), hist([E[0]])))
    if ed not in side_entries(s) or base[3] in side_entries(s):
        fails.append("an edited entry was not taken")
    # the line not on line 3: theirs adds a paragraph above it (as origin/lean did in 4be441d3af),
    # ours a new entry; and the line further down on every side
    para = "Para one.\nPara two.\n\n"
    p, s, c, h = run((st(base), st(ours), st(theirs).replace("\n\n" + PREFIX, "\n\n" + para + PREFIX, 1)), hi)
    if not (c and side_entries(s) == want + [base[8]] and s.count(PREFIX) == 1
            and s.startswith("# Status\n\n" + para + PREFIX) and s.endswith(body)):
        fails.append(f"a paragraph above the line: {s[:120]!r}")
    deep = lambda t: t.replace("# Status\n\n", "# Status\n\n" + "x\n" * 30, 1)
    p, s, c, h = run((deep(st(base)), deep(st(ours)), deep(st(theirs, "a\nb\nc\nd\nE2\n"))), hi)
    if not (c and side_entries(s) == want + [base[8]] and s.endswith("a\nb\nc\nd\nE2\n")):
        fails.append(f"the line at line 33: {side_entries(s)[:2]}")
    # a side with no such line, or two, is a clean conflict: no entry merging, never corrupted
    two = st(theirs).replace("# Status\n\n", "# Status\n\n" + PREFIX + "stray\n", 1)
    none = st(theirs).replace(PREFIX, "Last updated: ", 1)
    for name, t in (("two lines", two), ("no line", none)):
        sts = (st(base), st(ours), t)
        p = plan(sts, hi)
        s, c = merge_status(*sts, p["entries"])
        if c or p["entries"] is not None or MASK in s:
            fails.append(f"a side with {name} did not conflict")
    s, c = merge_status("a\n", "a\nb\n", "c\na\n", None)
    if not c or s != "c\na\nb\n":
        fails.append("no line on any side: not a plain merge")
    # history: a deletion conflicts; insertions in the middle and at the end merge; a move appends
    if merge_history("a\nb\nc\n", "a\nc\n", "a\nb\nc\nd\n")[1]:
        fails.append("a history deletion did not conflict")
    if merge_history("a\nb\nc\n", "a\nB\nc\n", "a\nb\nc\nd\n")[1]:
        fails.append("a history edit did not conflict")
    t, c = merge_history("a\nb\n", "a\nX\nb\nY\n", "a\nb\nY\nZ\n")
    if not c or t != "a\nX\nb\nY\nZ\n":
        fails.append(f"history insertions: {t!r}")
    t, c = merge_history("a\nb\nc\n", "b\na\nc\nX\n", "a\nb\nc\nX\nY\n")
    if not c or t != "b\na\nc\nX\nY\n":
        fails.append(f"history move: {t!r}")
    # lean's side kept whole (theirs, when a branch merges lean in), whatever order the other side has
    t, c = merge_history("a\nb\n", "a\nb\nF\n", "a\nb\nL1\nL2\n", "theirs")
    if not c or t != "a\nb\nL1\nL2\nF\n":
        fails.append(f"history, theirs kept, both appended: {t!r}")
    t, c = merge_history("a\nb\nc\n", "a\nb\nc\nF\n", "b\na\nc\nL\n", "theirs")
    if not c or t != "b\na\nc\nL\nF\n":
        fails.append(f"history, theirs kept, theirs moved lines: {t!r}")
    t, c = merge_history("a\nb\nc\n", "b\na\nc\nF\nX\n", "a\nb\nc\nX\nL\n", "theirs")
    if not c or t != "a\nb\nc\nX\nL\nF\n":
        fails.append(f"history, theirs kept, ours moved lines: {t!r}")
    t, c = merge_history("a\nb\n", "a\nb\n- e\n\n## S\ns\n", "a\nb\n- e\n\n## T\nt\n", "theirs")
    if not c or t != "a\nb\n- e\n\n## T\nt\n\n## S\ns\n":
        fails.append(f"history, theirs kept, an entry both moved and sections: {t!r}")
    return fails


def gitrepo_cases(script=None):
    """Real `git merge`s in a scratch repository with the history driver configured (script: the
    driver to run, default this file): a branch and lean each append to status-history.md (lean also
    reorders lines, as merges before 2026-11-28 left it), merged in both directions (the branch
    merging lean in; the land queue's batch, made from lean, merging the branch, then lean again).
    Each result must be lean's text followed by the other side's new lines: a list of problems."""
    script = os.path.abspath(script or __file__)
    fails = []
    with tempfile.TemporaryDirectory(prefix="merge-status-repo.") as d:
        gcfg = os.path.join(d, "gitconfig")
        open(gcfg, "w").close()
        env = dict(os.environ, GIT_CONFIG_GLOBAL=gcfg, GIT_CONFIG_NOSYSTEM="1")
        env = {k: v for k, v in env.items() if not k.startswith("GITHEAD_") and not k.startswith("GIT_DIR")
               and k not in ("GIT_WORK_TREE", "GIT_INDEX_FILE")}
        repo = os.path.join(d, "r")
        os.mkdir(repo)
        hp = os.path.join(repo, HISTORY_PATH)

        def g(*args):
            r = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, env=env)
            return r.returncode, r.stdout

        def put(lines, msg):
            with open(hp, "w") as f:
                f.write("".join(l + "\n" for l in lines))
            g("add", "-A")
            g("commit", "-q", "-m", msg)

        def lines_at(rev):
            return g("show", f"{rev}:{HISTORY_PATH}")[1].splitlines()

        def check(name, keep_ref, other_new):
            want = lines_at(keep_ref) + other_new
            got = lines_at("HEAD")
            dels = [l.split("\t")[1] for l in g("diff", "--numstat", keep_ref, "HEAD", "--", HISTORY_PATH)[1]
                    .splitlines()]
            if got != want or any(x != "0" for x in dels):
                fails.append(f"git merge, {name}: {keep_ref}'s text plus {other_new} wanted, got {got}"
                             f" (deleted vs {keep_ref}: {dels})")

        g("init", "-q", "-b", "lean")
        for k, v in (("user.name", "t"), ("user.email", "t@t"), ("merge.etcd-history.driver",
                     f"python3 {script} history %O %A %B %P")):
            g("config", k, v)
        os.makedirs(os.path.dirname(hp))
        with open(os.path.join(repo, ".gitattributes"), "w") as f:
            f.write(f"{HISTORY_PATH} merge=etcd-history\n")
        base = ["# History", "", "- b1", "- b2", "- b3", "- b4"]
        put(base, "base")
        g("checkout", "-q", "-b", "feat")
        put(base + ["- f1"], "feat: f1")
        g("checkout", "-q", "lean")
        put(base + ["- l1", "- l2"], "lean: l1 l2")
        # 1. both appended: the branch merges lean (ours the branch, theirs lean)
        g("checkout", "-q", "feat")
        rc, _ = g("merge", "-q", "--no-edit", "lean")
        if rc:
            fails.append("git merge, both appended: conflict")
        check("both appended, lean into the branch", "lean", ["- f1"])
        # 2. lean moves on (reordered, as a merge before the fix left it, and appended); the branch
        # appends; the branch merges lean again
        g("checkout", "-q", "lean")
        put(base[:2] + ["- b2", "- b1"] + base[4:] + ["- l1", "- l2", "- l3"], "lean: reorder, l3")
        g("checkout", "-q", "feat")
        put(lines_at("HEAD") + ["- f2"], "feat: f2")
        rc, _ = g("merge", "-q", "--no-edit", "lean")
        if rc:
            fails.append("git merge, lean reordered: conflict")
        check("lean reordered, lean into the branch", "lean", ["- f1", "- f2"])
        # 3. the queue: lean moves on; the branch appends; a batch made from lean merges the branch
        g("checkout", "-q", "lean")
        put(lines_at("HEAD") + ["- l4"], "lean: l4")
        g("checkout", "-q", "feat")
        put(lines_at("HEAD") + ["- f3"], "feat: f3")
        g("checkout", "-q", "-b", "batch", "lean")
        rc, _ = g("merge", "-q", "--no-edit", "feat")
        if rc:
            fails.append("git merge, the batch merging the branch: conflict")
        check("the batch (lean) merging the branch", "lean", ["- f1", "- f2", "- f3"])
        # 4. lean moves while the batch is gated (reordered again); the batch merges lean
        g("checkout", "-q", "lean")
        lean4 = lines_at("HEAD")
        put(lean4[:2] + [lean4[3], lean4[2]] + lean4[4:] + ["- l5"], "lean: reorder, l5")
        g("checkout", "-q", "batch")
        rc, _ = g("merge", "-q", "--no-edit", "lean")
        if rc:
            fails.append("git merge, lean into the batch: conflict")
        check("lean into the batch", "lean", ["- f1", "- f2", "- f3"])
        # 5. lean moves on but only FETCH_HEAD has it (fetched over a URL; lean's ref stale), and a
        # branch merges it by its id: the fetched lean's text is kept whole (land03-axsnap, 2026-12-30)
        g("checkout", "-q", "lean")
        put(lines_at("HEAD") + ["- l6"], "lean (upstream): l6")
        _, up = g("rev-parse", "HEAD")
        up = up.strip()
        g("reset", "-q", "--hard", "HEAD~1")
        _, fh = g("rev-parse", "--git-path", "FETCH_HEAD")
        fh = os.path.join(repo, fh.strip())
        with open(fh, "w") as f:
            f.write(f"{up}\t\tbranch 'lean' of https://github.com/mit-pdos/etcd-grove\n")
        g("checkout", "-q", "-b", "feat5", "lean")
        put(lines_at("HEAD") + ["- f5"], "feat5: f5")
        rc, _ = g("merge", "-q", "--no-edit", up)
        if rc:
            fails.append("git merge, a fetched lean into the branch: conflict")
        check("a lean only FETCH_HEAD has, into the branch", up, ["- f5"])
    return fails


def selftest():
    fails = synthetic()
    print(f"merge-status selftest: synthetic cases: {'ok' if not fails else 'FAILED'}")
    for f in fails:
        print("  " + f)
    gf = gitrepo_cases()
    print(f"merge-status selftest: git merges in a scratch repository: {'ok' if not gf else 'FAILED'}")
    for f in gf:
        print("  " + f)
    fails += gf
    refs = [b for b in REPLAY_BRANCHES if git("rev-parse", "--verify", "-q", b, check=False).returncode == 0]
    ms = git("log", "--merges", "--format=%H", f"--since={REPLAY_SINCE}", f"--until={REPLAY_UNTIL}",
             *(refs or ["HEAD"]), "--", STATUS_PATH).stdout.split()
    named = [m for m in REPLAY_NAMED if git("cat-file", "-e", m + "^{commit}", check=False).returncode == 0]
    for m in named:
        r = replay(m)
        pr = ["git would not run the driver"] if r is None else \
            ["conflict"] if r["sconflict"] or r["hconflict"] else r["problems"] + check_header(r)
        if pr:
            fails.append(f"replay of {m[:10]}: " + "; ".join(pr))
    print(f"merge-status selftest: named merges replayed: "
          f"{' '.join(m[:10] for m in named) or 'none present'}: "
          f"{'ok' if not any(f.startswith('replay of') for f in fails) else 'FAILED'}")
    seen, rs = set(), []
    for m in ms:
        if m not in seen:
            seen.add(m)
            r = replay(m)
            if r is not None:
                rs.append(r)
    # Merges already on lean whose problems were repaired afterwards (a merge commit cannot be fixed in
    # place): the replay still sees them, so they are listed here with the repair.
    #   cf54600750 (robust-threads, 2026-11-20): its status-history.md dropped two lines of one parent;
    #   both are back in lean's history (checked 2026-11-21 against lean 51e4debf62).
    repaired = {"cf54600750"}
    bad = [r for r in rs if r["problems"] and r["m"][:10] not in repaired]
    for r in bad:
        print(f"  {r['m']}: " + "; ".join(r["problems"]))
    hconf = [r["m"] for r in rs if r["hconflict"]]
    sconf = [r["m"] for r in rs if r["sconflict"] and not r["hconflict"]]
    diff = [r for r in rs if not r["hconflict"] and not r["sconflict"] and r["got"] != r["committed"]]
    from collections import Counter
    wh = Counter(r["where"] or "none evicted" for r in rs if not r["hconflict"])
    over = [r for r in rs if not r["hconflict"] and r.get("over")]
    print(f"merge-status selftest: {len(rs)} real merges replayed ({', '.join(refs) or 'HEAD'}): "
          f"{len(bad)} with problems; {len(hconf)} history conflicts (a side edited or dropped history lines)"
          f"{': ' + ' '.join(hconf) if hconf else ''}; {len(sconf)} conflicts outside the line"
          f"{': ' + ' '.join(sconf) if sconf else ''}; evicted entries: {dict(wh)}; "
          f"{len(over)} lines beyond {KEEP} entries (left for the next STATUS update); "
          f"{len(diff)} lines differ from the committed one")
    if os.environ.get("MERGE_STATUS_VERBOSE"):
        for r in diff:
            c, g = r["committed"], r["got"]
            print(f"  {r['m']}: committed {len(c)}; only committed: {[e[:50] for e in c if e not in g]}; "
                  f"only driver: {[e[:50] for e in g if e not in c]}"
                  f"{'; same set, other order' if set(c) == set(g) else ''}")
    return 0 if not fails and not bad else 1


def main(argv):
    if argv[1:] == ["--selftest"]:
        return selftest()
    if len(argv) == 6 and argv[1] in ("status", "history"):
        try:
            return driver(*argv[1:])
        except Exception as e:  # never leave a half-written file without saying so
            warn(f"failed ({e}); falling back to git merge-file")
            o, a, b = (read(p) for p in argv[2:5])
            t, c = merge_file(o, a, b)
            write(argv[3], t)
            return 0 if c else 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
