#!/usr/bin/env python3
"""fs-newname: replay a dm-log-writes log onto a copy of the base image, stop at every flush or FUA
entry (and at the end), recover the image there as a reboot would (a kernel mount replays the
journal and the orphan list), mount it read-only, and check the new file (newnameops.go's
scenarios; examples/osfs/semantics/meta_file_fsync.go):

  always: f (d/f in newdir) is absent, or holds at most the data's length of bytes, each the
          data's or zero (the crash rule's candidates for an unsynced extension);
  after the mark of the returned fsync of f: f is there, with every byte written (the claim);
  newdir: d/f never without d (the tree's shape), d may be there without f.

Marks (put after a call returned) say which calls a crash point comes after. The log parsing is
fs-link/lreplay.py's (fs-v2-r5/meta/replay.py's; dm-log-writes' format, drivers/md/dm-log-writes.c).

Usage: nreplay.py BASE.img LOGDEV SCENARIO WORKDIR
"""
import os, struct, subprocess, sys

FLUSH, FUA, DISCARD, MARK = 1, 2, 4, 8
base, logdev, sc, wd = sys.argv[1:5]
DATA = b'newfdata' * 8192  # newnameops.go's Data()
FN = 'd/f' if sc == 'newdir' else 'f'


def sh(*a, check=True):
    return subprocess.run(a, check=check, capture_output=True, text=True).stdout


def entries(path):
    with open(path, 'rb') as f:
        magic, ver, n, ss = struct.unpack('<QQQI', f.read(28))
        assert magic == 0x6a736677736872, hex(magic)
        off = ss
        for _ in range(n):
            f.seek(off)
            hdr = f.read(ss)
            sector, nr, flags, dlen = struct.unpack('<QQQQ', hdr[:32])
            if flags & MARK:
                yield ('mark', hdr[32:32 + dlen].rstrip(b'\0').decode(), None, None)
                off += ss
                continue
            data = None
            if not (flags & DISCARD) and nr:
                data = f.read(nr * ss)
            yield (flags, sector * ss, nr * ss, data)
            off += ss * (1 + (0 if flags & DISCARD else nr))


def snapshot(work):
    """The recovered image's tree: relative path -> bytes (None for a directory)."""
    snap = os.path.join(wd, 'snap.img')
    sh('cp', '--sparse=always', work, snap)
    lo = sh('losetup', '--find', '--show', snap).strip()
    mnt = os.path.join(wd, 'snapmnt')
    os.makedirs(mnt, exist_ok=True)
    sh('mount', '-t', 'ext4', lo, mnt)
    sh('umount', mnt)
    sh('mount', '-t', 'ext4', '-o', 'ro', lo, mnt)
    tree = {}
    for dp, dns, fns in os.walk(mnt):
        rel = os.path.relpath(dp, mnt)
        if rel.startswith('lost+found'):
            continue
        for n in dns:
            if rel == '.' and n == 'lost+found':
                continue
            tree[os.path.normpath(os.path.join(rel, n))] = None
        for n in fns:
            with open(os.path.join(dp, n), 'rb') as g:
                tree[os.path.normpath(os.path.join(rel, n))] = g.read()
    sh('umount', mnt)
    sh('losetup', '-d', lo)
    return tree


def check(tree, marks):
    """None if the image is one the claim allows, else why not."""
    allowed = {FN} | ({'d'} if sc == 'newdir' else set())
    extra = set(tree) - allowed
    if extra:
        return 'other names: %r' % sorted(extra)
    f = tree.get(FN)
    if f is not None and (len(f) > len(DATA) or
                          any(c != 0 and c != DATA[k] for k, c in enumerate(f))):
        return '%s holds %d bytes, not each the data or zero' % (FN, len(f))
    if sc == 'newdir' and FN in tree and 'd' not in tree:
        return 'd/f without d'
    if 'fsync:f' in marks:
        if FN not in tree:
            return 'after the returned fsync of the new file: no %s' % FN
        want = b'' if sc in ('empty', 'empty-fdatasync') else DATA
        if f != want:
            return 'after the returned fsync: %s holds %d bytes, not %d' % (FN, len(f), len(want))
    return None


def describe(tree):
    out = []
    for n in sorted(tree):
        b = tree[n]
        what = 'dir' if b is None else ('data' if b == DATA else (
            '%d zero bytes' % len(b) if not any(b) else '%d bytes' % len(b)))
        out.append('%s(%s)' % (n, what))
    return ' '.join(out) or 'empty'


work = os.path.join(wd, 'work.img')
sh('cp', '--sparse=always', base, work)
marks, npts, bad, seen, per = [], 0, 0, {}, {}
fd = os.open(work, os.O_RDWR)
for i, (fl, off, ln, data) in enumerate(entries(logdev)):
    if fl == 'mark':
        marks.append(off)
        continue
    if fl & DISCARD:
        os.pwrite(fd, b'\0' * ln, off)
    elif data:
        os.pwrite(fd, data, off)
    if fl & (FLUSH | FUA):
        os.fsync(fd)
        tree = snapshot(work)
        npts += 1
        why = check(tree, marks)
        key = describe(tree)
        seen.setdefault(key, (i, list(marks), why))
        last = marks[-1] if marks else '-'
        per.setdefault(last, {}).setdefault(key, 0)
        per[last][key] += 1
        if why:
            bad += 1
            print('VIOLATION at entry %d (after %s): %s' % (i, marks[-1:], why))
os.close(fd)
print('%s: %d crash points (flush/FUA entries), %d distinct images, %d violations' % (
    sc, npts, len(seen), bad))
for key, (i, mk, why) in sorted(seen.items(), key=lambda kv: kv[1][0]):
    print('  from entry %d (after mark %s): %s%s' % (i, mk[-1] if mk else '-', key,
                                                   '  <-- ' + why if why else ''))
print('crash points by the last mark before them (image: count):')
for mk, imgs in per.items():
    print('  after %s: %d points' % (mk, sum(imgs.values())))
    for key, n in imgs.items():
        print('    %d x %s' % (n, key))
