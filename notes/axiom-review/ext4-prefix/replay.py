#!/usr/bin/env python3
"""replay.py BASE.img LOG.img SC RUNDIR
Replays the dm-log-writes log (format: drivers/md/dm-log-writes.c; parser from fs-v2-r5/meta/replay.py)
onto a copy of BASE, stopping at every FLUSH/FUA entry. At each such crash point the image is recovered
by a kernel mount (journal replay) of a throw-away dm-snapshot of it (non-persistent COW, so the
replayed image itself is never written by the mount), listed, and checked against RUNDIR/ops.txt:
  edge check : for every observed edge A->B (A's create returned, then the stat said B not yet done),
               the image must not have B done with A's file absent;
  prefix     : kept set downward-closed under the observed order = observed edges + real time
               (op1 returned before op2 began);
  oracle     : rec[slot]=='1' and ai/x absent and B done  -> HIT (panic of the closed program).
Also reads RUNDIR/trace.txt (bpftrace) for the online tid check: edge A->B with tid(A) > tid(B).
"""
import os, struct, subprocess, sys, hashlib, bisect, collections
FLUSH, FUA, DISCARD, MARK = 1, 2, 4, 8
base, logf, sc, rd = sys.argv[1:5]
W = os.path.dirname(os.path.abspath(rd.rstrip('/') + '/../..'))
W = '/home/ubuntu/.claude-C/jobs/e54b0dba/tmp/prefixm'
out = open(os.path.join(rd, 'replay-detail.txt'), 'w')

def sh(*a):
    return subprocess.run(a, check=True, capture_output=True, text=True).stdout

# ---- ops
Bops, Aops, T = {}, [], {}
PN = PK = None
for line in open(os.path.join(rd, 'ops.txt')):
    f = line.split()
    if f[0] == 'P': PN, PK = int(f[1]), int(f[2])
    elif f[0] == 'T': T[f[1]] = int(f[2])
    elif f[0] == 'B': Bops[int(f[1])] = (int(f[2]), int(f[3]))
    elif f[0] == 'A':
        r, i, k, cb, ce, sb, se, nd = map(int, f[1:])
        Aops.append((r, i, k, cb, ce, se, nd))
N, KMAX = PN, PK   # as pfx used them (rec slots)
if PN is None: N, KMAX = 1 + max(a[1] for a in Aops), 1 + max(a[2] for a in Aops)  # old ops files (no rec use)
edges = [a for a in Aops if a[6]]
print('ops: %d B, %d A creates, %d observed edges A->B (A visible, B not yet)' % (len(Bops), len(Aops), len(edges)))

def aname(a):
    r, i, k = a[:3]
    return ('b', 'x_%d_%d_%d' % (i, r, k)) if sc == 'samedir' else ('a%d' % i, 'x_%d_%d' % (r, k))

# ---- online tid check from the trace
H = collections.defaultdict(list)  # thread -> [(ns, tid)]
win = []
try:
    for line in open(os.path.join(rd, 'trace.txt')):
        f = line.split()
        if not f: continue
        if f[0] == 'H': H[int(f[1])].append((int(f[2]), int(f[3])))
        elif f[0] == 'W': win.append(int(f[3]) if len(f) > 3 else int(f[2]))
except FileNotFoundError:
    pass
def tids_in(th, b, e):
    L = H.get(th, [])
    j = bisect.bisect_left(L, (b, -1))
    res = []
    while j < len(L) and L[j][0] <= e:
        res.append(L[j][1]); j += 1
    return res
inv = []
if H:
    bt = {r: tids_in(T['B'], b, e) for r, (b, e) in Bops.items()}
    for a in edges:
        ta = tids_in(T[str(a[1])], a[3], a[4])
        tb = bt.get(a[0])
        if ta and tb and min(ta) > tb[0]:
            inv.append((a, ta, tb))
    print('trace: %d B handle-start events matched, %d edges with tid(A) > tid(B) (online inversion), in %d rounds %s' % (
        sum(1 for v in bt.values() if v), len(inv), len({a[0] for a, _, _ in inv}), sorted({a[0] for a, _, _ in inv})[:30]))
if win:
    win.sort()
    print('trace: B window (last jbd2_journal_stop on B -> d_delete/d_move), n=%d: median %.1f us, p90 %.1f us, p99 %.1f us, max %.1f us; >100us: %d, >1ms: %d' % (
        len(win), win[len(win)//2]/1e3, win[int(len(win)*.9)]/1e3, win[min(len(win)-1, int(len(win)*.99))]/1e3, win[-1]/1e3,
        sum(1 for w in win if w > 100000), sum(1 for w in win if w > 1000000)))
for a, ta, tb in inv[:20]:
    out.write('online inversion: A r=%d i=%d k=%d create [%d,%d] tid %s ; B r=%d [%d,%d] tid %s\n' % (
        a[0], a[1], a[2], a[3], a[4], ta, a[0], Bops[a[0]][0], Bops[a[0]][1], tb))

# ---- log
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
                off += ss; continue
            data = None
            if not (flags & DISCARD) and nr:
                data = f.read(nr * ss)
            yield (flags, sector * ss, nr * ss, data)
            off += ss * (1 + (0 if flags & DISCARD else nr))

work = os.path.join(W, 'work.img'); cow = os.path.join(W, 'cow.img'); mnt = os.path.join(W, 'snapmnt')
os.makedirs(mnt, exist_ok=True)
sh('cp', '--sparse=always', base, work)
if os.path.exists(cow): os.remove(cow)
subprocess.run(['truncate', '-s', '512M', cow], check=True)
lw = lc = None
SNAP = 'pfxsnap'
def snapshot_tree():
    sz = int(sh('blockdev', '--getsz', lw).strip())
    sh('dmsetup', 'create', SNAP, '--table', '0 %d snapshot %s %s N 8' % (sz, lw, lc))
    try:
        sh('mount', '-t', 'ext4', '/dev/mapper/' + SNAP, mnt)   # kernel recovery, as a boot
        try:
            tree = {}
            for d in ['b'] + ['a%d' % i for i in range(N)]:
                p = os.path.join(mnt, d)
                tree[d] = set(os.listdir(p)) if os.path.isdir(p) else set()
            with open(os.path.join(mnt, 'rec'), 'rb') as g:
                tree['rec'] = g.read()
        finally:
            sh('umount', mnt)
    finally:
        sh('dmsetup', 'remove', SNAP)
    return tree

def bdone(tree, r):
    b = tree['b']
    if sc == 'create': return 'y_%d' % r in b
    if sc == 'rmdir': return 'd_%d' % r not in b
    return 'y_%d' % r not in b

def slot(a): return (a[0] * N + a[1]) * KMAX + a[2]
# all ops for the real-time check: (begin, end, kind, key)
allops = [(b, e, 'B', r) for r, (b, e) in Bops.items()] + [(a[3], a[4], 'A', a) for a in Aops]
byend = sorted(allops, key=lambda o: o[1])

def check(tree):
    v = []
    kept = {}
    for o in allops:
        if o[2] == 'B': kept[('B', o[3])] = bdone(tree, o[3])
        else:
            d, n = aname(o[3]); kept[('A', o[3][:3])] = n in tree[d]
    if sc == 'rename':
        for r in Bops:
            if ('y_%d' % r in tree['b']) == ('z_%d' % r in tree['b']):
                v.append(('rename-atomicity', r))
    nedge = nor = 0
    for a in edges:
        if kept[('B', a[0])] and not kept[('A', a[:3])]:
            nedge += 1; v.append(('edge', a))
    if sc == 'oracle':
        rec = tree['rec']
        for a in Aops:
            if rec[slot(a)] == ord('1') and not kept[('A', a[:3])] and kept[('B', a[0])]:
                nor += 1; v.append(('ORACLE-HIT', a))
    # real time: E = earliest end among non-kept ops; a kept op that began after E violates
    E = None
    for o in byend:
        k = kept[('B', o[3])] if o[2] == 'B' else kept[('A', o[3][:3])]
        if not k: E = o; break
    nrt = 0
    if E:
        for o in allops:
            k = kept[('B', o[3])] if o[2] == 'B' else kept[('A', o[3][:3])]
            if k and o[0] > E[1]:
                nrt += 1
                if nrt <= 3: v.append(('realtime', o[2], o[3] if o[2] == 'B' else o[3][:3], 'began after not-kept', E[2], E[3] if E[2] == 'B' else E[3][:3], 'returned'))
    key = hashlib.sha1(repr((sorted(tree['b']), [sorted(tree['a%d' % i]) for i in range(N)], tree['rec'])).encode()).hexdigest()
    return v, nedge, nor, nrt, key, sum(kept.values())

marks = []; npts = 0; bad = collections.Counter(); seen = {}; badpts = 0
try:
    lw = sh('losetup', '--find', '--show', work).strip()
    lc = sh('losetup', '--find', '--show', cow).strip()
    out.write('replay loops: work %s cow %s\n' % (lw, lc))
    fd = os.open(work, os.O_RDWR)
    for i, (fl, off, ln, data) in enumerate(entries(logf)):
        if fl == 'mark':
            marks.append(off); continue
        if fl & DISCARD: os.pwrite(fd, b'\0' * ln, off)
        elif data: os.pwrite(fd, data, off)
        if fl & (FLUSH | FUA):
            tree = snapshot_tree()
            npts += 1
            v, ne, no, nrt, key, nk = check(tree)
            seen.setdefault(key, (i, marks[-1] if marks else '-', nk))
            if v:
                badpts += 1
                bad['edge'] += ne; bad['oracle'] += no; bad['realtime'] += nrt
                bad['rename-atomicity'] += sum(1 for x in v if x[0] == 'rename-atomicity')
                out.write('VIOLATION at log entry %d (last mark %s, kept ops %d): %s\n' % (i, marks[-1] if marks else '-', nk, v[:12]))
            if npts % 500 == 0:
                print('  ... %d crash points, %d distinct, %d bad' % (npts, len(seen), badpts), flush=True)
    os.close(fd)
finally:
    for d in (lw, lc):
        if d: subprocess.run(['losetup', '-d', d])
    out.write('detached %s %s\n' % (lw, lc))
    for p in (work, cow):
        if os.path.exists(p): os.remove(p)
print('%s: %d crash points (flush/FUA), %d distinct images, %d points with violations; counts %s' % (
    sc, npts, len(seen), badpts, dict(bad)))
out.close()
