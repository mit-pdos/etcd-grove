"""For each re-declared definition: its text (signature and body, to the first blank line) at the
base commit and now, compared; the T-forms after substituting the TLS parameter back."""
import re, subprocess, sys
base = sys.argv[1] if len(sys.argv) > 1 else 'HEAD'
V = 'Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/'
moved = [
    (V + 'WatchApi.lean', 'regIs'), (V + 'WatchApi.lean', 'idTok'), (V + 'WatchApi.lean', 'pkIs'),
    (V + 'WatchApi.lean', 'rcvLb'), (V + 'WatchApi.lean', 'rcvSnapG'),
    ('Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean', 'wsSentLb'),
    ('Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/AuthClass.lean', 'classResFrom'),
    ('Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/AuthClass.lean', 'watchClassFrom'),
    ('Proof/google_golang_org/grpc/InvGrpcStream.lean', 'streamAuxIs'),
    (V + 'InvWatchStream.lean', 'ansTok'), (V + 'InvWatchStream.lean', 'upAtW'),
    (V + 'InvWatchStream.lean', 'cancelQ'),
    (V + 'InvWatch.lean', 'watchUp'), (V + 'InvWatch.lean', 'rcvSnap'),
    (V + 'InvWatch.lean', 'pkWritten'), (V + 'InvWatch.lean', 'evsSentOk'),
    (V + 'InvWatch.lean', 'mvccOk'), (V + 'InvWatch.lean', 'createdAfter'),
    # kept under HeapGS, unchanged (each equal to its T-form at srvTLSId by rfl)
    (V + 'InvWatchStream.lean', 'watchAuthed'), (V + 'InvWatch.lean', 'ctrlWatcher'),
    (V + 'InvWatch.lean', 'ctrlOk'), (V + 'InvWatch.lean', 'watchDn'),
    (V + 'InvWatch.lean', 'watchStreamSpec'),
]
# T-forms: (file, old name, new name, substitutions applied to the new text to recover the old)
tforms = [
    (V + 'InvWatchStream.lean', 'watchAuthed', 'watchAuthedT',
     [('watchAuthedT (tag : GName) (T : IProp GF)', 'watchAuthed (tag : GName) (s : Loc)'),
      ('infoBoundT T M', 'infoBoundT (srvTLSId s) M')]),
    (V + 'InvWatch.lean', 'ctrlWatcher', 'ctrlWatcherT',
     [('ctrlWatcherT (tls : Loc → IProp GF) (r', 'ctrlWatcher (r'),
      ('watchAuthedT r.srv.tag (tls r.srv.s)', 'watchAuthed r.srv.tag r.srv.s')]),
    (V + 'InvWatch.lean', 'ctrlOk', 'ctrlOkT',
     [('ctrlOkT (tls : Loc → IProp GF) (r', 'ctrlOk (r'), ('ctrlWatcherT tls r', 'ctrlWatcher r')]),
    (V + 'InvWatch.lean', 'watchDn', 'watchDnT',
     [('watchDnT (tls : Loc → IProp GF) (γs', 'watchDn (γs'), ('ctrlOkT tls r', 'ctrlOk r')]),
    (V + 'InvWatch.lean', 'watchStreamSpec', 'watchStreamSpecT',
     [('watchStreamSpecT (tls : Loc → IProp GF) (γs', 'watchStreamSpec (γs'),
      ('watchDnT tls γs', 'watchDn γs')]),
]


def block(text, name):
    m = re.search(r'^(?:@\[[^\]]*\] )?(?:def|abbrev) ' + re.escape(name) + r' ', text, re.M)
    if not m:
        return None
    rest = text[m.start():]
    return re.sub(r'\s+', ' ', rest.split('\n\n')[0]).strip()


def at(rev, f):
    return subprocess.run(['git', 'show', '%s:%s' % (rev, f)], capture_output=True, text=True).stdout


ok = True
for f, n in moved:
    a, b = block(at(base, f), n), block(open(f).read(), n)
    same = a is not None and a == b
    ok &= same
    print('%-16s %s' % (n, 'body identical' if same else 'DIFFERS'))
for f, old, new, subs in tforms:
    a, b = block(at(base, f), old), block(open(f).read(), new)
    for x, y in subs:
        b = b.replace(x, y)
    same = a is not None and a == b
    ok &= same
    print('%-16s %s' % (new, 'body identical up to the TLS parameter' if same else 'DIFFERS'))
sys.exit(0 if ok else 1)
