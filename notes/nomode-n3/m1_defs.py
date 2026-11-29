# delete the four auth-on definitions (after drop_st0.py) and add the rfl evidence
import sys
D='Proof/go_etcd_io/etcd/server/v3/etcdserver/'
f=D+'KVAuthModel.lean'; s=open(f).read()
reps=[('''/-- **The KV model of the committed log `L` in the mode `on`**, from the start's auth state `st₀`
(the store's state at the server's start) and the start's log. -/
def kvModelOn (γk : KVNames) (L : List EntryModel) : mvcc.Log :=
  (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.1

''',''),('''/-- **The lease table of the committed log `L` in the mode `on`** (auth-lease S3a), from the empty table. -/
def kvLeasesOn (γk : KVNames) (L : List EntryModel) : LeaseTable :=
  (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.2

''',''),('''/-- **The KV state of the committed log `L` in the auth mode `on`**: the mode-`on` model's log and
lease table, from the start's auth state `st₀` (`kvInvOn`'s ghost state). (Auth-lease S3a: moved here
from `ReadOn`, with the table.) -/
@[reducible] def kvStOn (γk : KVNames) (L : List EntryModel) : KVState :=
  kvStateOf (kvModelOn γk L) (kvLeasesOn γk L)

/-- **The mode-`on` model at the server's start is the KV model** (N1b-2: `kvModel` is the fold
from `srvAuthSt0`; the twins merge in N2). -/
theorem kvModelOn_srv (γk : KVNames) (L : List EntryModel) : kvModelOn γk L = kvModel γk L :=
  rfl

theorem kvLeasesOn_srv (γk : KVNames) (L : List EntryModel) :
    kvLeasesOn γk L = kvLeases γk L := rfl

theorem kvStOn_srv (γk : KVNames) (L : List EntryModel) : kvStOn γk L = kvModelSt γk L :=
  rfl
''','''/-! **The auth-on model's names merged into the fold's** (the no-mode plan's N3, milestone 1,
2026-11-29; `notes/nomode-n3.md`). `kvModelOn γk st₀`, `kvLeasesOn γk st₀`, `srvAuthAtLog γk st₀`
(`ProposeOn`) and `kvStOn γk st₀` were the fold from the start auth state `st₀`, always `srvAuthSt0`;
the start state is dropped and the names are `kvModel`, `kvLeases`, `kvAuth` and `kvModelSt`. Each old
body at `srvAuthSt0` is the new definition, by `rfl`: -/

theorem kvModelOn_merged (γk : KVNames) (L : List EntryModel) :
    (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.1 = kvModel γk L := rfl

theorem kvLeasesOn_merged (γk : KVNames) (L : List EntryModel) :
    (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.2 = kvLeases γk L := rfl

theorem srvAuthAtLog_merged (γk : KVNames) (L : List EntryModel) :
    (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).1 = kvAuth γk L := rfl

theorem kvStOn_merged (γk : KVNames) (L : List EntryModel) :
    kvStateOf (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.1
      (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.2 = kvModelSt γk L := rfl
''')]
for a,b in reps:
    assert a in s, a[:60]; s=s.replace(a,b)
open(f,'w').write(s)
f=D+'ProposeOn.lean'; s=open(f).read()
a='''/-- **The auth state after the committed log `L`** in the server's mode-`on` model (from the
start's state `st₀`). -/
def srvAuthAtLog (γk : KVNames) (L : List EntryModel) : auth.AuthState :=
  (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).1

'''
assert a in s; s=s.replace(a,''); open(f,'w').write(s)
