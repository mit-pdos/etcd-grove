# after rename_on.py: the uses of the deleted *_srv lemmas, and proofs the rename broke
D='Proof/go_etcd_io/etcd/server/v3/etcdserver/'
edits={'ServerOnDefs.lean':[('  · rw [← kvModelOn_srv]\n    iintro #Hk #HA','  · iintro #Hk #HA')],
'ApplyNormalOn.lean':[('  · rw [← kvModelOn_srv]\n    unfold kvModel kvFold','  · unfold kvModel kvFold')],
'ApplyAllSnap.lean':[('simp only [srvApplyKVM_true, ← kvModelOn_srv] at hS','simp only [srvApplyKVM_true] at hS')],
'ReadOn.lean':[('rw [srvKVCoreM_true, ← kvModelOn_srv]','rw [srvKVCoreM_true]')],
'EtcdServer__applySnapshot.lean':[('· rw [← kvModelOn_srv]; unfold kvModel kvFold','· unfold kvModel kvFold')],
'AuthTie.lean':[('  simp only [auth.bump, auth.bootState, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h hb ⊢','  simp only [srvAuthSt0, auth.bump, auth.bootState, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h hb ⊢')],
}
for f,l in edits.items():
    s=open(D+f).read()
    for a,b in l:
        assert a in s,(f,a); s=s.replace(a,b)
    open(D+f,'w').write(s)
more={'ReadOn.lean':[('''  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod kv_fire_reads_on γk L (kvRoom_modelOn''','''  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]
  imod kv_fire_reads_on γk L (kvRoom_modelOn''')]}
for f,l in more.items():
    s=open(D+f).read()
    for a,b in l:
        assert a in s,(f,a); s=s.replace(a,b)
    open(D+f,'w').write(s)
RW='rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]'
more2={'ReadOn.lean':[('''    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    itrivial''','''    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; '''+RW+'''; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    itrivial'''),('''    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    iintro !>
    iexact HQs''','''    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; '''+RW+'''; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    iintro !>
    iexact HQs''')],
'AuthTieRead.lean':[('rw [show auth.bump auth.bootState = srvAuthSt0 from rfl, ← hL]','rw [← hL]')],
'SnapAuthRecover.lean':[('hpre (by rw [Hlast, hsa]; rfl) (by simp) (by simp)','hpre (by rw [Hlast, hsa] <;> rfl) (by simp) (by simp)'),
  ('  · simp only [srvAuthSt0] at *; iframe Htie HA\' Hown','  · iframe Htie HA\' Hown'),
  ('    exact ⟨by simp only [srvAuthSt0] at *; omega, hsmall⟩','    exact ⟨by (try simp only [srvAuthSt0] at *); omega, hsmall⟩')]}
for f,l in more2.items():
    s=open(D+f).read()
    for a,b in l:
        assert a in s,(f,a); s=s.replace(a,b)
    open(D+f,'w').write(s)
# qualified applications (drop_st0.py matches unqualified names only)
E='Proof/github_com/mit_pdos/etcd_grove/examples/etcd/'
for f,a,b in [(E+'authN/Main.lean','etcd_auth.stateHistOk_boot γk srvAuthSt0 ps','etcd_auth.stateHistOk_boot γk ps'),
              (E+'auth3/Main.lean','etcd_auth.stateHistOk_boot ρ₁.rd.kv srvAuthSt0 ps','etcd_auth.stateHistOk_boot ρ₁.rd.kv ps'),
              (E+'authlease/Main.lean','etcd_auth.kvModelOn_boot γk srvAuthSt0 ps','etcd_auth.kvModelOn_boot γk ps')]:
    s=open(f).read(); assert a in s,(f,a); s=s.replace(a,b); open(f,'w').write(s)
# N2's evidence for kvModelM keeps the old auth-on body literally (its kvModelOn is gone)
f=D+'KVModelM.lean'; s=open(f).read()
s=s.replace('| true => kvModel γk srvAuthSt0 L`; both cases','| true => kvModelOn γk srvAuthSt0 L` (`kvModelOn`, the fold from `srvAuthSt0`, is `kvModel` since N3\'s milestone 1); both cases')
assert s.count('      | true => kvModel γk L) = kvModel γk L')==3
s=s.replace('      | true => kvModel γk L) = kvModel γk L','      | true => (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).2.1) = kvModel γk L')
open(f,'w').write(s)
f=D+'EtcdServer__applyEntryNormal.lean'; s=open(f).read()
a='`(sa, x.log, kvLeases γr.kv srvAuthSt0 A)`'; assert a in s; s=s.replace(a,'`(sa, x.log, kvLeases γr.kv A)`'); open(f,'w').write(s)
for f,a,b in [(E+'auth3/AuthFixed.lean','rw [show auth.bump auth.bootState = srvAuthSt0 from rfl, ← hL] at h','rw [← hL] at h'),
              (D+'EtcdServer__applyEntryNormal.lean','unfold kvAuth kvFold; rw [show auth.bump auth.bootState = srvAuthSt0 from rfl, ← Hxl]','unfold kvAuth kvFold; rw [← Hxl]'),
              (D+'ApplyAllSnap.lean','have hxm : x\'.log = kvModel γr.kv A\' := by rw [hxl]; rfl','have hxm : x\'.log = kvModel γr.kv A\' := by rw [hxl] <;> rfl')]:
    s=open(f).read(); assert a in s,(f,a); s=s.replace(a,b); open(f,'w').write(s)
