"""fixes.py IN OUT [F1,F2,...]: writes to OUT the fork's EPaxos RMW handler IN
(examples/dsverify/gryff/src/gryff/epaxosrmwhandler.go) with the named fixes (default: all of
ALL), each an exact replacement of the fork's text. fork-fixes.patch is ALL, as a diff.

F1  register gryffproto.TryPreAccept, the type the run loop asserts (gryff-epaxos-trypreaccept-crash)
F2  bcastTryPreAccept sends the TryPreAccept buffer, not the PreAccept one (lab G6)
F3  findPreAcceptConflicts scans from ExecedUpTo+1 (gryff-epaxos-trypreaccept-scan-below-row, lab G7)
F4  findPreAcceptConflicts compares the copy with its arguments, not the package's last TryPreAccept
F5  handleTryPreAccept stops after refusing a lower ballot; replies carry the message's ballot (lab G8)
F6  handleTryPreAcceptReply counts the replicas out of the quorum (notInQuorum)
F7  a TryPreAccept refused for a newer base names no conflicting instance: no InstanceSpace[-1]
F9  handleTryPreAcceptReply: a refusal naming no conflicting instance restarts phase 1
F10 the TryPreAccept proposes the recovery's candidate, the value an OK quorum then accepts
F11 handleTryPreAccept records the pre-accepted copy in the conflict tables (updateConflicts)
F11u F11 for upstream faea8bf's text (run.sh upstream: use F11u, not F11)
F12 findPreAcceptConflicts trusts another instance's dependency on the candidate only once that
    instance is committed (an accepted value that is not chosen can be replaced by a recovery)

NOTPA (not in ALL; use alone) the alternative: recovery never takes the TryPreAccept branch and
    restarts phase 1 instead, as it does when the leader answered (safe where no instance commits on
    the fast path: N = 4, 5 since G18)
"""
import sys
ALL = "F1,F2,F3,F4,F5,F6,F7,F9,F10,F11,F12"
s=open(sys.argv[1]).read()
want=set((sys.argv[3] if len(sys.argv) > 3 else ALL).split(','))
def rep(tag, old, new):
    global s
    if tag not in want: return
    assert s.count(old)==1, (tag, old)
    s=s.replace(old,new)
rep('F1','e.tryPreAcceptRPC = e.R.RegisterRPC(new(epaxosproto.TryPreAccept), e.tryPreAcceptChan)',
    'e.tryPreAcceptRPC = e.R.RegisterRPC(new(gryffproto.TryPreAccept), e.tryPreAcceptChan) // F1')
rep('F2','''  tpa.Base = base
  args := &pa''','''  tpa.Base = base
  args := &tpa // F2 (G6)''')
rep('F3','for i := e.ExecedUpTo[q]; i < e.crtInstance[q]; i++ {','for i := e.ExecedUpTo[q] + 1; i < e.crtInstance[q]; i++ { // F3 (G7)')
rep('F4','if inst.Seq == tpa.Seq && equal(&inst.Deps, &tpa.Deps) {','if inst.Seq == seq && equal(&inst.Deps, &deps) { // F4')
rep('F5','''      tpa.Replica,
      tpa.Instance,
      inst.Status})
  }
''','''      tpa.Replica,
      tpa.Instance,
      inst.Status})
    return // F5
  }
''')
rep('F5','''      FALSE,
      inst.ballot,
      confRep,''','''      FALSE,
      tpa.Ballot, // F5 (G8)
      confRep,''')
rep('F5','e.replyTryPreAccept(tpa.LeaderId, &epaxosproto.TryPreAcceptReply{e.R.Id, tpa.Replica, tpa.Instance, TRUE, inst.ballot, 0, 0, 0})',
    'e.replyTryPreAccept(tpa.LeaderId, &epaxosproto.TryPreAcceptReply{e.R.Id, tpa.Replica, tpa.Instance, TRUE, tpa.Ballot, 0, 0, 0}) // F5 (G8)')
rep('F6','''      if !inst.lb.possibleQuorum[tpar.AcceptorId] {
        notInQuorum++''','''      if !inst.lb.possibleQuorum[q] { // F6
        notInQuorum++''')
rep('F7','''      confRep,
      confInst,
      e.InstanceSpace[confRep][confInst].Status})''','''      confRep,
      confInst,
      confStatus(e, conflict, confRep, confInst)}) // F7''')
if 'F7' in want:
    s += '''
// F7: a refusal for a newer base names no conflicting instance (confRep = -1)
func confStatus(e *EPaxosRMWHandler, conflict bool, q int32, i int32) int8 {
  if !conflict {
    return epaxosproto.NONE
  }
  return e.InstanceSpace[q][i].Status
}
'''
rep('F9','''    inst.lb.possibleQuorum[tpar.AcceptorId] = false
    inst.lb.possibleQuorum[tpar.ConflictReplica] = false''','''    if tpar.ConflictReplica < 0 {
      // F9: refused for a newer base, no conflicting instance: restart phase 1
      inst.lb.tryingToPreAccept = false
      e.startPhase1(tpar.Replica, tpar.Instance, inst.ballot, inst.lb.clientProposals, ir.cmds, len(ir.cmds))
      return
    }
    inst.lb.possibleQuorum[tpar.AcceptorId] = false
    inst.lb.possibleQuorum[tpar.ConflictReplica] = false''')
rep('F10','''      e.bcastTryPreAccept(preply.Replica, preply.Instance, inst.ballot, inst.Cmds, inst.Seq, inst.Deps, inst.Base)''','''      // F10: the TryPreAccept proposes the candidate (ir), the value an OK quorum accepts
      // (handleTryPreAcceptReply), also when the local copy conflicts and keeps its own
      e.bcastTryPreAccept(preply.Replica, preply.Instance, inst.ballot, ir.cmds, ir.seq, ir.deps, ir.base)''')
rep('F11','''        tpa.Instance, tpa.Replica, tpa.Ballot}
    }
    e.replyTryPreAccept(''','''        tpa.Instance, tpa.Replica, tpa.Ballot}
    }
    // F11: a pre-accepted copy is in the conflict tables (a later PreAccept of an interfering
    // command at this replica depends on it), as handlePreAccept records it
    e.updateConflicts(tpa.Command, tpa.Replica, tpa.Instance, tpa.Seq)
    if tpa.Seq >= e.maxSeq {
      e.maxSeq = tpa.Seq + 1
    }
    e.replyTryPreAccept(''')
# F11 for upstream faea8bf's handleTryPreAccept (its pre-accept block differs from our fork's)
rep('F11u', '    e.replyTryPreAccept(tpa.LeaderId, &epaxosproto.TryPreAcceptReply{e.R.Id, tpa.Replica, tpa.Instance, TRUE,',
    '''    // F11: a pre-accepted copy is in the conflict tables (a later PreAccept of an interfering
    // command at this replica depends on it), as handlePreAccept records it
    e.updateConflicts(tpa.Command, tpa.Replica, tpa.Instance, tpa.Seq)
    if tpa.Seq >= e.maxSeq {
      e.maxSeq = tpa.Seq + 1
    }
    e.replyTryPreAccept(tpa.LeaderId, &epaxosproto.TryPreAcceptReply{e.R.Id, tpa.Replica, tpa.Instance, TRUE,''')
rep('F12', '      if inst.Deps[replica] >= instance {',
    '      if inst.Deps[replica] >= instance && inst.Status >= epaxosproto.COMMITTED { // F12')
rep('NOTPA', '    } else if !ir.leaderResponded && ir.preAcceptCount >= (e.R.N/2+1)/2 {',
    '    } else if false && !ir.leaderResponded && ir.preAcceptCount >= (e.R.N/2+1)/2 { // NOTPA')
open(sys.argv[2],'w').write(s)
