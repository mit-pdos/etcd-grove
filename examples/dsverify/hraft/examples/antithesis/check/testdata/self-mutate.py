#!/usr/bin/env python3
"""Self-mutation of the transcription: flips one guard of the checker at a time (MUTANTS below:
file, exact text, replacement, what it breaks), reruns the differential test on a copy of the
package, and reports which mutants the fixtures kill.

    python3 -I testdata/self-mutate.py [--no-targeted] [NAME...]      (from check/; needs go)

--no-targeted leaves out the targeted streams (DIFF_NO_TARGETED=1): the kills of the recorded,
mutated and perturbed streams alone.

A mutant survives when every fixture still agrees with TLC: the guard it flips is then evidenced by
review against the cited lines, not by the differential test (or a targeted stream is owed).
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

here = os.path.dirname(os.path.abspath(__file__))
pkg = os.path.dirname(here)
module_root = os.path.abspath(os.path.join(pkg, "../../.."))

MUTANTS = [
    ("uptodate-index", "raft.go", "m.LastLogIndex >= len(s.Log[k])", "m.LastLogIndex > len(s.Log[k])", "M 116 UpToDate"),
    ("maystart-transfer", "raft.go", "return !s.Cfg.PreVote || s.Transfer[k] || s.IsQuorum(s.PreGranted(k))",
     "return !s.Cfg.PreVote || s.IsQuorum(s.PreGranted(k))", "M 161 MayStartElection's transfer"),
    ("maystart-quorum", "raft.go", "return !s.Cfg.PreVote || s.Transfer[k] || s.IsQuorum(s.PreGranted(k))",
     "return true", "M 161 MayStartElection"),
    ("adopt-greater", "raft.go", "if !(t > s.CurrentTerm[k]) {", "if !(t >= s.CurrentTerm[k]) {", "M 181 AdoptTerm"),
    ("adopt-reached", "raft.go", "\tif !some {\n\t\treturn nil, false\n\t}", "\tif false && !some {\n\t\treturn nil, false\n\t}", "M 182 AdoptTerm's other node"),
    ("mayvote-uptodate", "raft.go", "m.Term == s.CurrentTerm[k] && s.UpToDate(m, k)", "m.Term == s.CurrentTerm[k]", "M 193 MayVote"),
    ("setvotefor-once", "raft.go", "func (s *State) SetVoteFor(k int, c string) (*State, bool) {\n\tif s.VoteTerm[k] == s.CurrentTerm[k] {",
     "func (s *State) SetVoteFor(k int, c string) (*State, bool) {\n\tif false {", "M 198 SetVoteFor"),
    ("setvoteterm-nil", "raft.go", "if s.VoteFor[k] == s.Cfg.Nil {", "if false {", "M 207 SetVoteTerm"),
    ("leader-quorum", "raft.go", "if !s.IsQuorum(s.Granted(k)) {", "if false {", "M 230 BecomeLeader"),
    ("leader-candidate", "raft.go", "func (s *State) BecomeLeader(k int) (*State, bool) {\n\tif s.Role[k] != Candidate {",
     "func (s *State) BecomeLeader(k int) (*State, bool) {\n\tif false {", "M 229 BecomeLeader's role"),
    ("leaderappend-term", "raft.go", "if es[q-1].Term != s.CurrentTerm[k] {", "if false {", "M 244 LeaderAppend"),
    ("prevok", "raft.go", "\tif m.PrevLogIndex == 0 {\n\t\treturn true\n\t}\n\treturn m.PrevLogIndex",
     "\tif true {\n\t\treturn true\n\t}\n\treturn m.PrevLogIndex", "M 299-303 PrevOk"),
    ("hasfirst-term", "raft.go", "if At(s.Log[k], m.PrevLogIndex+q).Term != At(m.Entries, q).Term {\n\t\t\treturn false",
     "if false {\n\t\t\treturn false", "M 308 HasFirst"),
    ("deletesuffix-snap", "raft.go", "if !(m.PrevLogIndex+q > len(s.Snap[k])) {", "if false {", "M 323 DeleteSuffix (R4)"),
    ("storeentries-at-end", "raft.go", "if m.PrevLogIndex+q != len(s.Log[k])+1 {", "if false {", "M 334 StoreEntries"),
    ("install-applied", "raft.go", "if !(len(m.Entries) > s.LastApplied[k]) {", "if false {", "M 402 InstallSnapshot"),
    ("install-snap", "raft.go", "if !(len(m.Entries) > len(s.Snap[k])) {", "if false {", "M 401 InstallSnapshot"),
    ("ledcommit-quorum", "binding.go", "return s.IsQuorum(s.Acked(k, At(s.Log[k], c).Term, c))", "return true", "B 228 LedCommit"),
    ("ledcommit-leader", "binding.go", "if !leadersHas(s.Leaders, LeaderRec{Server: s.name(k), Term: t}) {", "if false && !leadersHas(s.Leaders, LeaderRec{Server: s.name(k), Term: t}) {", "B 227 LedCommit"),
    ("recordedin-term", "binding.go", "if p.T <= t && p.V >= c {", "if p.V >= c {", "B 234 RecordedIn"),
    ("fromled-term", "binding.go", "if !(At(s.Log[k], c).Term <= t) {", "if false {", "B 279 FromLed"),
    ("fromled-entries", "binding.go", "if !EntriesEqual(r.entries(), SubSeq(l, p+1, p+len(r.entries()))) {", "if false {", "B 276 FromLed"),
    ("send-vote-forgotten", "binding.go", "\t\tif !(a || b) {\n\t\t\treturn nil, false\n\t\t}\n\t\treturn s.clone(), true\n\t}\n\tif kind == \"prevote\" {",
     "\t\tif !a {\n\t\t\treturn nil, false\n\t\t}\n\t\t_ = b\n\t\treturn s.clone(), true\n\t}\n\tif kind == \"prevote\" {", "B 312 Send vote"),
    ("send-prevote-first", "binding.go", "if !factsHas(s.Msgs, m) && s.Role[k] == Candidate", "if s.Role[k] == Candidate", "B 319 Send prevote"),
    ("send-snap-lastterm", "binding.go", "if At(r.Entries, ev.req().index()).Term != ev.req().lastTerm() {", "if false {", "B 332 Send snapshot"),
    ("over", "binding.go", "if !(ct > t) {", "if !(ct >= t) {", "B 304 Over"),
    ("reply-vote-held", "binding.go", "if !votesHas(s.Votes, VoteRec{Voter: n, Term: ev.req().term(), Cand: ev.src()}) {", "if false {", "B 350 Reply vote"),
    ("reply-vote-term", "binding.go", "\t\tif !(ev.resp().term() <= s.CurrentTerm[k]) {\n\t\t\treturn nil, false\n\t\t}\n\t\treturn s.commitMove(s.clone(), k, ev)\n\t}\n\tif kind == \"prevote\" {",
     "\t\treturn s.commitMove(s.clone(), k, ev)\n\t}\n\tif kind == \"prevote\" {", "B 355 Reply vote refused"),
    ("reply-prevote-uptodate", "binding.go", "\t\t\tif !s.UpToDate(m, k) {\n\t\t\t\treturn nil, false\n\t\t\t}\n\t\t\tif factsHas",
     "\t\t\tif factsHas", "B 363 Reply prevote"),
    ("reply-append-commit", "binding.go", "\t\t\tif ev.commit() <= m.Commit {\n\t\t\t\tns.CommitIndex = setInt(s.CommitIndex, k, ev.commit())\n\t\t\t\treturn ns, true\n\t\t\t}\n\t\t\treturn s.LateCommit(ns, k, ev.commit())\n\t\t}\n\t\tif !(ev.resp().term() <= s.CurrentTerm[k]) {\n\t\t\treturn nil, false\n\t\t}\n\t\treturn s.commitMove(s.clone(), k, ev)\n\t}\n\tif kind == \"snapshot\" {",
     "\t\t\tif ev.commit() <= m.Commit+1 {\n\t\t\t\tns.CommitIndex = setInt(s.CommitIndex, k, ev.commit())\n\t\t\t\treturn ns, true\n\t\t\t}\n\t\t\treturn s.LateCommit(ns, k, ev.commit())\n\t\t}\n\t\tif !(ev.resp().term() <= s.CurrentTerm[k]) {\n\t\t\treturn nil, false\n\t\t}\n\t\treturn s.commitMove(s.clone(), k, ev)\n\t}\n\tif kind == \"snapshot\" {", "B 384 Reply append"),
    ("reply-append-hasfirst", "binding.go", "\t\t\tif !s.HasFirst(k, m, len(m.Entries)) {\n\t\t\t\treturn nil, false\n\t\t\t}\n\t\t\tns := s.clone()\n\t\t\tns.Msgs = factsAdd(s.Msgs, AckFact(",
     "\t\t\tns := s.clone()\n\t\t\tns.Msgs = factsAdd(s.Msgs, AckFact(", "B 378 Reply append"),
    ("reply-snap-index", "binding.go", "if last != ev.req().index() {", "if false {", "B 397 Reply snapshot"),
    ("return-append-forgotten", "binding.go", "\t\t\tb := s.CurrentTerm[k] > ev.req().term() &&", "\t\t\tb := false && s.CurrentTerm[k] > ev.req().term() &&", "B 428 Return append"),
    ("return-append-index", "binding.go", "m.Index >= ev.req().prevLogIndex()+len(ev.req().entries()) {", "true {", "B 426 Return append"),
    ("fsm-skipped", "binding.go", "\tif s.Skipped(k, q) {\n\t\treturn nil, false\n\t}\n\tns, ok := s.SeeCommit", "\tns, ok := s.SeeCommit", "B 486 FsmApply"),
    ("fsm-commit", "binding.go", "\t// Apply, k - lastApplied[n] times.\n\tif !(q <= ns.CommitIndex[k]) {", "\t// Apply, k - lastApplied[n] times.\n\tif false {", "B 489 FsmApply"),
    ("seecommit-commit", "binding.go", "\tif !(c <= m.Commit) {\n\t\treturn nil, false\n\t}", "", "B 467 SeeCommit"),
    ("lateapply-entry", "binding.go", "return At(s.Snap[k], ev.index()) == ev.entry()", "return true", "B 476 LateApply"),
    ("boot-undo", "binding.go", "if s.Undo[k] != nil && !cur {", "if false && s.Undo[k] != nil && !cur {", "B 139-144 Boot undo"),
    ("recovered-first", "binding.go", "BootFirst(ev) == b+1 ||", "false ||", "B 106 Recovered's front"),
    ("recovered-junk", "binding.go", "second := s.Junk[k] != 0 && ev.lastIndex() == s.JunkAt(k)", "second := false", "B 107 Recovered junk"),
    ("efflog", "binding.go", "if b >= len(l) && len(sn) >= len(l) {", "if b >= len(l) {", "B 90 EffLog"),
    ("garbage-count", "binding.go", "return s.CurrentTerm[k] > m.Term || Count(s.Done[k], m) <= 0", "return s.CurrentTerm[k] > m.Term || Count(s.Done[k], m) < 0", "B 603 Garbage"),
    ("garbage-pending", "binding.go", "if s.Pending[k] != nil && s.Pending[k].Equal(m) {\n\t\t\treturn false", "if false {\n\t\t\treturn false", "B 601 Garbage"),
    ("garbage-ack", "binding.go", "if l.Server == m.Dst && l.Term >= m.Term && !s.Over(l.Term) {", "if false && l.Server == m.Dst {", "B 615 Garbage ack"),
    ("gcbatch", "binding.go", "const GCBatch = 32", "const GCBatch = 33", "B 27 GCBatch"),
    ("gc-staleled", "binding.go", "return len(s.Garbage()) >= GCBatch || len(s.StaleLed()) != 0", "return len(s.Garbage()) >= GCBatch", "B 623 GC"),
    ("logdelete-compacted", "binding.go", "if s.Junk[k] <= 0 && ev.to() <= s.Base[k] {", "if s.Junk[k] <= 0 && ev.to() < s.Base[k] {", "B 196 LogDelete"),
    ("replaces-firstdiff", "binding.go", "if !(s.FirstDiff(k, m) > len(s.Snap[k])) {", "if false {", "B 526 SnapStore"),
    ("take-skipped", "binding.go", "if s.Skipped(k, q+1) {", "if s.Skipped(k, q) {", "B 546 SnapStore take"),
    ("snapreq-range", "binding.go", "q.index() <= len(s.LedLog.Get(q.term()))", "q.index() < len(s.LedLog.Get(q.term()))", "B 52 SnapReq"),
    ("pending-choose", "binding.go", "if compareAppend(f, best) < 0 {", "if compareAppend(f, best) > 0 {", "B 593 CHOOSE"),
    ("junk-boot", "binding.go", "\t\tif s.Junk[k] != 0 && BootSnapIndex(ev) == len(s.Snap[k]) && ev.lastIndex() == s.JunkAt(k) {", "\t\tif false {", "B 783 junk'"),
    ("track-logmatching", "binding.go", "if b != k && !Matching(out.Log[k], s.Log[b]) {", "if false && b != k {", "B 698 LogMatching"),
    ("track-beyondconfirmed", "binding.go", "if adv && rec.Follower && rec.C > out.Confirmed[k].Index {", "if false {", "B 704 CommitBeyondConfirmed"),
    ("track-restarted", "binding.go", "if !restarted && out.CurrentTerm[k] < s.CurrentTerm[k] {", "if out.CurrentTerm[k] < s.CurrentTerm[k] {", "B 702 TermMonotonic"),
    ("track-applied", "binding.go", "if !restarted && out.LastApplied[k] < s.LastApplied[k] {", "if false {", "B 711 AppliedMonotonic"),
    ("track-leadercompleteness", "binding.go", "if !lc && s.Role[k] != Leader && out.Role[k] == Leader { // won", "if false { // won", "B 694 LeaderCompleteness"),
]


def run(names):
    killed, survived = [], []
    for name, f, old, new, what in MUTANTS:
        if names and name not in names:
            continue
        tmp = tempfile.mkdtemp(prefix="selfmut-")
        try:
            text = open(os.path.join(pkg, f)).read()
            if text.count(old) != 1:
                print("%-26s NOT APPLICABLE (text found %d times)" % (name, text.count(old)))
                continue
            p = os.path.join(tmp, f)
            open(p, "w").write(text.replace(old, new))
            # Build the package with the mutated file in place of the real one (go's -overlay).
            overlay = os.path.join(tmp, "overlay.json")
            json.dump({"Replace": {os.path.join(pkg, f): p}}, open(overlay, "w"))
            env = dict(os.environ, CGO_ENABLED="0", GOWORK="off")
            if NO_TARGETED:
                env["DIFF_NO_TARGETED"] = "1"
            r = subprocess.run(["go", "test", "-vet=off", "-count=1", "-overlay", overlay, "-run", "TestDifferential$",
                                "./examples/antithesis/check/"], cwd=module_root, env=env, capture_output=True, text=True)
            fails = [l for l in r.stdout.splitlines() if "diff_test.go" in l and ("Go " in l or "differ" in l or "distinct" in l)]
            if "build failed" in r.stdout + r.stderr or "setup failed" in r.stdout + r.stderr:
                print("%-26s BUILD FAILED %s" % (name, (r.stdout + r.stderr)[-300:]), flush=True)
                continue
            if r.returncode != 0:
                killed.append(name)
                print("%-26s killed   (%d failing lines) %s" % (name, len(fails), what), flush=True)
            else:
                survived.append(name)
                print("%-26s SURVIVED %s" % (name, what), flush=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    print("killed %d of %d; survivors: %s" % (len(killed), len(killed) + len(survived), " ".join(survived)))


NO_TARGETED = "--no-targeted" in sys.argv
run([a for a in sys.argv[1:] if a != "--no-targeted"])
