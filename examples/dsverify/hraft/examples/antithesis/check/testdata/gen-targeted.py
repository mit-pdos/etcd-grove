#!/usr/bin/env python3
"""Hand-built report streams, each ending at a step that one guard of the binding refuses or a
property it flags (or, for a few, accepts), with TLC's verdict on each, for the differential test
(diff_test.go). They reach what the recorded streams, mutate.py's cases and the perturbations do
not: the violations (no other fixture is VIOLATED) and the guards that survive the self-mutation
of the transcription (self-mutate.py).

    HRF=/path/to/hashicorp-raft-formalized python3 -I testdata/gen-targeted.py [--no-tlc]

Writes testdata/targeted/<name>.ndjson.gz, testdata/verdicts-targeted.txt (source `targeted`) and
testdata/extras-targeted.txt. --no-tlc writes only the streams (verdicts "?").
Every stream uses RaftBindingNoPV.cfg (three servers, no pre-vote) unless its case says otherwise.
"""
import gzip
import json
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import tlcrun  # noqa: E402

CONFIG = {"e": "", "type": "config", "value": ""}


def E(term, typ="noop", value=""):
    return {"term": term, "type": typ, "value": value}


class S:
    """A stream being built, with each node's term and log as its reports leave them."""

    def __init__(self, n=3):
        self.N = ["raft%d" % i for i in range(1, n + 1)]
        self.ev = []
        self.term = {x: 1 for x in self.N}
        self.log = {x: [E(1, "config")] for x in self.N}

    def add(self, node, e, **kw):
        d = dict(kw, node=node, e=e)
        self.ev.append(d)
        return self

    def boot_all(self):
        """Each node boots on empty stores (not yet ready) and bootstraps the configuration entry."""
        for x in self.N:
            self.add(x, "boot", term=0, voteTerm=0, voteFor="", lastIndex=0, lastTerm=0, snapIndex=0,
                     snapTerm=0, firstIndex=0)
            self.add(x, "log.store", first=1, entries=[E(1, "config")])
        return self

    def set(self, x, key, value):
        if key == "CurrentTerm":
            self.term[x] = value
        return self.add(x, "stable.set", key=key, value=value)

    def last(self, x):
        return len(self.log[x]), (self.log[x][-1]["term"] if self.log[x] else 0)

    def campaign(self, c, vote_self=True):
        """c becomes candidate for its next term and votes for itself."""
        self.add(c, "role", role="candidate")
        t = self.term[c] + 1
        self.set(c, "CurrentTerm", t)
        if vote_self:
            self.set(c, "LastVoteCand", c)
            self.set(c, "LastVoteTerm", t)
        return t

    def vote_req(self, c):
        li, lt = self.last(c)
        return {"term": self.term[c], "lastLogIndex": li, "lastLogTerm": lt}

    def ask(self, c, v, grant=True, writes=True, req=None):
        """c asks v for its vote in c's term; v adopts the term, votes and replies."""
        r = req or self.vote_req(c)
        t = r["term"]
        self.add(c, "rpc.send", kind="vote", peer=v, req=r)
        if writes:
            if self.term[v] < t:
                self.set(v, "CurrentTerm", t)
                self.add(v, "role", role="follower")
            if grant:
                self.set(v, "LastVoteCand", c)
                self.set(v, "LastVoteTerm", t)
        self.add(v, "rpc.reply", kind="vote", src=c, req=r, resp={"term": t, "granted": grant}, commit=0)
        self.add(c, "rpc.return", kind="vote", peer=v, req=r, resp={"term": t, "granted": grant})
        return self

    def elect(self, c, voters):
        self.campaign(c)
        for v in voters:
            self.ask(c, v)
        self.add(c, "role", role="leader")
        return self

    def lead_append(self, l, entries):
        first = len(self.log[l]) + 1
        self.log[l] = self.log[l] + entries
        return self.add(l, "log.store", first=first, entries=entries)

    def req(self, l, prev, entries=None, commit=0, term=None):
        """A request of l's current term (or term) after index prev of l's log."""
        entries = self.log[l][prev:] if entries is None else entries
        return {"term": term or self.term[l], "prevLogIndex": prev,
                "prevLogTerm": self.log[l][prev - 1]["term"] if prev > 0 else 0, "entries": entries, "commit": commit}

    def exchange(self, l, f, r, kind="append", store=True, reply=True, fcommit=0, success=True, ret=True):
        """l sends r to f; f stores its entries (if it lacks them) and replies with commit fcommit."""
        self.add(l, "rpc.send", kind=kind, peer=f, req=r)
        self.add(f, "rpc.recv", kind="append", src=l, req=r)
        if self.term[f] < r["term"]:
            self.set(f, "CurrentTerm", r["term"])
            self.add(f, "role", role="follower")
        if store and r["entries"]:
            first = r["prevLogIndex"] + 1
            self.log[f] = self.log[f][:first - 1] + r["entries"]
            self.add(f, "log.store", first=first, entries=r["entries"])
        if reply:
            resp = {"term": r["term"], "success": success, "lastLog": len(self.log[f])}
            self.add(f, "rpc.reply", kind="append", src=l, req=r, resp=resp, commit=fcommit)
            if ret:
                self.add(l, "rpc.return", kind=kind, peer=f, req=r, resp=resp)
        return self

    def base(self):
        """raft1 leads term 2 with raft2's vote, appends a noop that raft2 and raft3 store, and
        commits it (a heartbeat to raft2 with commit 2)."""
        self.boot_all()
        self.elect("raft1", ["raft2"])
        self.lead_append("raft1", [E(2)])
        self.exchange("raft1", "raft2", self.req("raft1", 1))
        self.exchange("raft1", "raft3", self.req("raft1", 1), reply=False)
        self.exchange("raft1", "raft2", self.req("raft1", 2, commit=2), kind="heartbeat", fcommit=2)
        return self

    def snap_install(self, l, f, index, store=True, reply=True, ret=True, commit=0):
        """l sends f an InstallSnapshot request of its term at `index` (its log's prefix); f
        receives it, installs it (store) and replies with success (reply, and l's return: ret)."""
        lt = self.log[l][index - 1]["term"]
        r = {"term": self.term[l], "index": index, "lastTerm": lt}
        self.add(l, "rpc.send", kind="snapshot", peer=f, req=r)
        self.add(f, "rpc.recv", kind="snapshot", src=l, req=r)
        if store:
            self.add(f, "snap.store", kind="install", index=index, term=lt, commit=commit)
        if reply:
            resp = {"term": self.term[l], "success": True}
            self.add(f, "rpc.reply", kind="snapshot", src=l, req=r, resp=resp, commit=commit)
            if ret:
                self.add(l, "rpc.return", kind="snapshot", peer=f, req=r, resp=resp)
        return r


CASES = {}


def case(cfg="RaftBindingNoPV.cfg"):
    def reg(f):
        CASES[f.__name__.replace("_", "-")] = (f, cfg)
        return f
    return reg


@case()
def commit_beyond_confirmed():
    """raft3 stored the term-2 entry; in term 3 it acks a heartbeat after index 1 carrying commit
    2 and commits 2, beyond the prefix term 3's leader confirmed (index 1): VIOLATED
    CommitBeyondConfirmed (what patch R5 keeps the code from doing)."""
    s = S().base()
    s.add("raft1", "role", role="candidate")
    s.set("raft1", "CurrentTerm", 3)
    s.set("raft1", "LastVoteCand", "raft1")
    s.set("raft1", "LastVoteTerm", 3)
    s.ask("raft1", "raft2")
    s.add("raft1", "role", role="leader")
    s.set("raft3", "CurrentTerm", 3)
    s.add("raft3", "role", role="follower")
    s.exchange("raft1", "raft3", s.req("raft1", 1, entries=[], commit=2), kind="heartbeat", fcommit=2)
    return s


@case()
def election_safety_lying_boot():
    """raft2 votes for raft1 in term 2 and grants it; raft1 leads. raft2 then boots reporting the
    state before its LastVoteTerm write (as if it had been lost), so the binding takes the vote
    back; it votes for raft3 in term 2, which leads too: VIOLATED ElectionSafety."""
    s = S().boot_all()
    s.elect("raft1", ["raft2"])
    s.add("raft2", "boot", term=2, voteTerm=0, voteFor="raft1", lastIndex=1, lastTerm=1, snapIndex=0, snapTerm=0,
          firstIndex=1)
    s.campaign("raft3")
    s.ask("raft3", "raft2", writes=False)
    s.ev.pop()
    s.ev.pop()
    s.set("raft2", "LastVoteCand", "raft3")
    s.set("raft2", "LastVoteTerm", 2)
    r = s.vote_req("raft3")
    s.add("raft2", "rpc.reply", kind="vote", src="raft3", req=r, resp={"term": 2, "granted": True}, commit=0)
    s.add("raft3", "role", role="leader")
    return s


@case()
def leader_from_follower():
    """raft1 gets a quorum of votes in term 2, steps down to follower and then reports leader:
    REJECTED (BecomeLeader needs a candidate, M 229)."""
    s = S().boot_all()
    s.campaign("raft1")
    s.ask("raft1", "raft2")
    s.add("raft1", "role", role="follower")
    s.add("raft1", "role", role="leader")
    return s


@case()
def vote_for_shorter_log():
    """raft2 holds a term-2 entry; raft3, whose log ends at index 1, asks for its vote in term 3
    and raft2 records it: REJECTED (MayVote's UpToDate, M 193)."""
    s = S().boot_all()
    s.elect("raft1", ["raft2"])
    s.lead_append("raft1", [E(2)])
    s.exchange("raft1", "raft2", s.req("raft1", 1))
    s.set("raft3", "CurrentTerm", 2)
    s.campaign("raft3")
    s.ask("raft3", "raft2")
    return s


@case()
def vote_twice_same_candidate():
    """raft2, having recorded its vote for raft1 in term 2, writes the candidate again: REJECTED
    (SetVoteFor needs voteTerm # currentTerm, M 198)."""
    s = S().boot_all()
    s.campaign("raft1")
    s.ask("raft1", "raft2")
    s.set("raft2", "LastVoteCand", "raft1")
    return s


@case()
def ack_past_log():
    """raft3, whose log ends at index 2, acknowledges a heartbeat after index 3: REJECTED
    (PrevOk, M 299-303)."""
    s = S().base()
    s.lead_append("raft1", [E(2, "command", "v")])
    s.exchange("raft1", "raft3", s.req("raft1", 3, commit=0), kind="heartbeat")
    return s


@case()
def ack_conflicting_entry():
    """raft1 led term 2 and stored a noop at index 2 alone; raft2 leads term 3 with raft3's vote
    and sends raft1 its own term-3 entry at index 2; raft1 acknowledges without deleting its
    entry: REJECTED (HasFirst, M 305-308)."""
    s = S().boot_all()
    s.elect("raft1", ["raft2"])
    s.lead_append("raft1", [E(2)])
    s.set("raft3", "CurrentTerm", 2)
    s.add("raft3", "role", role="follower")
    s.elect("raft2", ["raft3"])
    s.lead_append("raft2", [E(3)])
    s.exchange("raft2", "raft1", s.req("raft2", 1), store=False)
    return s


@case()
def repeat_take_after_restart():
    """raft2 commits index 2 and takes a snapshot at 2; it restarts from it (commitIndex 0 in the
    model) and reports a take at 2 again with commit 2. SnapStore is no step (B 540-543), but
    CommitRec (B 663-667) reads pending[raft2][1] with nothing pending: TLC's evaluation error
    (a hole of the binding, not of the code: hashicorp/raft refuses a snapshot with nothing new)."""
    s = S().base()
    s.add("raft2", "snap.store", kind="take", index=2, term=2, commit=2)
    s.add("raft2", "boot", term=2, voteTerm=2, voteFor="raft1", lastIndex=2, lastTerm=2, snapIndex=2,
          snapTerm=2, firstIndex=1)
    s.add("raft2", "snap.store", kind="take", index=2, term=2, commit=2)
    return s


@case()
def adopt_unreached_term():
    """raft2 writes term 5, which no node has reached: REJECTED (AdoptTerm, M 182)."""
    s = S().base()
    s.set("raft2", "CurrentTerm", 5)
    return s


@case()
def late_vote_send():
    """raft3 reports sending a term-1 vote request that was never a fact (its log was never
    that): every node has left term 1, so it may have been forgotten: ACCEPTED (Send vote, B 312)."""
    s = S().base()
    s.add("raft3", "rpc.send", kind="vote", peer="raft2", req={"term": 1, "lastLogIndex": 7, "lastLogTerm": 1})
    return s


@case()
def vote_refusal_later_term():
    """raft2 refuses a vote, replying with a term it has not reached: REJECTED (Reply vote, B 355)."""
    s = S().boot_all()
    s.campaign("raft1")
    s.ask("raft1", "raft2", grant=False)
    s.ev.pop()
    s.ev[-1]["resp"]["term"] = 4
    return s


@case()
def return_forgotten_ack():
    """In term 3, raft1 reports a successful return of a term-2 append to raft3 that raft3 never
    acknowledged: raft1 has left term 2 and its commit covers the request, so the ack may have
    been forgotten: ACCEPTED (Return append, B 427-429)."""
    s = S().base()
    s.campaign("raft1")
    r = {"term": 2, "prevLogIndex": 1, "prevLogTerm": 1, "entries": [E(2)], "commit": 0}
    s.add("raft1", "rpc.return", kind="append", peer="raft3", req=r, resp={"term": 2, "success": True, "lastLog": 2})
    return s


@case()
def boot_undoes_last_write():
    """raft2 writes its vote's candidate for raft1 in term 2 and restarts reporting the state
    before that write (the write was lost): ACCEPTED (Boot's undo, B 139-144)."""
    s = S().boot_all()
    s.campaign("raft1")
    s.add("raft1", "rpc.send", kind="vote", peer="raft2", req=s.vote_req("raft1"))
    s.set("raft2", "CurrentTerm", 2)
    s.add("raft2", "role", role="follower")
    s.set("raft2", "LastVoteCand", "raft1")
    s.add("raft2", "boot", term=2, voteTerm=0, voteFor="", lastIndex=1, lastTerm=1, snapIndex=0, snapTerm=0,
          firstIndex=1)
    return s


@case()
def boot_lower_term_undo():
    """raft3 adopts term 2 and restarts reporting term 1 (the write was lost): its term goes
    down on a restart, which TermMonotonic allows: ACCEPTED (B 702)."""
    s = S().boot_all()
    s.elect("raft1", ["raft2"])
    s.set("raft3", "CurrentTerm", 2)
    s.add("raft3", "boot", term=1, voteTerm=0, voteFor="", lastIndex=1, lastTerm=1, snapIndex=0, snapTerm=0,
          firstIndex=1)
    return s


@case()
def apply_past_pending_commit():
    """raft2 handles a request carrying commit 2 and applies the command at index 3, reporting
    commit 3 before its reply: no leader commit explains 3 at raft2 and the request's commit is 2:
    REJECTED (SeeCommit, B 467)."""
    s = S().base()
    s.lead_append("raft1", [E(2, "command", "v")])
    r = s.req("raft1", 2, commit=2)
    s.add("raft1", "rpc.send", kind="append", peer="raft2", req=r)
    s.add("raft2", "rpc.recv", kind="append", src="raft1", req=r)
    s.add("raft2", "log.store", first=3, entries=r["entries"])
    s.add("raft2", "fsm.apply", index=3, entry=E(2, "command", "v"), commit=3)
    return s


@case()
def leader_lacking_commit():
    """raft1 commits its term-2 entry with raft2's ack (a heartbeat carrying commit 2); raft2
    restarts reporting its log before storing that entry (the write was lost), so the binding
    takes it back; raft2 then wins term 3 with raft3's vote and leads without the committed entry:
    VIOLATED LeaderCompleteness."""
    s = S().boot_all()
    s.elect("raft1", ["raft2"])
    s.lead_append("raft1", [E(2)])
    s.exchange("raft1", "raft2", s.req("raft1", 1))
    s.add("raft1", "rpc.send", kind="heartbeat", peer="raft3", req=s.req("raft1", 2, commit=2))
    s.add("raft2", "boot", term=2, voteTerm=2, voteFor="raft1", lastIndex=1, lastTerm=1, snapIndex=0, snapTerm=0,
          firstIndex=1)
    s.log["raft2"] = s.log["raft2"][:1]
    s.elect("raft2", ["raft3"])
    return s


def snap_trace(upto):
    """The first `upto` events of Antithesis's recorded traces/snap, parsed."""
    with gzip.open(os.path.join(here, "traces", "snap.ndjson.gz"), "rt") as f:
        return [json.loads(l) for _, l in zip(range(upto), f)]


@case("RaftBinding.cfg")
def snapshot_send_wrong_last_term():
    """traces/snap up to its first InstallSnapshot request (event 3425), sent with a last term
    one lower than the leader's log has at the snapshot's index: REJECTED (Send snapshot, B 332)."""
    s = S()
    s.ev = snap_trace(3425)
    s.ev[-1]["req"]["lastTerm"] -= 1
    return s


@case("RaftBinding.cfg")
def snapshot_reply_wrong_index():
    """traces/snap up to its first successful InstallSnapshot reply, whose request's index is one
    more than the installed snapshot's: REJECTED (Reply snapshot, B 397)."""
    L = snap_trace(12511)
    k = next(i for i, e in enumerate(L) if e["e"] == "rpc.reply" and e["kind"] == "snapshot" and e["resp"]["success"])
    s = S()
    s.ev = L[:k + 1]
    s.ev[-1]["req"]["index"] += 1
    return s


@case()
def install_below_applied():
    """raft2 applies the command at index 3 (committed by raft1's heartbeat); raft1 then sends it
    a snapshot at 3, which raft2's log continues, and raft2 reports installing it: REJECTED
    (InstallSnapshot needs Len(m.entries) > lastApplied, M 402)."""
    s = S().base()
    s.lead_append("raft1", [E(2, "command", "v")])
    s.exchange("raft1", "raft2", s.req("raft1", 2))
    s.exchange("raft1", "raft2", s.req("raft1", 3, commit=3), kind="heartbeat", fcommit=3)
    s.add("raft2", "fsm.apply", index=3, entry=E(2, "command", "v"), commit=3)
    s.snap_install("raft1", "raft2", 3, commit=3)
    return s


@case()
def late_apply_wrong_entry():
    """raft3 installs raft1's snapshot at 2 and, before replying, reports applying at index 2 a
    command the snapshot does not hold: REJECTED (LateApply needs snap[n][ev.index] = ev.entry,
    B 476; FsmApply's own guard needs an index above lastApplied)."""
    s = S().base()
    s.snap_install("raft1", "raft3", 2, reply=False)
    s.add("raft3", "fsm.apply", index=2, entry=E(2, "command", "x"), commit=0)
    return s


def replaced_log():
    """raft1 leads term 2 and appends two noops alone; raft2 leads term 3 with raft3's vote,
    appends a term-3 noop that raft3 stores, and commits it; raft1 adopts term 3 and installs
    raft2's snapshot at 2, which replaces its conflicting log of 3 entries (junk 3, B 778)."""
    s = S().boot_all()
    s.elect("raft1", ["raft2"])
    s.lead_append("raft1", [E(2), E(2)])
    s.set("raft3", "CurrentTerm", 2)
    s.add("raft3", "role", role="follower")
    s.set("raft2", "CurrentTerm", 2)
    s.add("raft2", "role", role="follower")
    s.elect("raft2", ["raft3"])
    s.lead_append("raft2", [E(3)])
    s.exchange("raft2", "raft3", s.req("raft2", 1))
    s.exchange("raft2", "raft3", s.req("raft2", 2, commit=2), kind="heartbeat", fcommit=2)
    s.set("raft1", "CurrentTerm", 3)
    s.add("raft1", "role", role="follower")
    s.snap_install("raft2", "raft1", 2, reply=False)
    # raft1 restarts before deleting the old log: its store still ends at index 3.
    s.add("raft1", "boot", term=3, voteTerm=2, voteFor="raft1", lastIndex=3, lastTerm=2, snapIndex=2,
          snapTerm=3, firstIndex=1)
    return s


@case()
def boot_with_replaced_log():
    """replaced_log: raft1's boot reports the old log's last index 3 beside the snapshot at 2:
    ACCEPTED (Recovered's second disjunct, junk[n] # 0 and ev.lastIndex = JunkAt(n), B 107)."""
    return replaced_log()


@case()
def boot_then_delete_replaced_log():
    """replaced_log, then raft1 deletes the old log (1..3): the boot kept junk (B 782-785), so the
    delete is the old log's: ACCEPTED (LogDelete's first disjunct, B 194)."""
    s = replaced_log()
    s.add("raft1", "log.delete", first=1, **{"from": 1, "to": 3})
    return s


def main():
    tlc = "--no-tlc" not in sys.argv
    os.makedirs(os.path.join(here, "targeted"), exist_ok=True)
    jobs, meta = [], []
    for name, (f, cfg) in CASES.items():
        s = f()
        lines = [json.dumps(dict(e, k=i + 1), separators=(",", ":"), sort_keys=True) + "\n" for i, e in enumerate(s.ev)]
        if any("seq" in e for e in s.ev):
            # Derived from a recorded trace: keep its k.
            lines = [json.dumps(e, separators=(",", ":"), sort_keys=True) + "\n" for e in s.ev]
        with gzip.open(os.path.join(here, "targeted", name + ".ndjson.gz"), "wt", compresslevel=9) as g:
            g.writelines(lines)
        jobs.append((lines, cfg))
        meta.append((name, cfg))
    results = tlcrun.check_all(jobs) if tlc else [("?", "") for _ in jobs]
    with open(os.path.join(here, "verdicts-targeted.txt"), "w") as vf, \
            open(os.path.join(here, "extras-targeted.txt"), "w") as xf:
        for (name, cfg), (v, x) in zip(meta, results):
            vf.write("targeted targeted/%s.ndjson.gz %s 0 %s\n" % (name, cfg, v))
            if x:
                xf.write("targeted/%s.ndjson.gz %s\n" % (name, x))
            print(name, v[:120])


main()
