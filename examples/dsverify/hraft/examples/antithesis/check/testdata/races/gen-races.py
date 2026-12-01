#!/usr/bin/env python3
"""The tracer race S (notes/hraft-antithesis-h2-refinement.md, 12.0 S and 12.0.S): syncRole reports
a role without first reporting an answered TimeoutNow reply. Writes, next to this script:

- syncrole-before-timeoutnow-reply.ndjson: the stream the tracer (tracer/*.go, as of 3ead5e4075)
  emits in the interleaving below; check.Check (RaftBinding.cfg, pre-vote on) REJECTS its last event;
- syncrole-before-timeoutnow-reply-fixed.ndjson: the same run with the reply reported before the
  follower role (what syncRole emits if it flushes the reply first); ACCEPTED.

    python3 -I gen-races.py

Every event says which goroutine emits it (G: comments). Three servers raft1..raft3, deployed as
server.go does (BootstrapCluster, then Boot, then NewRaft, which writes the term back).
"""
import json
import os

here = os.path.dirname(os.path.abspath(__file__))
ev = []


def add(node, e, **kw):
    ev.append(dict(kw, node=node, e=e))


def E(term, typ):
    return {"term": term, "type": typ, "value": ""}


def vreq(t, li=2, lt=2):
    return {"term": t, "lastLogIndex": li, "lastLogTerm": lt}


def stream(fixed):
    ev.clear()
    # --- boot (each server's run goroutine: Boot, then NewRaft's setCurrentTerm(1), a pre write).
    for n in ("raft1", "raft2", "raft3"):
        add(n, "boot", term=1, voteTerm=0, voteFor="", firstIndex=1, lastIndex=1, lastTerm=1, snapIndex=0,
            snapTerm=0)
        add(n, "stable.set", key="CurrentTerm", value=1)
    # --- raft1 wins term 2 by pre-vote with raft2 (raft3 hears nothing yet).
    add("raft1", "role", role="candidate")                        # raft1 main: runFollower's timeout, observer
    pv = vreq(2, 1, 1)
    add("raft1", "rpc.send", kind="prevote", peer="raft2", req=pv)  # raft1 preElectSelf goroutine
    add("raft2", "rpc.reply", kind="prevote", src="raft1", req=pv,  # raft2 deliverer (flushReply)
        resp={"term": 2, "granted": True}, commit=0)
    add("raft1", "rpc.return", kind="prevote", peer="raft2", req=pv, resp={"term": 2, "granted": True})
    add("raft1", "stable.set", key="CurrentTerm", value=2)         # raft1 main: electSelf
    add("raft1", "stable.set", key="LastVoteCand", value="raft1")  # raft1 main: persistVote
    add("raft1", "stable.set", key="LastVoteTerm", value=2)
    v = vreq(2, 1, 1)
    add("raft1", "rpc.send", kind="vote", peer="raft2", req=v)     # raft1 electSelf goroutine
    add("raft2", "stable.set", key="CurrentTerm", value=2)         # raft2 main: requestVote (already follower: no role)
    add("raft2", "stable.set", key="LastVoteCand", value="raft1")
    add("raft2", "stable.set", key="LastVoteTerm", value=2)
    add("raft2", "rpc.reply", kind="vote", src="raft1", req=v, resp={"term": 2, "granted": True}, commit=0)
    add("raft1", "rpc.return", kind="vote", peer="raft2", req=v, resp={"term": 2, "granted": True})
    add("raft1", "role", role="leader")                           # raft1 main: setState(Leader), observer
    add("raft1", "log.store", first=2, entries=[E(2, "noop")])    # raft1 main: the leader's noop
    a = {"term": 2, "prevLogIndex": 1, "prevLogTerm": 1, "entries": [E(2, "noop")], "commit": 0}
    for f in ("raft2", "raft3"):                                  # raft1 replication goroutines
        add("raft1", "rpc.send", kind="append", peer=f, req=a)
        add(f, "rpc.recv", kind="append", src="raft1", req=a)     # f's deliverer
        if f == "raft3":
            add(f, "stable.set", key="CurrentTerm", value=2)      # raft3 main: appendEntries adopts term 2
        add(f, "log.store", first=2, entries=[E(2, "noop")])
        add(f, "rpc.reply", kind="append", src="raft1", req=a, resp={"term": 2, "success": True, "lastLog": 2},
            commit=0)
        add("raft1", "rpc.return", kind="append", peer=f, req=a, resp={"term": 2, "success": True, "lastLog": 2})
    # --- transfer 1: raft1 -> raft3 (LeadershipTransfer; raft3 is caught up). raft3 becomes the
    # candidate of term 3 (T+1, T = 2), without pre-vote.
    add("raft1", "rpc.send", kind="timeoutnow", peer="raft3", req={})  # raft1 leadershipTransfer goroutine
    add("raft3", "rpc.recv", kind="timeoutnow", src="raft1", req={})   # raft3 deliverer
    add("raft3", "role", role="candidate")             # raft3 main: timeoutNow's setState(Candidate), observer
    add("raft3", "rpc.reply", kind="timeoutnow", src="raft1", req={})  # raft3 deliverer's poll
    add("raft3", "stable.set", key="CurrentTerm", value=3)        # raft3 main: runCandidate -> electSelf (transfer)
    # electSelf has started G1 (vote request to raft1) and G2 (to raft2); G1 is not scheduled until the race.
    add("raft3", "stable.set", key="LastVoteCand", value="raft3")
    add("raft3", "stable.set", key="LastVoteTerm", value=3)
    v3 = vreq(3)
    add("raft3", "rpc.send", kind="vote", peer="raft2", req=v3)   # raft3 G2 (in the network until D3)
    add("raft1", "rpc.return", kind="timeoutnow", peer="raft3", req={}, resp={})  # raft1 transfer goroutine
    # --- raft2 (no heartbeat from raft1: partitioned) reaches term 4 by two pre-vote rounds, raft3
    # (a candidate, no leader) granting its pre-votes; raft1 unreachable from raft2.
    add("raft2", "role", role="candidate")                        # raft2 main: runFollower's timeout
    for t in (3, 4):
        p = vreq(t)
        add("raft2", "rpc.send", kind="prevote", peer="raft1", req=p)  # raft2 preElectSelf goroutines
        add("raft2", "rpc.fail", kind="prevote", peer="raft1", req=p)
        add("raft2", "rpc.send", kind="prevote", peer="raft3", req=p)
        add("raft3", "rpc.reply", kind="prevote", src="raft2", req=p,  # raft3 deliverer
            resp={"term": t, "granted": True}, commit=0)
        add("raft2", "rpc.return", kind="prevote", peer="raft3", req=p, resp={"term": t, "granted": True})
        add("raft2", "stable.set", key="CurrentTerm", value=t)    # raft2 main: electSelf
        add("raft2", "stable.set", key="LastVoteCand", value="raft2")
        add("raft2", "stable.set", key="LastVoteTerm", value=t)
        for peer in ("raft1", "raft3"):                           # raft2 electSelf goroutines: lost
            add("raft2", "rpc.send", kind="vote", peer=peer, req=vreq(t))
            add("raft2", "rpc.fail", kind="vote", peer=peer, req=vreq(t))
        # raft2's election timer fires; runCandidate again (still Candidate: no role report)
    # --- the race at raft3.
    add("raft1", "rpc.send", kind="timeoutnow", peer="raft3", req={})  # D1 raft1: a second LeadershipTransfer
    add("raft3", "rpc.recv", kind="timeoutnow", src="raft1", req={})   # D2 raft3 deliverer; then hands it to raft
    # raft3 main: timeoutNow: setState(Candidate) is no change (no observer), Respond; the deliverer's
    # first flushReply found no answer: it sleeps.
    add("raft2", "rpc.reply", kind="vote", src="raft3", req=v3,   # D3 raft2 deliverer: G2's request, term 3 < 4
        resp={"term": 4, "granted": False}, commit=0)
    add("raft3", "rpc.return", kind="vote", peer="raft2", req=v3, resp={"term": 4, "granted": False})  # D4 G2
    # raft3 main (runCandidate): vote.Term 4 > 3: setState(Follower) stores the state, then observes.
    tn = [("raft3", "rpc.reply", dict(kind="timeoutnow", src="raft1", req={}))]  # observer's (or deliverer's) flushReply
    role = [("raft3", "role", dict(role="follower")),             # G1: beforeSend -> syncRole reads Follower
            ("raft3", "rpc.send", dict(kind="vote", peer="raft1", req=v3))]  # G1 goes on
    for n, e, kw in (tn + role if fixed else role + tn):
        add(n, e, **kw)
    # raft3's observer: reportRole("follower") is no change (lastRole is follower): nothing.
    add("raft1", "rpc.return", kind="timeoutnow", peer="raft3", req={}, resp={})  # raft1 transfer goroutine
    add("raft3", "stable.set", key="CurrentTerm", value=4)        # D9 raft3 main: setCurrentTerm(vote.Term)
    # --- raft3 is a follower; raft2's next round (term 5) reaches it.
    p5 = vreq(5)
    add("raft2", "rpc.send", kind="prevote", peer="raft3", req=p5)
    add("raft3", "rpc.reply", kind="prevote", src="raft2", req=p5, resp={"term": 5, "granted": True}, commit=0)
    add("raft2", "rpc.return", kind="prevote", peer="raft3", req=p5, resp={"term": 5, "granted": True})
    add("raft2", "stable.set", key="CurrentTerm", value=5)
    add("raft2", "stable.set", key="LastVoteCand", value="raft2")
    add("raft2", "stable.set", key="LastVoteTerm", value=5)
    add("raft2", "rpc.send", kind="vote", peer="raft3", req=vreq(5))
    add("raft3", "stable.set", key="CurrentTerm", value=5)        # raft3 main: requestVote adopts term 5
    return [dict(d, k=i + 1) for i, d in enumerate(ev)]


for name, fixed in (("syncrole-before-timeoutnow-reply", False), ("syncrole-before-timeoutnow-reply-fixed", True)):
    with open(os.path.join(here, name + ".ndjson"), "w") as f:
        for d in stream(fixed):
            f.write(json.dumps(d, sort_keys=True, separators=(",", ":")) + "\n")
