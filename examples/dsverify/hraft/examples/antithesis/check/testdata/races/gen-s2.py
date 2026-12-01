#!/usr/bin/env python3
"""Candidate binding gap S2 (helper hf, 2026-12-01): a TimeoutNow received (`rpc.recv`, tn += n) while
raft's main loop has not taken it yet; main first becomes a candidate by its own heartbeat timeout
(`role candidate`: B takes it for the TimeoutNow, tn -= n), wins an election by pre-vote, becomes
leader, and only then takes the TimeoutNow: `timeoutNow` -> setState(Candidate) (`role candidate`, n
not in tn: BecomeCandidate, transfer stays FALSE), flag set, answered; leaderLoop exits, runCandidate
reads the flag (true) and calls electSelf without pre-vote: `stable.set CurrentTerm T+1`. B:
StartElection needs MayStartElection (pre-vote on, transfer FALSE, no pre-grants): REJECTED.

Writes, next to this script, s2-timeoutnow-after-own-candidacy.ndjson (REJECTED at its last event) and
s2-control-received-as-leader.ndjson (the same run with the TimeoutNow sent and received only once raft3
is leader: ACCEPTED). notes/hraft-antithesis-h2-refinement.md, 12.3.A.
    python3 -I gen-s2.py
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


# --- boot, raft1 wins term 2, its noop on raft2 and raft3 (as hd's gen-races.py).
for n in ("raft1", "raft2", "raft3"):
    add(n, "boot", term=1, voteTerm=0, voteFor="", firstIndex=1, lastIndex=1, lastTerm=1, snapIndex=0,
        snapTerm=0)
    add(n, "stable.set", key="CurrentTerm", value=1)
add("raft1", "role", role="candidate")
pv = vreq(2, 1, 1)
add("raft1", "rpc.send", kind="prevote", peer="raft2", req=pv)
add("raft2", "rpc.reply", kind="prevote", src="raft1", req=pv, resp={"term": 2, "granted": True}, commit=0)
add("raft1", "rpc.return", kind="prevote", peer="raft2", req=pv, resp={"term": 2, "granted": True})
add("raft1", "stable.set", key="CurrentTerm", value=2)
add("raft1", "stable.set", key="LastVoteCand", value="raft1")
add("raft1", "stable.set", key="LastVoteTerm", value=2)
v = vreq(2, 1, 1)
add("raft1", "rpc.send", kind="vote", peer="raft2", req=v)
add("raft2", "stable.set", key="CurrentTerm", value=2)
add("raft2", "stable.set", key="LastVoteCand", value="raft1")
add("raft2", "stable.set", key="LastVoteTerm", value=2)
add("raft2", "rpc.reply", kind="vote", src="raft1", req=v, resp={"term": 2, "granted": True}, commit=0)
add("raft1", "rpc.return", kind="vote", peer="raft2", req=v, resp={"term": 2, "granted": True})
add("raft1", "role", role="leader")
add("raft1", "log.store", first=2, entries=[E(2, "noop")])
a = {"term": 2, "prevLogIndex": 1, "prevLogTerm": 1, "entries": [E(2, "noop")], "commit": 0}
for f in ("raft2", "raft3"):
    add("raft1", "rpc.send", kind="append", peer=f, req=a)
    add(f, "rpc.recv", kind="append", src="raft1", req=a)
    if f == "raft3":
        add(f, "stable.set", key="CurrentTerm", value=2)
    add(f, "log.store", first=2, entries=[E(2, "noop")])
    add(f, "rpc.reply", kind="append", src="raft1", req=a, resp={"term": 2, "success": True, "lastLog": 2},
        commit=0)
    add("raft1", "rpc.return", kind="append", peer=f, req=a, resp={"term": 2, "success": True, "lastLog": 2})
# --- raft1 transfers to raft3: the request is received but raft3's main loop does not take it yet.
add("raft1", "rpc.send", kind="timeoutnow", peer="raft3", req={})  # raft1 transfer goroutine
add("raft3", "rpc.recv", kind="timeoutnow", src="raft1", req={})   # raft3 deliverer (blocks handing it over)
# raft3 main, runFollower: its select takes the heartbeat timer (raft1's heartbeats late), not rpcCh.
add("raft3", "role", role="candidate")        # setState(Candidate)'s observer. B: n in tn -> TimeoutNow(n)
# runCandidate: the flag is false (never stored): preElectSelf for term 3.
p3 = vreq(3)
add("raft3", "rpc.send", kind="prevote", peer="raft2", req=p3)     # raft3 preElectSelf goroutine
# raft2 has also lost raft1's heartbeats: it is a candidate (no leader), so it grants.
add("raft2", "role", role="candidate")                             # raft2 main: runFollower's timeout
add("raft2", "rpc.reply", kind="prevote", src="raft3", req=p3, resp={"term": 3, "granted": True}, commit=0)
add("raft3", "rpc.return", kind="prevote", peer="raft2", req=p3, resp={"term": 3, "granted": True})
# raft3 main (runCandidate's select takes the pre-vote result, not rpcCh): pre-vote won, electSelf.
add("raft3", "stable.set", key="CurrentTerm", value=3)
add("raft3", "stable.set", key="LastVoteCand", value="raft3")
add("raft3", "stable.set", key="LastVoteTerm", value=3)
v3 = vreq(3)
add("raft3", "rpc.send", kind="vote", peer="raft2", req=v3)        # raft3 electSelf goroutine
# raft2's deliverer: requestVote of term 3 > 2: setState(Follower) (observer), term, vote.
add("raft2", "role", role="follower")
add("raft2", "stable.set", key="CurrentTerm", value=3)
add("raft2", "stable.set", key="LastVoteCand", value="raft3")
add("raft2", "stable.set", key="LastVoteTerm", value=3)
add("raft2", "rpc.reply", kind="vote", src="raft3", req=v3, resp={"term": 3, "granted": True}, commit=0)
add("raft3", "rpc.return", kind="vote", peer="raft2", req=v3, resp={"term": 3, "granted": True})
# raft3 main: the vote result (its select again not taking rpcCh): leader of term 3, its noop.
add("raft3", "role", role="leader")
add("raft3", "log.store", first=3, entries=[E(3, "noop")])
# raft3 main, leaderLoop: takes the TimeoutNow now. timeoutNow: setState(Candidate) (observer): n not in
# tn (taken at the first candidate role): BecomeCandidate, transfer stays FALSE; flag stored true; Respond.
add("raft3", "role", role="candidate")
add("raft3", "rpc.reply", kind="timeoutnow", src="raft1", req={})  # raft3 deliverer's poll: n not in tn
add("raft1", "rpc.return", kind="timeoutnow", peer="raft3", req={}, resp={})
# leaderLoop exits; runCandidate: candidateFromLeadershipTransfer is true: electSelf, no pre-vote.
add("raft3", "stable.set", key="CurrentTerm", value=4)


def write(name, evs):
    with open(os.path.join(here, name + ".ndjson"), "w") as f:
        for i, d in enumerate(evs):
            f.write(json.dumps(dict(d, k=i + 1), sort_keys=True, separators=(",", ":")) + "\n")


write("s2-timeoutnow-after-own-candidacy", ev)
# The control: the TimeoutNow sent and received only once raft3 leads (just before its candidate role).
tn = [d for d in ev if d["e"] in ("rpc.send", "rpc.recv") and d.get("kind") == "timeoutnow"]
rest = [d for d in ev if d not in tn]
at = max(j for j, d in enumerate(rest) if d["node"] == "raft3" and d["e"] == "role" and d["role"] == "candidate")
write("s2-control-received-as-leader", rest[:at] + tn + rest[at:])
