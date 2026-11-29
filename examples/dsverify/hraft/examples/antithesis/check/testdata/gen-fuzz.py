#!/usr/bin/env python3
"""Random perturbations of Antithesis's recorded streams of hashicorp/raft, with TLC's verdict on
each, for the differential test (diff_test.go). mutate.py's cases are each a targeted fault; these
are blind ones (an event dropped, repeated, moved, or a field changed or dropped), which reach the
binding's guards and evaluation errors that no honest stream and no targeted mutation reaches.

    HRF=/path/to/hashicorp-raft-formalized python3 -I testdata/gen-fuzz.py [COUNT] [SEED]

Needs what gen-fixtures.py needs (and its traces/). Writes testdata/fuzz/<n>.json (the stream cut
300 events after the change, then cut after the event TLC stops at, as a patch of the recorded
trace: `{"src": "traces/<name>.ndjson.gz", "a": A, "mid": [lines], "b": B, "c": C, "n": N}` is
(src[:A] + mid + src[B:C])[:N], lines without newlines), testdata/verdicts-fuzz.txt (the format of
verdicts.txt; source `fuzz`) and testdata/extras-fuzz.txt.
"""
import gzip
import json
import os
import random
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import tlcrun  # noqa: E402

count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

INTS = ("term", "voteTerm", "lastIndex", "lastTerm", "snapIndex", "snapTerm", "firstIndex", "first",
        "from", "to", "commit", "index")
REQ_INTS = ("term", "lastLogIndex", "lastLogTerm", "prevLogIndex", "prevLogTerm", "commit", "index", "lastTerm")
KINDS = ["vote", "prevote", "append", "heartbeat", "snapshot", "timeoutnow"]


def perturb(e, nodes):
    """Change one field of event e (in place); False if it has none to change."""
    choices = []
    if any(k in e for k in INTS) or isinstance(e.get("value"), int):
        choices.append("int")
    if isinstance(e.get("req"), dict) and any(k in e["req"] for k in REQ_INTS):
        choices.append("reqint")
    if isinstance(e.get("resp"), dict) and e["resp"]:
        choices.append("resp")
    for k in ("peer", "src", "voteFor"):
        if k in e:
            choices.append("name:" + k)
    if isinstance(e.get("value"), str):
        choices.append("name:value")
    if "role" in e:
        choices.append("role")
    if "kind" in e:
        choices.append("kind")
    if "key" in e:
        choices.append("key")
    if e.get("entries") or (isinstance(e.get("req"), dict) and e["req"].get("entries")) or "entry" in e:
        choices.append("entries")
    if len(e) > 2:
        choices.append("drop")
    if isinstance(e.get("req"), dict) and e["req"]:
        choices.append("dropreq")
    if not choices:
        return False
    c = rng.choice(choices)
    d = rng.choice([-2, -1, 1, 1, 2])
    if c == "int":
        ks = [k for k in INTS if k in e] + (["value"] if isinstance(e.get("value"), int) else [])
        e[rng.choice(ks)] += d
    elif c == "reqint":
        k = rng.choice([k for k in REQ_INTS if k in e["req"]])
        e["req"][k] += d
    elif c == "resp":
        k = rng.choice(list(e["resp"]))
        if isinstance(e["resp"][k], bool):
            e["resp"][k] = not e["resp"][k]
        elif isinstance(e["resp"][k], int):
            e["resp"][k] += d
        else:
            return False
    elif c.startswith("name:"):
        k = c.split(":")[1]
        e[k] = rng.choice(nodes + ([""] if k in ("voteFor", "value") else []))
    elif c == "role":
        e["role"] = rng.choice(["follower", "candidate", "leader", "shutdown"])
    elif c == "kind":
        e["kind"] = rng.choice(KINDS + (["install", "take"] if e["e"] == "snap.store" else []))
    elif c == "key":
        e["key"] = rng.choice(["CurrentTerm", "LastVoteTerm", "LastVoteCand"])
    elif c == "entries":
        holders = []
        if e.get("entries"):
            holders.append(e["entries"])
        if isinstance(e.get("req"), dict) and e["req"].get("entries"):
            holders.append(e["req"]["entries"])
        if "entry" in e:
            holders.append([e["entry"]])
        es = rng.choice(holders)
        j = rng.randrange(len(es))
        op = rng.choice(["term", "value", "type", "drop", "dup"] if es is not holders[-1] or "entry" not in e
                        else ["term", "value", "type"])
        if op == "term":
            es[j]["term"] += rng.choice([-1, 1])
        elif op == "value":
            es[j]["value"] = "ff" if es[j]["value"] != "ff" else "00"
        elif op == "type":
            es[j]["type"] = rng.choice(["command", "noop", "barrier", "config"])
        elif op == "drop":
            del es[j]
        else:
            es.insert(j, dict(es[j]))
    elif c == "drop":
        k = rng.choice([k for k in e if k not in ("e", "node", "k", "seq", "boot")] or ["node"])
        del e[k]
    else:
        del e["req"][rng.choice(list(e["req"]))]
    return True


def main():
    traces = sorted(os.listdir(os.path.join(tlcrun.FM, "traces")))
    os.makedirs(os.path.join(here, "fuzz"), exist_ok=True)
    jobs, meta = [], []
    while len(jobs) < count:
        name = rng.choice(traces)
        cfg = tlcrun.config_of(name)
        nodes = ["raft%d" % i for i in range(1, 6 if "5" in cfg else 4)]
        O = [l.rstrip("\n") for l in open(os.path.join(tlcrun.FM, "traces", name, "stream.ndjson")) if l.strip()]
        k = rng.randrange(len(O))
        c = min(len(O), k + 300)
        op = rng.choice(["perturb", "perturb", "perturb", "perturb", "drop", "dup", "swap"])
        at = k + 1
        if op == "perturb":
            e = json.loads(O[k])
            if not perturb(e, nodes):
                continue
            patch = (k, [json.dumps(e, separators=(",", ":"), sort_keys=True)], k + 1)
        elif op == "drop":
            patch = (k, [], k + 1)
        elif op == "dup":
            patch = (k + 1, [O[k]], k + 1)
            at = k + 2
        else:
            node = json.loads(O[k]).get("node")
            j = next((j for j in range(k + 1, c) if json.loads(O[j]).get("node") == node), None)
            if j is None:
                continue
            patch = (k, [O[j]] + O[k + 1:j] + [O[k]], j + 1)
        A, mid, B = patch
        text = [l + "\n" for l in O[:A] + mid + O[B:c]]
        jobs.append((text, cfg))
        meta.append((name, op, at, A, mid, B, c))
    results = tlcrun.check_all(jobs)
    with open(os.path.join(here, "verdicts-fuzz.txt"), "w") as vf, open(os.path.join(here, "extras-fuzz.txt"), "w") as xf:
        for n, ((text, cfg), (name, op, at, A, mid, B, c), (v, x)) in enumerate(zip(jobs, meta, results), 1):
            fs = v.split()
            N = int(fs[1]) if fs[0] in ("REJECTED", "VIOLATED") else len(text)
            rel = "fuzz/%d.json" % n
            with open(os.path.join(here, rel), "w") as f:
                json.dump({"src": "traces/%s.ndjson.gz" % name, "a": A, "mid": mid, "b": B, "c": c, "n": N, "op": op}, f)
                f.write("\n")
            vf.write("fuzz %s %s %d %s\n" % (rel, cfg, at, v))
            xf.write("%s %s\n" % (rel, x))
            print(n, name, op, at, v[:100], flush=True)


main()
