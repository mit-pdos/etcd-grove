#!/usr/bin/env python3
"""Fix (b) of the binding gap S2 (helper hg, 2026-12-01; notes/hraft-antithesis-h2-refinement.md, 12.5): the
tracer reports a TimeoutNow's `rpc.recv` not when the deliverer hands the request over but together with its
reply, immediately before it (reportReply's timeoutnow case; nothing for an error answer). Raft's run is the
same, so the stream the tracer would emit is the original with each `rpc.recv timeoutnow` of node n moved to
just before n's next `rpc.reply timeoutnow` (dropped when there is none: an error answer, or the stream ends
first), the `k`s renumbered.

The naive form of (b), the deliverer reporting the receive once its unbuffered handoff returns (main has taken
the request), lets main's own flush report the reply first (electSelf's beforeWrite): `-naive` puts each receive
just after its reply, the latest it can come; REJECTED even on the control.

    python3 -I gen-b2.py                 writes <stream>-b2.ndjson next to this script for its four streams,
                                         and <stream>-naive.ndjson for the two S2 streams
    python3 -I gen-b2.py IN OUT          transforms one stream (IN may be .ndjson.gz)
"""
import gzip
import json
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))


def transform(lines, naive=False):
    evs = [json.loads(l) for l in lines if l.strip()]
    out, held = [], {}  # node -> its pending rpc.recv timeoutnow
    for ev in evs:
        if ev.get("kind") == "timeoutnow" and ev["e"] == "rpc.recv":
            assert ev["node"] not in held, "two TimeoutNow receives in flight at %s" % ev["node"]
            held[ev["node"]] = ev
            continue
        if ev.get("kind") == "timeoutnow" and ev["e"] == "rpc.reply" and ev["node"] in held:
            if naive:
                out.append(ev)
                out.append(held.pop(ev["node"]))
                continue
            out.append(held.pop(ev["node"]))
        if ev["e"] == "boot":
            held.pop(ev["node"], None)  # a crash: the request was never answered
        out.append(ev)
    for i, ev in enumerate(out):
        if "k" in ev:
            ev["k"] = i + 1
    return [json.dumps(ev, separators=(",", ":")) + "\n" for ev in out]


def main():
    if len(sys.argv) == 3:
        op = gzip.open if sys.argv[1].endswith(".gz") else open
        with op(sys.argv[1], "rt") as f:
            lines = f.readlines()
        with open(sys.argv[2], "w") as f:
            f.writelines(transform(lines))
        return
    for n in ("s2-timeoutnow-after-own-candidacy", "s2-control-received-as-leader",
              "syncrole-before-timeoutnow-reply", "syncrole-before-timeoutnow-reply-fixed"):
        with open(os.path.join(here, n + ".ndjson")) as f:
            lines = f.readlines()
        with open(os.path.join(here, n + "-b2.ndjson"), "w") as f:
            f.writelines(transform(lines))
        if n.startswith("s2-"):
            with open(os.path.join(here, n + "-naive.ndjson"), "w") as f:
                f.writelines(transform(lines, naive=True))


main()
