"""Replay the guarded writer's uses of the server links with explicit premises."""
import re
from guarded import dist, read

ops = """rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG) ∧
      EtcdServer.applyEntries.spec (GF := GF) (hG := hG) ∧
      EtcdServer.applySnapshot.spec (GF := GF) (hG := hG) ∧
      EtcdServer.applyConfChange.spec (GF := GF) (hG := hG)"""
local_ops = "letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;\n      " + ops.replace("GF := GF", "GF := etcdDistGF")
writer = "    (hWriter : ∀ L : GooseLocalGS etcdDistGF, " + local_ops + ")\n"

# Only replay the paths from the two pinned starts back to the four
# affected method calls. Leave the original predicates and other proofs in place.
generic = {
    "WriterApplyCr": "applyCr wp_applyCrRestart wp_batchCr wp_batchCrRestartH",
    "WriterBatchFresh": "wp_applyCrFreshH wp_batchCrFreshH",
    "RunCrRestart": "wp_runCrRestartH wp_startCrRestartH",
    "RunCrFresh": "wp_runCrFreshH wp_startCrFreshH",
}
bridge = {"RestartStartBridge": "wp_startCrRestartH_saved", "RunCrFresh": "wp_startCrFreshH_saved"}
pinned = {
    "WriterStartLive": "wp_startFreshPinnedLive wp_StartFreshPinnedLive wp_startRestartPinnedLive wp_StartRestartPinnedLive",
    "WriterSnapSelected": "applyAll_snapSelected applyAll_snapRestartPinnedLive applyAll_snapFreshPinnedLive",
    "WriterStartBuilt": "startB_builtRFRestartPinned",
    "WriterFreshStartBuilt": "startB_builtRFFreshPinned",
}


def src(stem):
    return read(dist + "m1." + stem + "Linked").split("@[expose] public section")[1]


def theorem(text, name):
    marker = r"^(?:private )?theorem ((?:EtcdServer\.)?" + name + r")\b"
    [found] = re.finditer(marker, text, re.M)
    rest = text[found.end():]
    return found[1], re.split(r"^(?:/[-]|end |theorem |set_option |namespace |private theorem )", rest, maxsplit=1, flags=re.M)[0]


def replay():
    print("module")
    for stem in sorted(set(generic) | set(bridge) | set(pinned)):
        print("public import", dist + "m1." + stem + "Linked")
    print("@[expose] public section\nnoncomputable section")
    print("set_option linter.unusedSectionVars false\nset_option maxHeartbeats 6000000")
    calls = {
        "rafthttp.Transport.wp_AddPeer": "hOps.1",
        "EtcdServer.wp_applyEntries": "hOps.2.1",
        "EtcdServer.wp_applySnapshot": "hOps.2.2.1",
        "EtcdServer.wp_applyConfChange": "hOps.2.2.2",
    }
    for group in (generic, bridge, pinned):
        for stem, names in group.items():
            source = src(stem)
            if group is generic:
                head = source[source.index("namespace Perennial\n"):].split("open etcd_dist.Skel")[0]
                print(head + "open etcd_dist.Skel\nopen go_etcd_io.etcd.api.v3")
                if stem.startswith("Writer"):
                    print("variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]")
                last = "end linked\nend EtcdGrove\nend Perennial"
            elif group is bridge:
                head = source[source.index("namespace Perennial.EtcdGrove.etcd_dist.Skel"):]
                print(head[:head.index("variable [raftAsm")].rstrip())
                print("variable [raftAsm : go_etcd_io.raft.v3.Assumptions]")
                last = "end bridge\nend Perennial.EtcdGrove.etcd_dist.Skel"
            else:
                head = source[source.index("namespace Perennial.EtcdGrove.etcd_dist.Skel"):]
                if stem == "WriterSnapSelected":
                    head = head[:head.index("namespace X04")] + head[head.index("section memberPin"):]
                print(head.split("go_uber_org\n", 1)[0] + "go_uber_org")
                if "Built" in stem:
                    print("variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]")
                    print("    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]")
                last = "end X04\nend memberPin\nend Perennial.EtcdGrove.etcd_dist.Skel"
            for name in names.split():
                full, body = theorem(source, name)
                for old, new in calls.items():
                    body = re.sub(r"\b" + re.escape(old) + r"\b", new, body)
                binder = local_ops if group is pinned else ops
                print(f"theorem {full}_probe (hOps : {binder})" + body)
                if group is pinned:
                    calls[full + " L"] = full + "_probe L hOps"
                else:
                    calls[full] = full + "_probe hOps"
            print(last)
    print("end")


if __name__ == "__main__":
    replay()
