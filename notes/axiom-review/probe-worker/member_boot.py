"""Print a Lean check of one distributed member across arbitrary crashes.

Use the ProbeBoot and ProbeLink scratch modules. Reuse the actual proof of
member_crash_boot_R_any_at_input, including its crash handler. The disk
interface still needs to be instantiated. No production module is rewritten.
"""
import re
from pathlib import Path

dist = "Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist."
server = "Proof.go_etcd_io.etcd.server.v3.etcdserver."


def source(name):
    return Path(name.replace(".", "/") + ".lean").read_text()


def body(text):
    return text.split("@[expose] public section\n", 1)[1]


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected a single occurrence of {old!r}")
    return text.replace(old, new, 1)


facade = source(dist + "crash.robust.NewServerFacade")
member = source(dist + "crash.robust.ThmA")
handler = source(dist + "NewPeerHandlerDistLinked")
features = source("Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link")

# Use the individual proofs that this member calls. Aggregate adequacy
# modules import the unconditional server link and cannot be used here.
imports = {
    "ProbeBoot", "ProbeLink", "Net.Proof.net.Listen", "Proof.net.ListenProto",
    "Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistCanonical",
    "Proof.os.GetenvLinked", "Proof.go_uber_org.zap.NewNop", "Proof.maps.Copy",
    server + "EtcdServer__CorruptionChecker", server + "EtcdServer__ReadyNotify",
}
imports.update(dist + suffix for suffix in (
    "BootBad", "CorruptRows", "PeerServeDist", "crash.MemberSlotAlloc",
    "server.ConfigOf", "server.MainDeploymentRun", "server.holdForever",
    "server.inCluster", "server.proxyEnvSet", "server.serverConfig",
))
imports.update(re.findall(r"^public import (\S*[Ff]eature\S*)", features, re.M))
for text in (facade, handler, member):
    imports.update(re.findall(r"^public import (\S+)", text, re.M))
imports.difference_update({
    server + "Link", server + "StartLentLinked", dist + "crash.robust.NewServerFacade",
    dist + "crash.MemberFirstShare", dist + "crash.ClusterStartCC",
    dist + "crash.m1.LeaseBootCfgLinked", dist + "AdequacyClient",
})
for name in sorted(imports):
    print("import", name)

# Recheck the peer handler against ProbeLink and reuse the generated
# feature gate links without bringing in the top-level application.
print(body(handler))
features = body(features)
print(features[:features.index("theorem wp_Attempted")])
print(features[features.index("theorem zap.wp_NewNop"):features.index("theorem wp_Check")])
print(features[features.index("end links\n"):features.index("theorem context.wp_WithTimeoutBackground")])
print(features[features.index("theorem featuregate.wp_New"):features.index("theorem wp_newServerMode")])
print("end links_hasLC\nend etcdstart\nend EtcdGrove\nend Perennial\nend")

# Only the running process supplies this fact at the NewServer call.
# Keep the corresponding plain-row law definitionally equal.
laws = body(facade)
for kind in ["newServer", "newServerC"]:
    pos = laws.index(f"abbrev MemberDiskI.{kind}.law")
    at = laws.index("      zapLoggerOk lg -∗", pos)
    laws = laws[:at] + "      _root_.Perennial.encoding.json.codecDirect -∗\n" + laws[at:]
print(laws)
print("open scoped Perennial.EtcdGrove.http")

# Check exactly the general member lemma. Later specializations supply
# concrete cluster laws and are outside this conditional check.
proof = body(member)
proof = proof[:proof.index("theorem member_crash_boot_R_any_at [")] + proof[proof.rindex("end crash\n"):]
handler_start = "  -- the crash handler: the generation's context"
run, crash = proof.split(handler_start)

# Each execution gets its own local heap. Give its three method contracts
# to both start variants in the proof of the run.
contracts = """    (hProbe : ∀ L : GooseLocalGS etcdDistGF,
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      probing.literalImpl net.http.NewRequest.impl (httpPredsLit : http.HttpPreds etcdDistGF) ∧
      probing.tripImpl net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds etcdDistGF)
        probing.readBodies probing.closeBodies probing.upgradeClose ∧
      probing.timeSpec (hG := hG))
"""
anchor = "    -- (#99 boot9, as `member_crash_boot`)"
run = replace(run, anchor, contracts + anchor)
run = replace(run, "        have h6 := hSt",
              "        obtain ⟨hMake, hTrip, htime⟩ := hProbe ⟨fl, lctx, nh, gs, th, cr⟩\n"
              "        have h6 := hSt")
run = replace(run, "EtcdServer.wp_StartPool (hCL", "EtcdServer.wp_StartPool hMake hTrip htime (hCL")
run = replace(run, "EtcdServer.wp_StartL true", "EtcdServer.wp_StartL hMake hTrip htime true")

# Start from the empty package state in this generation. Carry the new
# persistent observation in Rg to MainLogger, then into the NewServer law.
run = replace(run, "    ihave Hown := ownInitializing_of_empty (server.getIsPkgInit (GF := etcdDistGF)) $$ Hgs\n", "")
run = replace(run, "server.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ server.getIsPkgInit_wf) "
              "$$ [Hown Hns] as ⟨-, #Hpkg⟩",
              "server.wp_server_fresh Hfips ((congrFun hE _).trans Hbl)) $$ [Hgs Hns] as ⟨#Hpkg, #Hcodec⟩")
run = replace(run, "let Rg : IProp etcdDistGF := iprop(memberDistFacts",
              "let Rg : IProp etcdDistGF := iprop(_root_.Perennial.encoding.json.codecDirect ∗\n"
              "      memberDistFacts")
run = replace(run, "icases HRg with ⟨#Hdf", "icases HRg with ⟨#Hcodec, #Hdf")
run = replace(run, "Hpk Hzlg Hcore Hdf2", "Hpk Hcodec Hzlg Hcore Hdf2")
run = replace(run, "      iunfold Rg\n", "      iunfold Rg\n      isplitr\n      · iexact Hcodec\n")
print(run + handler_start + crash)
print("#print axioms Perennial.EtcdGrove.etcd_dist.member_crash_boot_R_any_at_input")
