"""Generate scratch Lean modules checking the two guarded NewServer paths."""
import re
import sys
from pathlib import Path

dist = "Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash."
transport = "Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__Start"


def read(name):
    return Path(name.replace(".", "/") + ".lean").read_text()


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return text.replace(old, new)


def interface(review):
    # Use the same Start formula on both sides. On the unchanged base
    # we also need the registry predicate and its persistence proof.
    start = read(transport)
    text = start[start.index("noncomputable section"):]
    text = once(text, "Transport.Start.spec", "Transport.Start.withProbe")
    print("module")
    if review:
        print("public import ProbeLink")
        print("public import", dist + "ClusterStartC")
        print("public import", dist + "MemberSlotAlloc")
    print("public import", transport)
    print("public import Proof.encoding.json.Registry\n@[expose] public section")
    if not review:
        registry = read("Proof.encoding.json.Registry")
        print("noncomputable section\nnamespace Perennial\nopen Iris Iris.BI Iris.ProgramLogic Iris.Std")
        print("namespace encoding.json")
        print(registry[registry.index("section defs2"):registry.index("def codecFnsWith")].split("/--")[0])
        print(registry[registry.index("def codecDirect"):].split("\n\n/--", 1)[0])
        print("end defs2\nend encoding.json\nend Perennial\nend")
    else:
        text = once(text, "end spec", """example : rafthttp.Transport.Start.withProbe (GF := GF) (hG := hG) =
    rafthttp.Transport.Start.spec (GF := GF) (hG := hG) := rfl

end spec

namespace etcd_dist
open scoped Perennial.EtcdGrove.http
open Iris.ProgramLogic Robustness Net go_etcd_io.etcd.server.v3.etcdserver
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk

theorem guardTransport [GoGlobalContext] [lctx : GoLocalContext] [go.Semantics]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [G : GooseGlobalGS .hasLC etcdDistGF]
    (hProbe : ∀ L : GooseLocalGS etcdDistGF,
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      probing.literalImpl net.http.NewRequest.impl (httpPredsLit : http.HttpPreds etcdDistGF) ∧
      probing.tripImpl net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds etcdDistGF)
        probing.readBodies probing.closeBodies probing.upgradeClose ∧
      probing.timeSpec (hG := hG)) :
    """ + contracts.split("hTransport : ", 1)[1].removesuffix(")\n") + """ := by
  intro L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  obtain ⟨hMake, hTrip, htime⟩ := hProbe L
  exact ⟨rafthttp.Transport.wp_Start, rafthttp.Transport.wp_AddPeer hMake hTrip htime⟩

#print axioms guardTransport
end etcd_dist""")
    print(text)


def constructor(kind):
    text = read(dist + "m1.NewServer" + kind + "GuardedLinked")
    text = once(text, "\nmodule\n", "\nmodule\npublic import GuardInterface\n")
    text = once(text, "rafthttp.Transport.Start.spec", "rafthttp.Transport.Start.withProbe")
    text = once(text, '"#Hnet" ∷ netHttpOk γn id', '"#Hcodec" ∷ encoding.json.codecDirect ∗ "#Hnet" ∷ netHttpOk γn id')
    text = once(text, "Hnet Hlsi", "Hnet Hcodec Hlsi")
    print(text)


contracts = """    (hTransport : ∀ L : GooseLocalGS etcdDistGF,
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      rafthttp.Transport.Start.withProbe (GF := etcdDistGF) (hG := hG) ∧
      rafthttp.Transport.AddPeer.spec (GF := etcdDistGF) (hG := hG))
"""


def link(text, local):
    text = once(text, "rafthttp.Transport.wp_Start", f"(hTransport {local}).1")
    return once(text, "rafthttp.Transport.wp_AddPeer", f"(hTransport {local}).2")


def codec_law(text):
    return once(text, "      zapLoggerOk lg -∗",
                "      _root_.Perennial.encoding.json.codecDirect -∗\n      zapLoggerOk lg -∗")


def supply(text):
    text = once(text, "iintro #Hpkg #Hzlg", "iintro #Hpkg #Hcodec #Hzlg")
    return once(text, "Hnet Hpao Hcci", "Hcodec Hnet Hpao Hcci")


def laws():
    # Include the real callers without loading the original constructors.
    imports = {"GuardFresh", "GuardRestart"}
    pieces = {}
    for name in ("RestartCore", "RestartLaw", "Member", "FreshLaw"):
        head, body = read(dist + "m1." + name + "GuardedLinked").split("@[expose] public section")
        imports.update(re.findall(r"^public import (\S+)", head, re.M))
        pieces[name] = body
    print("module")
    for name in sorted(imports):
        if not name.endswith("GuardedLinked"):
            print("public import", name)
    print("@[expose] public section\nnoncomputable section")
    facade = read(dist + "robust.NewServerFacade")
    print(facade[facade.index("namespace Perennial"):facade.index("section defs")])
    print(facade[facade.index("section laws"):facade.index("/-- **(1) first")])
    disk = facade[facade.index("abbrev MemberDiskI.newServer.law"):].split("\n\n", 1)[0]
    print(codec_law(disk).replace("newServer.law", "newServer.guardLaw"))
    print("end laws\nend Robust\nend etcd_dist\nend EtcdGrove\nend Perennial\nend")

    core = once(pieces["RestartCore"], "coreGuarded (L", "coreGuarded\n" + contracts + "    (L")
    print(link(core, "L"))
    print("end")
    image = pieces["RestartLaw"].split("/-- `newServer_law_imageGuarded_lx`")[0]
    image = once(image, "    (hFresh :", contracts + "    (hFresh :")
    image = once(image, "iapply (coreGuarded ", "iapply (coreGuarded hTransport ")
    image = once(image, "MemberDiskI.newServer.law", "MemberDiskI.newServer.guardLaw")
    image = once(image, "newServerFresh.law", "newServerFresh.guardLaw")
    fresh_def = read(dist + "restart.NewServerImageLaw4")
    fresh_def = fresh_def[fresh_def.index("abbrev newServerFresh.law"):].split("\n\n", 1)[0]
    image = once(image, "namespace X04", "section\nvariable [π : NetProtoGS]\n"
                 "attribute [local instance] GooseGlobalGS.gooseInvGS\n" +
                 codec_law(fresh_def).replace("newServerFresh.law", "newServerFresh.guardLaw") +
                 "\nend\nnamespace X04")
    print(supply(image))
    print("end X04\nend member\nend Perennial.EtcdGrove.etcd_dist.Skel\nend")

    fresh = pieces["FreshLaw"].split("/-- `newServerFresh_law_guarded_lx`")[0]
    fresh = once(fresh, "    (hCL :", contracts + "    (hCL :")
    fresh = once(fresh, "newServerFresh.law", "newServerFresh.guardLaw")
    print(supply(link(fresh, "⟨fl, lctx, nh, gs, th, cr⟩")))
    print("end X04")
    member = pieces["Member"]
    print(member[member.index("namespace Stage1"):member.index("end Stage1") + len("end Stage1")])
    # Instantiate both halves at exactly the live deployment's inputs.
    print(joint(pieces["FreshLaw"]))


def joint(live):
    header = live[live.index("theorem Stage1.liveLaws"):live.index(" (pub : Bool := decide", live.index("theorem Stage1.liveLaws"))]
    result = header.replace("Stage1.liveLaws", "Stage1.guardNewServer") + "\n" + contracts + """    :
    Robust.MemberDiskI.newServer.guardLaw (ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i))
      c d bl i lm d.cfg.auth Addr true := by
  let a := Stage1.inputs Stage1.seamsX π bl c d i
  exact X04.newServer_law_imageGuarded_lx c d bl i a Hd hcret hb Henv hlx hprefix hs hCL Addr true hTransport
    (X04.newServerFresh_law_guarded_lx c d bl i a (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) Hd hcret hb Henv hlx hprefix hs Hfips hTransport hCL Addr true)

#print axioms Stage1.guardNewServer
end member
end Perennial.EtcdGrove.etcd_dist.Skel
end"""
    return result


def baseline():
    print("import", dist + "m1.FreshLawGuardedLinked")
    source = read(dist + "m1.FreshLawGuardedLinked").split("@[expose] public section")[1]
    print(source[:source.index("namespace X04")])
    text = joint(source)
    text = once(text, contracts, "")
    text = once(text, "newServer.guardLaw", "newServer.law")
    print(text.replace(" hTransport", ""))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("Interface", "Review"):
        interface(mode == "Review")
    elif mode in ("Fresh", "Restart"):
        constructor(mode)
    elif mode == "Before":
        baseline()
    elif mode == "Laws":
        laws()
    else:
        raise SystemExit("unknown check " + mode)
