"""Generate scratch Lean checks composing the guarded laws at cluster startup."""
import sys
from pathlib import Path

from guarded import contracts, dist, once, read, interface
from guard_writer import writer, replay


def part(text, left, right):
    pos = text.index(left)
    return text[pos:text.index(right, pos)]


def disk():
    # The server receives the registry observation only at the NewServer
    # call. The disk predicates and recovery proofs stay exactly as before.
    print("module\npublic import GuardLaws\npublic import GuardWriter\n@[expose] public section")
    print("noncomputable section\nset_option linter.unusedSectionVars false")
    facade = read(dist + "robust.NewServerFacade")
    print(part(facade, "namespace Perennial", "section defs"))
    print(part(facade, "section laws", "/-- **(1) first"))
    laws = part(facade, "structure MemberDiskI.LawsB ", "/-- **The interface's laws for the boot-only")
    laws += part(facade, "structure MemberDiskI.Laws ", "end laws")
    print(laws.replace("MemberDiskI.Laws", "MemberDiskI.GuardLaws")
          .replace("MemberDiskI.newServer.law", "MemberDiskI.newServer.guardLaw"))
    print("end laws\nend Robust\nend etcd_dist\nend EtcdGrove\nend Perennial\nend")
    image = read(dist + "skel.ThmAImageLinked")
    fragment = part(image, "noncomputable section", "/-- **Theorem A's first class")
    print(fragment.replace("ImgR.Hyps", "ImgR.GuardHyps").replace("laws_imgR", "guardLaws_imgR")
          .replace("MemberDiskI.Laws", "MemberDiskI.GuardLaws")
          .replace("MemberDiskI.newServer.law", "MemberDiskI.newServer.guardLaw"))
    print("end thm\nend Skel\nend etcd_dist\nend EtcdGrove\nend Perennial\nend")
    start = read(dist + "m1.RestartLawGuardedLinked")
    print(part(start, "set_option linter.unusedVariables", "/-- Present the global"))
    print(part(start, "variable (c : ClusterNames)", "/-- The facade forgets"))
    print("variable [π : NetProtoGS]")
    arm = part(start, "theorem start_guarded", "/-- The cluster allocation")
    arm = once(arm, "    (hCK :", writer + "    (hCK :")
    for kind in ("Fresh", "Restart"):
        name = "startB_builtRF" + kind + "Pinned"
        arm = once(arm, name + " L ", name + "_probe L (hWriter L) ")
    print(arm.replace("start_guarded", "start_guarded_probe"))
    print("end X04\nend member\nend Perennial.EtcdGrove.etcd_dist.Skel\nend")
    member = read(dist + "m1.MemberGuardedLinked")
    member = part(member, "set_option linter.unusedSectionVars", "/-- `hypsGuarded_lx`")
    # Reuse the joint first-boot and image proof already checked.
    member = part(member, "set_option linter.unusedSectionVars", "    (hf :") + """    (hNew : Robust.MemberDiskI.newServer.guardLaw
      (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr enabled)
""" + member[member.index("    (pub : Bool := decide"):]
    member = once(member, part(member, "      have hns :=", "    start :="),
                  "      cases enabled <;> exact hNew\n")
    member = once(member, "    (hCK :", writer + "    (hCK :")
    member = once(member, "start_guarded c d bl i a lm hCK", "start_guarded_probe c d bl i a lm hWriter hCK")
    print(member.replace("ImgR.Hyps", "ImgR.GuardHyps"))
    print("end X04")
    live = read(dist + "m1.FreshLawGuardedLinked")
    live = part(live, "theorem Stage1.liveLaws", "    (X04.newServerFresh_law_guarded_lx")
    live = once(live, "    (hCL :", contracts + writer + "    (hCL :")
    live = once(live, "hlx hprefix hs hCL Addr true", "hlx hprefix hs hWriter hCL Addr true")
    print(live.replace("Stage1.liveLaws", "Stage1.guardLiveLaws")
          .replace("MemberDiskI.Laws", "MemberDiskI.GuardLaws").replace("apply laws_imgR", "apply guardLaws_imgR"))
    print("""    (Stage1.guardNewServer c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips hCL hTransport) pub
#print axioms Stage1.guardLiveLaws
end member
end Perennial.EtcdGrove.etcd_dist.Skel
end""")


starts = """    (hStart : ∀ L : GooseLocalGS etcdDistGF,
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      corruptionChecker.CompactHashCheck.spec (GF := etcdDistGF) (hG := hG) →
      EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG) (pool := true) ∧
      (∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (ℓ : SrvLent etcdDistGF),
        SrvLent.startOk (hG := hG) ℓ →
          EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG) (some ℓ) srvStopLeft (pool := true)))
"""


def cluster():
    import subprocess

    maint = read(dist + "m1.MaintClusterLinked")
    print("import GuardDisk\nimport GuardBoot")
    for line in maint.splitlines():
        if line.startswith("public import ") and not line.endswith("FreshLawGuardedLinked"):
            print(line.removeprefix("public "))
    print("import", dist + "robust.ThmA")
    m = subprocess.check_output([sys.executable, Path(__file__).with_name("member_boot.py")], text=True)
    proof = read(dist + "robust.ThmA")
    print(part(proof, "set_option linter.unusedSectionVars", "\nsection\nvariable [GooseExts]"))
    print(part(proof, "section crash", "/-- Keep the member"))
    member = part(m, "set_option maxHeartbeats 6400000 in\n/-- **P4", "end crash\n")
    member = once(member, part(member, "    (hProbe :", "    (hCL :"), starts)
    member = once(member, part(member, "        obtain ⟨hMake,", "        have h6 :="), """        obtain ⟨hPool, hLent⟩ := hStart ⟨fl, lctx, nh, gs, th, cr⟩ (hCL ⟨fl, lctx, nh, gs, th, cr⟩).2
""")
    member = once(member, part(member, "          (EtcdServer.wp_StartPool", " Hrb48 high"), "          hPool hLent")
    general = part(proof, "set_option maxHeartbeats 1600000 in\n/-- **The cluster's start with crashing members",
                   "theorem clusterStartDCC_R_lx_at [")
    general = once(general, "    (hCL :", starts + "    (hCL :")
    general = once(general, "⟨Hcok, Hγb, Hbf⟩) ?_ hCL", "⟨Hcok, Hγb, Hbf⟩) ?_ hStart hCL")
    print((member + general).replace("member_crash_boot_R_any_at_input", "guardMember")
          .replace("MemberDiskI.Laws", "MemberDiskI.GuardLaws")
          .replace("clusterStartDCC_R_lx_at_input", "guardCluster"))
    print("end crash\nend etcd_dist\nend EtcdGrove\nend Perennial\nend")
    live = maint.split("@[expose] public section")[1]
    live = once(live, "    (hCL :", contracts + writer + starts + "    (hCL :")
    live = once(live, "clusterStartDCC_R_lx_at_input", "guardCluster")
    live = once(live, "Stage1.liveLaws", "Stage1.guardLiveLaws")
    live = once(live, "hs Hfips hCL", "hs Hfips hTransport hWriter hCL")
    live = once(live, "hau)) hCL", "hau)) hStart hCL")
    print(live.replace("clusterStartDCC_maint", "guardMaint"))
    print("#print axioms Perennial.EtcdGrove.etcd_dist.guardMaint")


def result(arg):
    return arg.split(" : ", 1)[1].removesuffix(")\n")


context = """∀ [GoGlobalContext] [lctx : GoLocalContext] [go.Semantics]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [G : GooseGlobalGS .hasLC etcdDistGF],
    """
bundle = " ∧\n    ".join("(" + result(arg) + ")" for arg in (contracts, writer, starts))
available = "abbrev guardAvailable : Prop :=\n  " + context + bundle


def methods():
    import io
    from contextlib import redirect_stdout

    buf = io.StringIO()
    with redirect_stdout(buf):
        interface(True)
    text = buf.getvalue()
    probe = part(text, "    (hProbe :", "    ∀ L : GooseLocalGS etcdDistGF,").rstrip().removesuffix(" :")
    proof = available + """
theorem guardMethods (hAll : """ + context + result(probe + "\n") + """) : guardAvailable := by
  intro _ _ _ _ G
  have hProbe := hAll (G := G)
  refine ⟨guardTransport hProbe, ?_, ?_⟩
  · intro L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    obtain ⟨hMake, hTrip, htime⟩ := hProbe L
    exact ⟨rafthttp.Transport.wp_AddPeer hMake hTrip htime,
      EtcdServer.wp_applyEntries hMake hTrip htime,
      EtcdServer.wp_applySnapshot hMake hTrip htime,
      EtcdServer.wp_applyConfChange hMake hTrip htime⟩
  · intro L hCHC
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    obtain ⟨hMake, hTrip, htime⟩ := hProbe L
    refine ⟨EtcdServer.wp_StartPool hMake hTrip htime hCHC, ?_⟩
    intro _ _ _ _
    exact EtcdServer.wp_StartL hMake hTrip htime true (fun _ => hCHC)
"""
    print(once(text, "#print axioms guardTransport", proof))
    print("#print axioms Perennial.EtcdGrove.etcd_dist.guardMethods")


if __name__ == "__main__":
    {"Writer": replay, "Disk": disk, "Cluster": cluster, "Methods": methods}[sys.argv[1]]()
