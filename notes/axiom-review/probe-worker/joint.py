"""Generate a single-checkout review of the peer probe through etcd_robust.

Run with check_joint.sh. The generated modules live outside the library.
A module with a changed dependency gets a distinct name so Lean cannot
reuse a production olean for it. Only the imported proof paths are replayed.
"""
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

from guarded import dist, once

SERVER = "Proof.go_etcd_io.etcd.server.v3.etcdserver."
REDIRECT = {
    SERVER + "Link": "ProbeLink",
    SERVER + "StartLentLinked": "ProbeLink",
    "GuardInterface": "GuardMethods",
    "GuardBoot": "ProbeBoot",
}
# These also consume the old startup law, independently of the server link.
EXTRA = {dist + "restart.NewServerImageLaw4",
         "Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServerMode"}
IMPORT = re.compile(r"^(?:public )?import (?:all )?(\S+)", re.M)

# Alternate startup proofs, earlier writer specializations and unused
# corollaries still expect unconditional methods. For the modules below,
# retain the definitions and the listed helper theorems. The guarded
# replays supply the selected startup, apply and snapshot proofs.
KEEP = {
    "dist.ServeOnNCLinked": "",
    "crash.MemberFirstShare": "",
    "m1.LeasePrimaryPinnedLinked": "",
    "m1.RestartRtLinked": "",
    "m1.RestartWalkRtDefs": "",
    "m1.RestartWalkSelLinked": "",
    "m1.RunCrFreshLinked": """
        crFreshMSt_hMS freshBootSeed_runSeedLaw freshRunLoad_of_mirK runRtCLaw_savedFresh""",
    "m1.RunCrRestartLinked": "stopView",
    "m1.WriterApplyCrLinked": "",
    "m1.WriterBatchFreshLinked": "wp_applyEntryNormalCrFreshH",
    "m1.WriterBatchLinked": "",
    "m1.WriterFreshStartBuiltLinked": "",
    "m1.WriterPinnedBatchLinked": "",
    "m1.WriterPinnedModeLinked": "",
    "m1.WriterPublicStartSelectedLinked": "",
    "m1.WriterSnapSelectedLinked": "",
    "m1.WriterStageLinked": """
        batchLockInv_ready batchLockInv_saved imageState_reachable publishShare read readSaved
        readWith savedObs srvPrI_of_snoc timerImage wp_compactionPostLock""",
    "m1.WriterStartBuiltLinked": "",
    "m1.WriterStartFreshSelectedLinked": "",
    "m1.WriterStartLiveLinked": "memberPin_primaryLawFor",
    "m1.WriterStartSelectedLinked": "",
    "m1.WriterSwapOpenedLinked": "",
    "restart.NewServerImageLaw4": "",
    "restart.NewServerImageLaw4Sel": "",
    "restart.NewServerImageLaw4SelLinked": "",
    "restart.RestartHypsLinked": "",
    "restart.RestartWalkLinked": "",
    "skel.NewServerFreshCoreLinked": "",
    "skel.NewServerFreshHandover": "fresh_handoverAt",
    "skel.RealRowsLinked": """
        alloc bornStoreFloor_holds codeDBc_floorInv codeW_floorNz codeW_tornNR create dataOpen
        freshCfg image_gen initialDirectory member_nrLb restTransfer restTransferD
        restart_wal_exist specs unsaved_of""",
    "skel.RealRowsSelLinked": "",
    "skel.RestartMemOkSLinked": "",
    "skel.RestartNodeLinked": "lawSeam",
    "skel.RestartNodeSelLinked": "",
    "skel.RestartSeamsStoreLinked": "",
    "skel.ThmAImageLinked": "",
    "putget.AdequacyMember": "",
    "server.AdequacyMember": "",
    "etcdstart.Link": """
        wp_Add wp_Attempted wp_Check wp_Collect wp_CompactRev wp_Copy wp_Enabled wp_Gen wp_GetAll
        wp_KeepaliveEnforcementPolicy wp_Listen wp_MaxRev wp_New wp_NewClients wp_NewClientsO
        wp_NewDefaultServerFeatureGate wp_NewNop wp_Serve wp_WithNoProxy wp_WithTimeoutBackground""",
    "etcdstart.ServedLeaseLinked": "",
    "etcdstart.newServerMode": "",
    "txnwork.CallsLinked": "",
    "v3.ClientPutGet": "",
    "etcdserver.Results": """
        apply_AuthDisable_fuelX apply_AuthEnable_fuelX apply_Authenticate_specX
        apply_RoleAdd_fuelX apply_RoleDelete_fuelX apply_RoleGrantPermission_fuelX
        apply_RoleRevokePermission_fuelX apply_UserAdd_fuelX apply_UserChangePassword_fuelX
        apply_UserDelete_fuelX apply_UserGrantRole_fuelX apply_UserRevokeRole_fuelX
        apply_auth_query_laws apply_check_lease_puts_latest apply_check_put_latest
        apply_delete_range_latest apply_dispatch_admin apply_dispatch_kv_latest
        apply_lease_revoke_latest apply_put_latest apply_range_latest apply_txn_latest
        apply_uber_apply_admin_latest apply_uber_apply_kv_latest auth_admin_permitted_latest
        auth_admin_permitted_lb auth_admin_permitted_lbO auth_delete_range_permitted_latest
        auth_enabled_lb auth_locked_read_tx_lb auth_op_permitted_latest auth_op_permitted_lb
        auth_op_permitted_lbR auth_put_permitted_latest auth_put_permitted_lb
        auth_range_op_permitted_lb auth_range_permitted_latest auth_range_permitted_lb
        auth_range_permitted_lbR auth_revision_lb deleteRange_applied_model put_applied_model
        server_auth_disable_on server_auth_enable_on server_authenticate_on server_raft_request
        server_role_add_on server_role_delete_on server_role_grant_permission_on
        server_role_revoke_permission_on server_user_add_on server_user_change_password_on
        server_user_delete_on server_user_grant_role_on server_user_revoke_role_on srv_auth_tp_onH
        srv_uber_kit_on""",
}
SKIP = {
    "RestartBackendLinked": "restart_after_backend",
    "RestartSnapshotLinked": "restart_after_snapshot",
    "ThmARealLinked": "realR_hyps etcdBootCOff_realOf",
    "RealFreshLinked": "fresh_of_bootstrap",
    "RealWalkLinked": "fresh_linked fresh_linked_fdb",
}


def generate(script, *args):
    return subprocess.check_output(
        [sys.executable, Path(__file__).with_name(script + ".py"), *args], text=True)


def guards():
    files = {"Guard" + name: generate("guarded", name) for name in ("Fresh", "Restart", "Laws")}
    for name in ("Writer", "Disk", "Cluster", "Methods"):
        files["Guard" + name] = generate("guard_cluster", name)
    files["GuardSafe"] = generate("guard_safe")
    # The earlier start_guarded uses unconditional pinned starts. GuardDisk
    # supplies its replacement start_guarded_probe, using GuardWriter.
    laws = files["GuardLaws"]
    image = Path((dist + "restart.NewServerImageLaw4").replace(".", "/") + ".lean").read_text()
    symmetry = image[image.index("/-- `kvCongr` is symmetric."):image.index("section law4")]
    files["GuardLaws"] = (laws[:laws.index("/-- Law (6) for both constructors")] + symmetry
                          + laws[laws.index("/-- The cluster allocation fixes"):])
    return files


def compose(s, methods):
    # Use exactly one copy of the interface, supplied by the reviewed link.
    s = once(s, "import GuardCluster", "import GuardCluster\nimport GuardMethods")
    start = s.index("abbrev guardAvailable : Prop")
    end = s.index("theorem probeCluster_lx_at ")
    if s[start:end].strip() not in methods:
        raise ValueError("guardAvailable has drifted")
    s = s[:start] + s[end:]
    # Reuse the actual top-level typeclass instances and client statements.
    binder = methods.split("theorem guardMethods ", 1)[1].split(" : guardAvailable :=", 1)[0]
    extra = s[s.rindex("namespace Perennial.EtcdGrove.etcd_dist\n"):].split("/--")[0]
    extra += "open scoped Perennial.EtcdGrove.http\nopen go_etcd_io.etcd.server.v3.etcdserver.api\n\n"
    args = {
        "Safe": "",
        "ClientList": " d Hd boot Hbf Henv xs hu hn σs g Hσs Hσc HEnv Hbinlog Hfips Hmux",
        "Mixed": " d Hd boot Hbf Henv loops rounds n hn σs σm σp σd g Hσs Hσc HEnv Hbinlog Hfips Hmux",
    }
    for name, values in args.items():
        header = s.split("theorem guard" + name + " ", 1)[1].split(":= by", 1)[0]
        header = once(header, "(hAPI : guardAvailable)", binder)
        extra += f"theorem probe{name} {header}:=\n  guard{name} (guardMethods hAll){values}\n\n"
    extra += "end Perennial.EtcdGrove.etcd_dist\n\n"
    return s + extra + "".join(f"#print axioms Perennial.EtcdGrove.etcd_dist.probe{name}\n" for name in args)


def select(name, s):
    key = ".".join(name.split(".")[-2:])
    leaf = name.split(".")[-1]
    if leaf == "RestartStartBridgeLinked":
        start = s.rindex("/--", 0, s.index("theorem EtcdServer.wp_startCrRestart_saved"))
        return s[:start] + s[s.rindex("end bridge"):]
    if key == "robust.ThmA":
        first = s.index("set_option maxHeartbeats 6400000 in")
        reindex = s.index("set_option maxHeartbeats 1600000 in\n/-- Reindex")
        cluster = s.index("set_option maxHeartbeats 1600000 in\n/-- The cluster allocates")
        return s[:first] + s[reindex:cluster] + s[s.rindex("end crash\n"):]
    if leaf in SKIP:
        s = re.sub(r"^/--", "/-", s, flags=re.M)
        drop = "|".join(SKIP[leaf].split())
        return re.sub(r"^theorem (?:" + drop + r") [^\n]*(?:\n(?:[ \t].*|(?=\n)))*", "", s, flags=re.M)
    if key not in KEEP:
        return s
    if leaf == "WriterStageLinked":
        # The scoped opens otherwise attach to the next section terminator.
        s = s.replace("open Iris.ProofMode Iris.Std in", "open Iris.ProofMode Iris.Std")
        s = s.replace("open Iris.ProofMode in", "open Iris.ProofMode")
    if key in ("restart.NewServerImageLaw4", "restart.NewServerImageLaw4Sel",
               "restart.NewServerImageLaw4SelLinked"):
        s = re.sub(r"^(?:set_option [^\n]* in\n)?(?:/--(?:(?!-/)[\s\S])*-/(?=\ntheorem newServer_law)[\s]*)?"
                   r"theorem newServer_law[\s\S]*?(?=^end )", "", s, flags=re.M)
    keep = set(KEEP[key].split())
    s = re.sub(r"^/--", "/-", s, flags=re.M)
    s = re.sub(r"^#print axioms [^\n]*", "", s, flags=re.M)
    s = re.sub(r"^(?:(?:set_option [^\n]* in|omit [^\n]* in|include [^\n]* in)\n)*"
               r"(?:private )?theorem (\S+)[^\n]*(?:\n(?:[ \t].*|(?=\n)))*",
               lambda m: m[0] if m[1].split(".")[-1] in keep else "", s, flags=re.M)
    s = re.sub(r"^set_option [^\n]* in\n", "", s, flags=re.M)
    return re.sub(r"^example [^\n]*(?:\n[ \t].*)*", "", s, flags=re.M)


def main(out):
    files = guards()
    files["GuardSafe"] = compose(files["GuardSafe"], files["GuardMethods"])
    replay = set(files)

    def source(name):
        if name in files:
            return files[name]
        path = Path(name.replace(".", "/") + ".lean")
        return path.read_text() if path.exists() else ""

    @cache
    def affected(name):
        if name in REDIRECT:
            return True
        # Traverse every child, including those past the first changed one.
        changed = [affected(k) for k in IMPORT.findall(source(name))
                   if k.startswith(("Proof.", "Spec.", "Guard"))]
        if any(changed) or name in EXTRA:
            replay.add(name)
            return True
        return False

    for root in files:
        affected(root)

    def target(name):
        if name in REDIRECT:
            return REDIRECT[name]
        if name in files or name not in replay:
            return name
        return "Joint_" + name.replace(".", "_")

    modules = {target(k) for k in replay}
    if len(modules) != len(replay):
        raise ValueError("scratch module name collision")
    external = set()
    rules = []
    for name in sorted(replay):
        text = IMPORT.sub(lambda m: m[0].replace(m[1], target(m[1])), source(name))
        if name not in files:
            text = select(name, text)
        (out / (target(name) + ".lean")).write_text(text)
        deps = set(IMPORT.findall(text))
        external.update(deps - modules - {"ProbeLink", "ProbeBoot"})
        inputs = " ".join(d + ".olean" for d in sorted(deps & modules))
        rules.append(f"{target(name)}.olean: {target(name)}.lean {inputs}".rstrip())
    (out / "deps").write_text("".join("+" + d + "\n" for d in sorted(external)))
    (out / "Makefile").write_text(
        "all: GuardSafe.olean\n"
        "%.olean: %.lean\n"
        "\t@lean -R . -o $@ $< >$*.out 2>&1 || { tail -60 $*.out; exit 1; }\n"
        + "\n".join(rules) + "\n")
    print(f"{len(modules)} review modules in {out}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
