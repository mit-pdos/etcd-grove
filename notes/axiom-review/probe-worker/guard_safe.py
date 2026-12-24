"""Generate an etcd_robust.spec check using both guarded deployment paths."""
from guarded import dist, read, once
from guard_cluster import part, starts, available

fresh = read(dist + "m1.FreshLawGuardedLinked")
proof = read(dist + "robust.ThmA")
boot = read(dist + "m1.MaintBootLinked")
direct = read(dist + "m1.MaintRobustLinked")
results = read(dist + "m1.Results")
prefix = dist.removesuffix("crash.")
print("import GuardCluster")
for src in (boot, direct, results):
    for line in src.splitlines():
        if line.startswith("public import ") and not line.endswith((
            "MaintBootLinked", "MaintClusterLinked", "DistCorruptLinksLinked", "LeaseBootMonoLinked"
        )):
            print(line.removeprefix("public "))
print("import", dist + "m1.LeaseServeOffLinked")
print("import", prefix + "CorruptLawsLinked")
print("set_option linter.unusedSectionVars false\nset_option linter.unusedVariables false")
print("set_option maxRecDepth 100000\nset_option synthInstance.maxSize 4096")
print("set_option synthInstance.maxHeartbeats 400000\nnoncomputable section")
print(part(proof, "namespace Perennial\n", "\nsection\nvariable [GooseExts]"))
print(part(proof, "section crash", "/-- Keep the member"))
print(available)
# Use the guarded member under the ordinary (non-Maintenance) addresses.
chain = part(proof, "theorem clusterStartDCC_R_lx_at [", "set_option maxHeartbeats 1600000 in\n/-- Reindex")
chain = chain.replace("clusterStartDCC_R_lx_at_input", "guardCluster").replace("clusterStartDCC_R", "probeCluster")
chain = chain.replace("    (hCL :", starts + "    (hCL :")
chain = chain.replace("hLaws hServe hCL", "hLaws hServe hStart hCL").replace("none hLaws ?_ hCL", "none hLaws ?_ hStart hCL")
ret = part(proof, "set_option maxHeartbeats 1600000 in\n/-- The cluster allocates", "/-- The auth-off specialization")
ret = ret.replace("etcdBootCMode_R_retention", "probeRetention").replace("clusterStartDCC_R", "probeCluster")
ret = once(ret, "    (d : Deployment)", "    (hAPI : guardAvailable) (d : Deployment)")
ret = once(ret, "hLaws boot c i) hServe hCL", "hLaws boot c i) hServe (hAPI (G := G)).2.2 hCL")
print((chain + ret).replace("MemberDiskI.Laws", "MemberDiskI.GuardLaws"))
print("end crash\nend etcd_dist\nend EtcdGrove\nend Perennial\nend")

# Replicate the standard corruption checks and the non-Maintenance laws.
print(part(fresh, "set_option linter.unusedSectionVars", "section member"))
print(part(fresh, "end member\nattribute", "/-- The two boot paths").removeprefix("end member\n"))
print(part(read(dist + "m1.DistCorruptLinksLinked"), "theorem distCorruptLinks_law_holds", "end Perennial.EtcdGrove"))
mode = part(fresh, "theorem etcdBootCMode_of_serve", "theorem etcdBootCNone_of_serve")
mode = mode[:mode.index("    exact hServe L") + len("    exact hServe L")]
mode = mode.replace("etcdBootCMode_of_serve", "guardMode (hAPI : guardAvailable)")
mode = mode.replace("etcdBootCMode_R_retention (wt := false)", "probeRetention (wt := false) hAPI")
mode = once(mode, part(mode, "    apply laws_imgR", "  · intro π L"), """    obtain ⟨hTransport, hWriter, _⟩ := hAPI (G := G)
    apply guardLaws_imgR (Stage1.realRGuarded (G := G) d π bl c i) c d bl i
    refine X04.hypsGuarded_lx c d bl i a Hd hcret hb he (Or.inr Hcls.2) hprefix hs hWriter
      (hCL (G := G)) _ false ?_
    exact X04.newServer_law_imageGuarded_lx c d bl i a Hd hcret hb he (Or.inr Hcls.2) hprefix hs
      (hCL (G := G)) _ false hTransport
      (X04.newServerFresh_law_guarded_lx c d bl i a (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) Hd hcret hb he (Or.inr Hcls.2) hprefix hs Hfips hTransport (hCL (G := G)))
""")
print(mode)
print("end Perennial.EtcdGrove.etcd_dist.Skel\nend")

# Check the Maintenance boot, including the actual clients and health calls.
b = boot.split("@[expose] public section")[1]
b = b.replace("etcdBootC_maint :", "guardBoot (hAPI : guardAvailable) :")
b = b.replace("clusterStartDCC_maint", "guardMaint")
b = once(b, "  imod (guardMaint", "  obtain ⟨hTransport, hWriter, hStart⟩ := hAPI (G := G)\n  imod (guardMaint")
print(once(b, "hb kf (fun L", "hb kf hTransport hWriter hStart (fun L"))

top = results.split("@[expose] public section")[1]
top = once(top, "etcd_safe :", "guardSafe (hAPI : guardAvailable) :")
top = once(top, "etcdBootC_maint d", "guardBoot hAPI d")
for name, label, method in [
    ("none", "retention", "Serve_dist.offNone_of_canon (hG := ⟨G, atCtx L⟩) (Skel.Stage1.hServe L)"),
    ("mono", "mono", "Serve_dist.specAtOffMono_holds (hG := ⟨G, atCtx L⟩)"),
    ("revocable", "revocable", "Serve_dist.specAtOffRevocable_holds (hG := ⟨G, atCtx L⟩)"),
]:
    top = once(top, f"exact Skel.etcdBootCOff_{label} Skel.distCorruptLinks_law_holds",
               f"""apply Skel.guardMode hAPI false .{name} Skel.distCorruptLinks_law_holds
                  intro _ _ _ _ _ _ _ _ _ G π L
                  exact {method}""".replace("apply Skel.", "\n                  apply Skel."))
top = once(top, "Skel.etcdBootCMode_of_serve true", "Skel.guardMode hAPI true")
print(top.replace("#print axioms etcd_safe", ""))
print("#print axioms Perennial.EtcdGrove.etcd_dist.guardSafe")

# Use the same cluster construction for the mixed client list and its
# concrete Maintenance + PutGet + durable-writer instance.
mixed = direct.split("@[expose] public section")[1]
mixed = mixed.replace("etcd_robust_clientList", "guardClientList").replace("etcd_robust_mixed", "guardMixed")
mixed = mixed.replace("    (d : Deployment) (Hd :", "    (hAPI : guardAvailable) (d : Deployment) (Hd :")
mixed = once(mixed, "  have hcs := clusterStartDCC_maint",
             "  obtain ⟨hTransport, hWriter, hStart⟩ := hAPI (G := inferInstance)\n  have hcs := guardMaint")
mixed = once(mixed, "hb noFloor (fun L", "hb noFloor hTransport hWriter hStart (fun L")
print(once(mixed, "refine guardClientList d", "refine guardClientList hAPI d"))
print("#print axioms Perennial.EtcdGrove.etcd_dist.guardClientList")
print("#print axioms Perennial.EtcdGrove.etcd_dist.guardMixed")
