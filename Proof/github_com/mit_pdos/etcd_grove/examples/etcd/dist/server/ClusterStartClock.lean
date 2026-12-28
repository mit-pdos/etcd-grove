/-
Lean-first (no Rocq counterpart).

# The cluster's start with the clock tie's mirror (#90, P3; R2 of the promise ghost)

Coordinator-E's ruling (#84 7577991271, option (a)): the start allocates the KV names' clock name with its mirror
(`ClockMirror.lean`, `clockMirror_alloc`) and the cluster at it, so the cluster's KV names carry the mirror invariant
`clockTieInv γk`. `clusterStartDC_tie` is the full start's cluster (`clusterStartDC`, `ClusterStartD.lean`) with that
invariant beside its post: the mirror, then `clusterStartDCK` at the mirror's clock name.

(#90, the promise ghost's R2, coordinator-E #84 7586648442) Moved from the lease-timing workload
(`leasetiming/ClusterAllocTie.lean`, session 17) to the dist start, beside `clusterStartDCK`, names, namespace and
statement unchanged: the mirror is the cluster's, allocated by the dist start (`etcd_start`, `Start.lean`), which hands
it to the workload (`ltNodeShare_alloc`, under `lmOf d = .revocable`) and, later, to the server's clock-reading lease
paths (`clockTieInv` stays a persistent fact beside the KV invariant `kvInv`, not inside it: it needs the clock
extension's instances, which the server's sections do not have). The starts of the other deployments
(`clusterStartDC`: `TopLevelRobustness`, `StartAuth`, the boot-only and crash starts) name no clock and are unchanged.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClockMirror
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartD

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart etcd_dist

section start
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`clusterStartDC` with the clock tie's mirror** (see the file header). -/
theorem clusterStartDC_tie_at (d : Deployment) (Addr : ClusterNames → GoString → w64 → IProp GF)
    [∀ c a i, Persistent (Addr c a i)] (hset : addrsSet.law d Addr) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart d.ids)
    (cret : Nat) (Hcmp : v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret)
    (Hon : d.cfg.auth = true → cret = 0) :
    ⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γ.vs = distPs d ∧ c.γ.cl.leaderIds = GMap.listToSet (distPs d)⌝ ∗
        clockTieInv (Gg := G) c.γk ∗
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cret ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := GF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        -- (#102 item 16) the right to disarm, unspent
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, Addr c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i
          (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) := by
  iintro #Hreg Hs
  imod (clockMirror_alloc (Gg := G) ⊤) with ⟨%k, #Hm⟩
  -- (#90 pg26, S7a) the mirror, instance-free, to the KV invariant (`leaseTimeInvK`)
  ihave #Htie : (⌜lm = .revocable⌝ -∗ clockTieXc k) $$ []
  · iintro %_
    iapply (clockTieXc_intro (Gg := G) k)
    iexact Hm
  imod (clusterStartDCK_at d Addr hset Hd boot Hbf Hrb lm hap cret Hcmp Hon k) $$ Htie Hreg Hs with ⟨%c, Hids, %hclk, -, H⟩
  imodintro
  iexists c
  iframe Hids H
  unfold clockTieInv
  rw [hclk]
  iexact Hm

theorem clusterStartDC_tie (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart d.ids)
    (cret : Nat) (Hcmp : v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret)
    (Hon : d.cfg.auth = true → cret = 0) :
    ⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, clockTieInv (Gg := G) c.γk ∗
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cret ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := GF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        -- (#102 item 16) the right to disarm, unspent
        disarmPend c.γk ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i := by
  have h := clusterStartDC_tie_at d (withHealth d noFloor fun c a mid => etcdAddrAt (GF := GF) a (c.view d.cfg.auth) mid)
    (addrsSet_withHealth d Hd.idsNodup.1 noFloor _ fun c => clientsAt_start (GF := GF) (c.view d.cfg.auth)) Hd boot Hbf
    Hrb lm hap cret Hcmp Hon
  iintro #Hreg Hs
  imod h $$ Hreg Hs with ⟨%c, -, H1, H2, Hf, Hkv, Hdar, Hcs, H⟩
  imodintro
  iexists c
  iunfold clientSvcFacts
  iframe H1 H2 Hf Hkv Hdar H
  iapply withHealth_addrs d noFloor (fun c a mid => etcdAddrAt (GF := GF) a (c.view d.cfg.auth) mid) c $$ Hcs

end start

end leasetiming
end EtcdGrove
end Perennial
