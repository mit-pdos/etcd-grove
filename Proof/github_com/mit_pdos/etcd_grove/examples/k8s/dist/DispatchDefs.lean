/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the dispatch's shares (K12 step S4, `notes/k8s-dist-k12-scope.md` §3.2)

What the machines' entry points (`Orchestrator`, `MainDeployment`, `MainReady`, `NodeDeployment`,
`NodeMain`) hand to the workloads' code:

- `wlPureK w`: the workload's bounds, as `WellFormed` gives them (`Workload.StoreOk`/`CompactorOk` by kind).
- `orchMachinePureK`: the orchestrator machine's pure facts (`RunStore.spec`'s: a watch environment, the
  thread and receipt bounds, `EtcdError` an `errors.As` target), which its boot discharges.
- `clusterShare Γ epsL`: the cluster seen at the members' endpoints `epsL`, at an auth-off view `Γ`, with a
  persistent read update (`kvReadAu`, `kv.Get.spec`'s), for `AwaitCluster`'s read.
- `storeOrchShare Γ epsL addrsL`: **the store orchestrator's share, `RunStore.spec`'s precondition** (its
  resources and the premises the dispatch does not discharge), at some store configuration, seed posts and
  mask: K10's start must give it (the API servers' contract `storeDoOk`, the revision law).
- The compactor orchestrator's share and the client machines' shares are **parameters** (`cO`, `sN`, `cN`):
  they are K10's and K11's protocol shapes (the S1 start design), not designed yet. `RunCompactor.spec`,
  `StoreNode.spec` and `CompactorNode.spec` are drafts over the same parameters.
- `wlShareK cO w epsL addrsL`: a workload orchestrator's (the cluster, then its kind's arm); `orchShareK cO d j`
  workload `j`'s of the deployment `d`; `nodeArmK sN cN w c addrsL epsL` client machine `c`'s of `w`;
  `nodeShareK sN cN d n` the deployment's `n`-th client machine's (`Deployment.nodeOf`, Go's `Node`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Net k8s client etcd_dist k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section pure
variable [GooseExts]

/-- **The workload's bounds** (`WellFormed`'s, by kind). -/
def wlPureK (w : Workload) : Prop :=
  (w.kind = storeKind → w.StoreOk) ∧ (w.kind = compactorKind → w.CompactorOk)

/-- The members' client endpoints of a deployment (etcd-dist's `Deployment.Endpoints`). -/
def Deployment.eps (d : Deployment) : List GoString := d.cluster.members.map etcd_dist.Member.client

/-- **Go's `d.Node(n)`** (`deploy.go`): the `n`-th client machine's workload index and index in it. -/
def Deployment.nodeOf (d : Deployment) (n : w64) : Option (w64 × w64) :=
  if sint.Z n < 0 then none
  else if sint.Z n < sint.Z (distNodeCount d.storeW.val) then some (W64 0, n)
  else if sint.Z (n - distNodeCount d.storeW.val) < sint.Z (distNodeCount d.compW.val) then
    some (W64 1, n - distNodeCount d.storeW.val)
  else none

end pure

section pureLemmas
variable [GooseExts]

/-! Pure lemmas of the dispatch proofs (`word` is slow in their large contexts). -/

theorem sum_nowrap (a b : w64) (ha : 0 ≤ sint.Z a) (hb : 0 ≤ sint.Z b) (h : sint.Z a + sint.Z b < 2 ^ 31) :
    sint.Z (a + b) = sint.Z a + sint.Z b := by
  word

/-- A store workload's address count is its clients, without wrapping. -/
theorem addrCount_store (w : Workload) (h : w.StoreOk) :
    sint.Z (distAddrCount w.val) = w.storeClients := by
  obtain ⟨hk, hc, hw, -, -, -, hlt, -⟩ := h
  have hk0 : w.kind = W64 0 := hk
  unfold distAddrCount Workload.val Workload.storeClients
  simp only [hk0, ↓reduceIte]
  exact sum_nowrap _ _ hc hw hlt

theorem len_of {α : Type} (l : List α) (s : GoSlice) (x : w64)
    (h : l.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len) (he : s.len = x) : (l.length : Int) = sint.Z x := by
  subst he; word

theorem ne_nil_of {α : Type} (l : List α) (s : GoSlice)
    (h : l.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len) (hne : ¬s.len = W64 0) : l ≠ [] := by
  intro he; rw [he] at h; apply hne; simp at h; word

theorem w1_ne_w0 : (W64 1 : w64) ≠ W64 0 := by decide

/-- A well-formed deployment's store workload meets `wlPureK`. -/
theorem wlPureK_store {d : Deployment} (hd : d.WellFormed) : wlPureK d.storeW := by
  have hs := hd.2.2.2.2.1
  refine ⟨fun _ => hs, fun h => absurd (h.symm.trans hs.1) ?_⟩
  unfold compactorKind storeKind; exact w1_ne_w0

/-- A well-formed deployment's compactor workload meets `wlPureK`. -/
theorem wlPureK_comp {d : Deployment} (hd : d.WellFormed) : wlPureK d.compW := by
  have hc := hd.2.2.2.2.2.1
  refine ⟨fun h => absurd (hc.1.symm.trans h) ?_, fun _ => hc⟩
  unfold compactorKind storeKind; exact w1_ne_w0

/-- The members' client endpoints of a well-formed deployment are plain (etcd-dist's `members_plain`). -/
theorem eps_plain {d : Deployment} (hd : d.WellFormed) : plainEndpoints d.eps := by
  have Hd := hd.1
  obtain ⟨hne, -⟩ := Hd.members
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), fun ep hep => ?_⟩
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hep
  apply addrOk_plainEndpoint
  apply Hd.addrs.2
  simp only [etcd_dist.Deployment.addrs]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm', by simp⟩)

end pureLemmas

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
variable [π : NetProtoGS]

/-- **The orchestrator machine's pure facts** (see the file header). -/
abbrev orchMachinePureK : Prop :=
  Nonempty (WEnv GF) ∧ threadBound GF ≤ 2 ^ 30 ∧ receiptBound GF ≤ 2 ^ 63 ∧
    errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty

/-- **The cluster at the endpoints `epsL`** (see the file header). -/
def clusterShare (Γ : DistView) (epsL : List GoString) : IProp GF :=
  iprop(⌜Γ.auth = false⌝ ∗ membersAt (Gg := hG.goose_globalGS) epsL Γ ∗
    kvReadAu (Gg := hG.goose_globalGS) Γ.kv (fun _ => iprop(True)))

/-- **The store's contract** (`storeOrchShare`'s wand) at the configuration `c`, seed posts `Q` and mask `E`:
after both seeds, the revision law and the API servers' contract `storeDoOk` for `StoreCodec()`'s codec, its
triple under the precondition `P`. The start gives it at `P := isPkgInit dist` (the codec's own spec needs the
package's fact, which exists only once the program initialized it); `storeContract_close` turns it into
`RunStore.spec`'s form (`P := True`) where the package fact is known. -/
def storeContract (c : StoreCfg GF DObj) (Q : GoString → KVState → IProp GF) (E : CoPset)
    (addrsL : List GoString) (P : IProp GF) : IProp GF :=
  iprop(∀ (r1 r2 : w64) (σ1 σ2 : KVState), Q kA σ1 -∗ Q kB σ2 -∗
      ⌜uint.nat r1 = σ1.rev + 1 ∧ uint.nat r2 = σ2.rev + 1 ∧ 1 < uint.nat r1 ∧ uint.nat r1 < uint.nat r2⌝ ={⊤}=∗
      ⌜uint.nat r2 < storeRevBound⌝ ∗ ∃ libState : linkv.PSet HSt Input → IProp GF,
        libState (pMF (seedSharedL r1 r2) decOp).init ∗
        {{ P }} (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec)) (Val #()))
        {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd;
            storeDoOk c (seedSharedL r1 r2) libState E addrsL cd }})

/-- **The store orchestrator's share**: `RunStore.spec`'s precondition at `Γ` (see the file header), but the
contract's codec triple under the package fact (`storeContract`). -/
def storeOrchShare (Γ : DistView) (epsL addrsL : List GoString) : IProp GF :=
  iprop(∃ (c : StoreCfg GF DObj) (Q : GoString → KVState → IProp GF) (E : CoPset),
    ⌜(↑lintest.lintestN : CoPset) ⊆ ⊤ \ E⌝ ∗
    ([∗list] a ∈ addrsL, ∃ P Q, addrProto (Gg := hG.goose_globalGS) a P Q) ∗
    ([∗list] k ∈ [kA, kB], ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV Γ.kv (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM Q k σ }>) ∗
    storeContract c Q E addrsL (isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist))

/-- **The contract with the package fact known** (`RunStore.spec`'s form). -/
theorem storeContract_close (c : StoreCfg GF DObj) (Q : GoString → KVState → IProp GF) (E : CoPset)
    (addrsL : List GoString) (P : IProp GF) [Persistent P] :
    P ∗ storeContract c Q E addrsL P ⊢ storeContract c Q E addrsL iprop(True) := by
  iintro ⟨#HP, H⟩
  iunfold storeContract at H
  iunfold storeContract
  iintro %r1 %r2 %σ1 %σ2 HA HB %Hr
  imod H $$ HA HB %Hr with ⟨%Hb, %ls, Hls, #Ht⟩
  imodintro
  isplitr; · ipureintro; exact Hb
  iexists ls
  iframe Hls
  imodintro
  iintro %Φ - HΦ
  iapply Ht $$ HP HΦ

/-- **A workload orchestrator's share** (see the file header); `cO` is the compactor's (K11's). -/
def wlShareK (cO : List GoString → IProp GF) (w : Workload) (epsL addrsL : List GoString) : IProp GF :=
  iprop(∃ Γ, clusterShare Γ epsL ∗
    (if w.kind = storeKind then storeOrchShare Γ epsL addrsL
     else if w.kind = compactorKind then cO addrsL else True))

/-- **Workload `j`'s orchestrator share** of the deployment `d` (Go's `d.Workload(j)`). -/
def orchShareK (cO : List GoString → IProp GF) (d : Deployment) (j : w64) : IProp GF :=
  if j = W64 0 then wlShareK cO d.storeW d.eps d.storeAddrs
  else if j = W64 1 then wlShareK cO d.compW d.eps d.compAddrs else iprop(True)

/-- **Client machine `c` of `w`'s share**: the store's API server machine's `sN` (K10's), the compactor's
machine's `cN` (K11's). -/
def nodeArmK (sN : Workload → w64 → List GoString → List GoString → IProp GF)
    (cN : w64 → List GoString → List GoString → IProp GF)
    (w : Workload) (c : w64) (addrsL epsL : List GoString) : IProp GF :=
  if w.kind = storeKind then sN w c addrsL epsL
  else if w.kind = compactorKind then cN c addrsL epsL else iprop(True)

/-- **The deployment's `n`-th client machine's share** (`Deployment.nodeOf`). -/
def nodeShareK (sN : Workload → w64 → List GoString → List GoString → IProp GF)
    (cN : w64 → List GoString → List GoString → IProp GF) (d : Deployment) (n : w64) : IProp GF :=
  match d.nodeOf n with
  | some (j, c) =>
    if j = W64 0 then nodeArmK sN cN d.storeW c d.storeAddrs d.eps
    else nodeArmK sN cN d.compW c d.compAddrs d.eps
  | none => iprop(True)

end defs

end k8s_dist
end EtcdGrove
end Perennial
