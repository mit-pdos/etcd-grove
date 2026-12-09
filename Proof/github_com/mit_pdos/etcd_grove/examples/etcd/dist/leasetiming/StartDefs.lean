/-
Lean-first (no Rocq counterpart).

# Class T's shares at one view (`notes/lease-timing-scw-proof.md`, "Phase 4")

The orchestrator and every client machine of `leaseTiming` must see one view `Γ` of the cluster: the nodes serve
`ltSvc (upd Γ)` (`ltNodePre`), and `RunLeaseTiming.specSvc`'s `ltDo.law` is at that service. As for watch's writers
(`dist/Start.lean`'s `watch_start`), the view is the start's: it allocates `remote`'s slot map (`mapCtx_alloc`, `ops ·
readTries` calls per node) and sets every node's address to the service at `Γ` (`addrs_set_proto`), once. The
orchestrator's share `ltOrchShare upd K eps ns nops` holds `Γ` with the nodes' `svcAddr`s and their call budgets; each
node's `svcAddr` at the same `Γ` goes into its `ltNodePreG` (`ltNodePre` at the global ghost state). `svcAddr` is a
persistent registration of the address's protocol, so the node's `∃ Γ` and the orchestrator's name one service.

`K Γ`: the share's KV-dependent part (the library state at `ltM`'s initial state, what the pending-writes invariant
needs), a parameter until the KV ruling (#90).

Used by `wlShare`/`wlNodeShare`'s kind-11 arms (`client/Shares.lean`, #90 P3) at `upd := fun _ => ltUpd γ ltEop`,
`K := fun _ => ltCtx γ ∗ ltLib γ ltInit` and the node side's share `N := ltNodeShare γ` (`NodeInv.lean`); class T's
start (`dist/Start.lean`) runs `lt_start` and `ltNodeShare_alloc` at `c.view`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [ρ : RemoteGS]

/-- **The orchestrator's share** (see the file header). -/
def ltOrchShare (upd : LtUpd GF) (K : DistView → IProp GF) (eps ns : List GoString) (nops : w64) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜ltViewOk Γ⌝ ∗ membersAt (Gg := Gg) eps Γ ∗ mapCtx (Gg := Gg) (I := Input) ∗
    ([∗list] a ∈ ns, svcAddr (Gg := Gg) (ltSvc (upd Γ)).toRSvc a ∗
      budUnits (Gg := Gg) a (sint.nat nops * readTries)) ∗ K Γ)

/-- **A client machine's share**, `ltNodePre` at the global ghost state (`wlNodeShare`'s arms are). -/
def ltNodePreG (upd : LtUpd GF) (N : DistView → IProp GF) (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜ltViewOk Γ ∧ plainEndpoints eps ∧ Nonempty (WEnv GF)⌝ ∗
    membersAt (Gg := Gg) eps Γ ∗ svcAddr (Gg := Gg) (ltSvc (upd Γ)).toRSvc addr ∗ N Γ)

end shares

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

omit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions] in
/-- **Class T's start** (see the file header): from the registry, the client machines' addresses unset, the members
at `Γ` and the KV part `K Γ`, the orchestrator's share at `Γ` and every node's `svcAddr` at the same `Γ`. -/
theorem lt_start (upd : LtUpd GF) (K : DistView → IProp GF) (Γ : DistView) (hΓ : ltViewOk Γ)
    (eps ns : List GoString) (nops : w64) (hnd : ns.Nodup) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ ns, addrUnset (Gg := Gg) a) -∗ membersAt (Gg := Gg) eps Γ -∗ K Γ ={⊤}=∗
      ∃ ρ : RemoteGS, ltOrchShare (Gg := Gg) (ρ := ρ) upd K eps ns nops ∗
        [∗list] a ∈ ns, svcAddr (Gg := Gg) (ρ := ρ) (ltSvc (upd Γ)).toRSvc a := by
  iintro #Hreg Hs #Hm HK
  imod mapCtx_alloc (Gg := Gg) (I := Input) ⊤ ns (sint.nat nops * readTries) hnd with ⟨%ρ, -, #Hmc, Hu⟩
  imod addrs_set_proto (Gg := Gg) ⊤ (fun a => reqP (Gg := Gg) (ρ := ρ) (ltSvc (upd Γ)).toRSvc a)
      (fun _ => repP (Gg := Gg) (ρ := ρ) (ltSvc (upd Γ)).toRSvc) ns $$ Hreg Hs with #Ha
  imodintro
  iexists ρ
  isplitl [HK Hu]
  · iunfold ltOrchShare
    iexists Γ
    isplitr
    · ipureintro; exact hΓ
    isplitr
    · iexact Hm
    isplitr
    · iexact Hmc
    iframe HK
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitr
    · unfold svcAddr; iexact Ha
    · iexact Hu
  · unfold svcAddr; iexact Ha

omit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions] in
/-- A node's share from the start's `Γ`: its `svcAddr` there, the members and the node side's share `N Γ`. -/
theorem ltNodePreG_of [ρ : RemoteGS] (upd : LtUpd GF) (N : DistView → IProp GF) (Γ : DistView) (addr : GoString)
    (eps : List GoString) (h : ltViewOk Γ ∧ plainEndpoints eps ∧ Nonempty (WEnv GF)) :
    membersAt (Gg := Gg) eps Γ ∗ svcAddr (Gg := Gg) (ltSvc (upd Γ)).toRSvc addr ∗ N Γ ⊢
      ltNodePreG (Gg := Gg) upd N addr eps := by
  iintro ⟨Hm, Ha, HN⟩
  iunfold ltNodePreG
  iexists Γ
  iframe
  ipureintro
  exact h

end start

end leasetiming
end EtcdGrove
end Perennial
