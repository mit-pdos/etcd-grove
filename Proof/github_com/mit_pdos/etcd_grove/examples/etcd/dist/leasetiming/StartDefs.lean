/-
Lean-first (no Rocq counterpart).

# Class T's shares at one view and one set of names (`notes/lease-timing-scw-proof.md`, "Phase 4", "Phase 5")

The orchestrator and every client machine of `leaseTiming` see one view `Γ` of the cluster and one set of names `γ`
(`Ghost.lean`): the nodes serve `ltSvc (ltUpd γ Γ)` (`ltNodePre`), and `RunLeaseTiming.specSvc`'s `ltDo.law` is at
that service. As for watch's writers (`dist/Start.lean`'s `watch_start`), they are the start's: it allocates the
names (`lt_alloc`: the model's ghost variable, the orchestrator's half in `ltK γ Γ`, the other in the machines'
invariant `ltInv γ Γ`), `remote`'s slot map (`mapCtx_alloc`, `ops · readTries` calls per node), and sets every node's
address to the service at `γ`, `Γ` (`addrs_set_proto`), once. The orchestrator's share `ltOrchShare eps ns nops` holds
`Γ` and `γ` with the nodes' `svcAddr`s and their call budgets, `ltK γ Γ` and the workload's bounds; each node's
`ltNodePreG addr eps` holds the same `Γ`, `γ` (the invariant and its `svcAddr`). `svcAddr` is a persistent
registration of the address's protocol, so the node's `∃ Γ γ` and the orchestrator's name one service.

`wlShare`'s and `wlNodeShare`'s kind-11 arms (`client/Shares.lean`) are `ltOrchShare` and `ltNodePreG`.

`ltDoFixed.law`: `ltDo.law` at the fixed service, library state, mask and call resource, for every names and view;
a law no proof gives yet (the linking module's `ltDo_law_holds`, `sorry`).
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
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [ρ : RemoteGS]

/-- **The orchestrator's share** (see the file header). -/
def ltOrchShare (eps ns : List GoString) (nops : w64) : IProp GF :=
  iprop(∃ (Γ : DistView) (γ : LtNames),
    ⌜ltViewOk Γ ∧ (ns.length : Int) < 2 ^ 31 ∧ 0 ≤ sint.Z nops ∧ (ns.length : Int) * sint.Z nops < 2 ^ 60⌝ ∗
    membersAt (Gg := Gg) eps Γ ∗ mapCtx (Gg := Gg) (I := Input) ∗
    ([∗list] a ∈ ns, svcAddr (Gg := Gg) (ltSvc (ltUpd (Gg := Gg) γ Γ)).toRSvc a ∗
      budUnits (Gg := Gg) a (sint.nat nops * readTries)) ∗ ltK (Gg := Gg) γ Γ)

/-- **A client machine's share** (see the file header): `ltNodePre` but its pure facts that are the machine's. -/
def ltNodePreG (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γ : LtNames), ⌜ltViewOk Γ⌝ ∗ membersAt (Gg := Gg) eps Γ ∗ ltInv (Gg := Gg) γ Γ ∗
    svcAddr (Gg := Gg) (ltSvc (ltUpd (Gg := Gg) γ Γ)).toRSvc addr)

end shares

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Class T's start** (see the file header): from the registry, the client machines' addresses unset and the
members at `Γ`, names `γ`, the orchestrator's share and the machines' invariant at `γ`, `Γ`, and every node's
`svcAddr` there. -/
theorem lt_start (Γ : DistView) (hΓ : ltViewOk Γ) (eps ns : List GoString) (nops : w64) (hnd : ns.Nodup)
    (hb : (ns.length : Int) < 2 ^ 31 ∧ 0 ≤ sint.Z nops ∧ (ns.length : Int) * sint.Z nops < 2 ^ 60) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ ns, addrUnset (Gg := Gg) a) -∗ membersAt (Gg := Gg) eps Γ ={⊤}=∗
      ∃ (ρ : RemoteGS) (γ : LtNames), ltOrchShare (Gg := Gg) (ρ := ρ) eps ns nops ∗ ltInv (Gg := Gg) γ Γ ∗
        [∗list] a ∈ ns, svcAddr (Gg := Gg) (ρ := ρ) (ltSvc (ltUpd (Gg := Gg) γ Γ)).toRSvc a := by
  iintro #Hreg Hs #Hm
  imod (lt_alloc (Gg := Gg) Γ) with ⟨%γ, HK, #Hinv⟩
  imod mapCtx_alloc (Gg := Gg) (I := Input) ⊤ ns (sint.nat nops * readTries) hnd with ⟨%ρ, -, #Hmc, Hu⟩
  imod addrs_set_proto (Gg := Gg) ⊤ (fun a => reqP (Gg := Gg) (ρ := ρ) (ltSvc (ltUpd (Gg := Gg) γ Γ)).toRSvc a)
      (fun _ => repP (Gg := Gg) (ρ := ρ) (ltSvc (ltUpd (Gg := Gg) γ Γ)).toRSvc) ns $$ Hreg Hs with #Ha
  imodintro
  iexists ρ, γ
  isplitl [HK Hu]
  · iunfold ltOrchShare
    iexists Γ, γ
    isplitr
    · ipureintro; exact ⟨hΓ, hb⟩
    isplitr
    · iexact Hm
    isplitr
    · iexact Hmc
    iframe HK
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitr
    · unfold svcAddr; iexact Ha
    · iexact Hu
  isplitr
  · iexact Hinv
  · unfold svcAddr; iexact Ha

/-- A node's share from the start's `Γ` and `γ`: the members, the invariant and its `svcAddr` there. -/
theorem ltNodePreG_of [ρ : RemoteGS] (Γ : DistView) (γ : LtNames) (addr : GoString) (eps : List GoString)
    (h : ltViewOk Γ) :
    membersAt (Gg := Gg) eps Γ ∗ ltInv (Gg := Gg) γ Γ ∗
        svcAddr (Gg := Gg) (ltSvc (ltUpd (Gg := Gg) γ Γ)).toRSvc addr ⊢
      ltNodePreG (Gg := Gg) addr eps := by
  iintro ⟨Hm, Hi, Ha⟩
  iunfold ltNodePreG
  iexists Γ, γ
  iframe
  ipureintro
  exact h

end start

section machine
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **A machine's `ltNodePre`** from its start share and its own pure facts (`NodeMain`'s). -/
theorem ltNodePre_of (addr : GoString) (eps : List GoString) (h : plainEndpoints eps ∧ Nonempty (WEnv GF)) :
    ltNodePreG (Gg := hG.goose_globalGS) addr eps ⊢ ∃ γ : LtNames, ltNodePre (hG := hG) γ addr eps := by
  iintro H
  iunfold ltNodePreG at H
  icases H with ⟨%Γ, %γ, %hv, #Hm, #Hi, #Ha⟩
  iexists γ
  iunfold ltNodePre
  iexists Γ
  iframe #
  ipureintro
  exact ⟨hv, h⟩

end machine

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`ltDo.law` at the fixed service** (see the file header): for every names `γ` and view `Γ`, a call to a node
serving `ltSvc (ltUpd γ Γ)`, of an input `Gen` made, lent `readTries` of the node's call units, is logically atomic on
`ltLib γ` at `ltEapp`. Not proved (the linking module's `ltDo_law_holds`, `sorry`). -/
abbrev ltDoFixed.law : Prop :=
  ∀ [π : NetProtoGS] [ρ : RemoteGS] (γ : LtNames) (Γ : DistView) (caches maxTTL : w64),
    ltDo.law (ltUpd (Gg := hG.goose_globalGS) γ Γ) (ltKeys go!"lt/" (W64 3))
      (genOk go!"lt/" (W64 3) caches maxTTL (ltWait maxTTL)) (ltLib (Gg := hG.goose_globalGS) γ) ltEapp
      (fun a => budUnits (Gg := hG.goose_globalGS) a readTries) maxTTL

end law

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [π : NetProtoGS] [ρ : RemoteGS]

/-- `n * m` units are `n` calls' worth of `m` (`remote`'s `budUnits_calls`, in a proof module). -/
theorem budUnits_calls' (a : GoString) (m : Nat) : ∀ n,
    budUnits (Gg := hG.goose_globalGS) a (n * m) ⊢
      EtcdGrove.perclient.calls (budUnits (Gg := hG.goose_globalGS) a m) n
  | 0 => by
    iintro -
    simp only [EtcdGrove.perclient.calls]
    itrivial
  | n + 1 => by
    rw [Nat.succ_mul, EtcdGrove.perclient.calls_succ]
    iintro H
    ihave ⟨Hn, Hm⟩ := budUnits_split (Gg := hG.goose_globalGS) a m (n * m) $$ H
    iframe Hm
    iapply budUnits_calls' a m n $$ Hn

end calls

end leasetiming
end EtcdGrove
end Perennial
