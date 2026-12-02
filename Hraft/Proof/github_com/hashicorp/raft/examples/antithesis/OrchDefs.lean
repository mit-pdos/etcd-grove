/-
Lean-first (no Rocq counterpart).

# The traced deployment's orchestrator's vocabulary (#68 H2b, 2026-11-30)

The kit's (`hraftnet/OrchDefs.lean`) with no configure step: every server bootstraps the whole cluster,
so the first configuration is the whole cluster (`n0 = n`: the kit's draw at `K.D.ns`), drawn once by
whichever machine first has two receipts (`DrawDefs.lean`; helper sv, 2026-11-30).

* `adminShare K`: what the restricted admin calls the servers' API with: the servers' API (`clusterAPI`, the
  `API` half of the kit's `clusterSS`) and addresses, and the machine's claim on the draw (the whole cluster
  chosen and its protocol's servers); with two credits and two receipts it gives the kit's transfer-and-
  status admin context `adminCtxT K` (`adminShare_ctx`: no `γsOk`, the run's configuration is fixed);
* **`orchShare K γp`**: the orchestrator machine's share of the start: `adminShare K` and remote's
  (the client machines' addresses serving the far side's store, the slot map, the pending library's
  invariant and state, the client addresses' call units), as the kit's `orchShare` without the
  configuration addresses.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.OrchDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.DrawDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft.examples.hraftnet (HCluster clusterAPI chosen srvsOf adminCtxT N0Ok regR regS HIn
  orchBud)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- **What the restricted admin calls the servers' API with**: the servers' API (`clusterAPI`) and addresses,
and the machine's claim on the draw (`drawClaim`, `DrawDefs.lean`: the start has no receipt, so the draw is
made by whichever machine first has two): the whole cluster as the first configuration (`n0 = n`), its
protocol's servers. -/
def adminShare (K : HCluster GF) : IProp GF :=
  iprop(⌜clusterAPI K⌝ ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    drawClaim iprop(chosen K.γc K.D.ns ∗ srvsOf K K.D.ns))

/-- With two credits and two receipts, the admin's share is a transfer-and-status admin's context (its
first configuration the whole cluster). -/
theorem adminShare_ctx (K : HCluster GF) :
    £ 1 ∗ £ 1 ∗ ⧗ 2 ∗ adminShare K ⊢ |={⊤}=> adminCtxT K := by
  unfold adminShare drawClaim
  iintro ⟨Hlc1, Hlc2, Hr, %Hss, #Hra, Hcl⟩
  imod Hcl $$ [Hlc1 Hlc2 Hr] with ⟨#Hc, #Hs⟩
  · iframe Hlc1 Hlc2 Hr
  imodintro
  unfold adminCtxT
  iframe Hra
  isplitr; · ipureintro; exact Hss
  iexists K.D.ns
  iframe Hc Hs
  ipureintro
  exact ⟨K.hD.ns_pos, Nat.le_refl _⟩

/-- **The orchestrator's share of the start**: the admin's (`adminShare`), and remote's: the client
machines' addresses serving the far side's store `regR K.g.st`, the slot map, the pending library's
invariant and state, the client addresses' call units. -/
def orchShare [ρ : RemoteGS] (K : HCluster GF) (γp : PendNames) : IProp GF :=
  iprop(adminShare K ∗
    ([∗list] a ∈ K.D.clients, remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) a) ∗
    mapCtx (Gg := hG.goose_globalGS) (I := HIn) ∗
    pendCtx (Gg := hG.goose_globalGS) (regR K.g.st) (regS (GF := GF)) γp ∗
    pendLib (Gg := hG.goose_globalGS) (regS (GF := GF)) γp (regS (GF := GF)).M.init ∗
    [∗list] a ∈ K.D.clients, budUnits (Gg := hG.goose_globalGS) a orchBud)

end defs

end github_com.hashicorp.raft.examples.antithesis
end Perennial
