/-
Lean-first (no Rocq counterpart).

# The traced deployment's orchestrator's vocabulary (#68 H2b, 2026-11-30)

The kit's (`hraftnet/OrchDefs.lean`) with no configure step: every server bootstraps the whole cluster,
so the first configuration is drawn once, before the start, as the whole cluster (`n0 = n`: the kit's
draw with `chosen K.γc K.D.ns`).

* `adminShare K`: what the restricted admin calls the servers' API with: the world's services and the
  server addresses, the whole cluster chosen and its protocol's servers (`srvsOf K K.D.ns`); it gives
  the kit's `adminCtx K` (`adminShare_ctx`);
* **`orchShare K γp`**: the orchestrator machine's share of the start: `adminShare K` and remote's
  (the client machines' addresses serving the far side's store, the slot map, the pending library's
  invariant and state, the client addresses' call units), as the kit's `orchShare` without the draw
  and the configuration addresses.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.OrchDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft.examples.hraftnet (HK kitSS γsOk chosen srvsOf adminCtx N0Ok regR regS HIn
  orchBud)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- **What the restricted admin calls the servers' API with** (persistent): the world's services and
the server addresses, the whole cluster as the first configuration (`n0 = n`), its protocol's servers. -/
def adminShare (K : HK GF) : IProp GF :=
  iprop(⌜kitSS K ∧ γsOk K⌝ ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    chosen K.γc K.D.ns ∗ srvsOf K K.D.ns)

instance adminShare_persistent (K : HK GF) : Persistent (adminShare K) := by
  unfold adminShare; infer_instance

/-- The admin's share is the kit's admin context (its first configuration the whole cluster). -/
theorem adminShare_ctx (K : HK GF) : adminShare K ⊢ adminCtx K := by
  unfold adminShare adminCtx
  iintro ⟨%Hss, #Hra, #Hc, #Hs⟩
  iframe Hra
  isplitr; · ipureintro; exact Hss
  iexists K.D.ns
  iframe Hc Hs
  ipureintro
  exact ⟨K.hD.ns_pos, Nat.le_refl _⟩

/-- **The orchestrator's share of the start**: the admin's (`adminShare`), and remote's: the client
machines' addresses serving the far side's store `regR K.g.st`, the slot map, the pending library's
invariant and state, the client addresses' call units. -/
def orchShare [ρ : RemoteGS] (K : HK GF) (γp : PendNames) : IProp GF :=
  iprop(adminShare K ∗
    ([∗list] a ∈ K.D.clients, remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) a) ∗
    mapCtx (Gg := hG.goose_globalGS) (I := HIn) ∗
    pendCtx (Gg := hG.goose_globalGS) (regR K.g.st) (regS (GF := GF)) γp ∗
    pendLib (Gg := hG.goose_globalGS) (regS (GF := GF)) γp (regS (GF := GF)).M.init ∗
    [∗list] a ∈ K.D.clients, budUnits (Gg := hG.goose_globalGS) a orchBud)

end defs

end github_com.hashicorp.raft.examples.antithesis
end Perennial
