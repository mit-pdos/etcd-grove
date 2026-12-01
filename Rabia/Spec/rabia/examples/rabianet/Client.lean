/- Lean-first (no Rocq counterpart).

`rabianet.Client(d, c)`'s specs: on the well-formed deployment the proof is about (`RbCfg.cfgD`) and
one of its clients `c`, from client machine `c`'s share of the start (`cliCore`), its package state
(with which it claims Rabia's `Conf`), remote's protocols of its serve address and remote's map, it
never returns; on a malformed deployment or an index that is no client's, from nothing, it returns at
once.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.Specs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std model Net rabia
open github_com.mit_pdos.etcd_grove.examples.lib.remote

local notation "kpkg" => pkg_id.rabia.examples.rabianet

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

section good
variable [RbCfg] [π : NetProtoGS] [ρ : RemoteGS]

/-- `Client(d, c)` on client machine `c` (`c < len(d.Clients)`) of the well-formed deployment `d`
(`RbCfg.cfgD`), whose serve address has remote's call budget of 24 (the orchestrator's 8 operations
of up to 3 attempts; it bounds the sequence numbers the client uses): it never returns. -/
abbrev Client.spec : Prop :=
  ∀ (γ : Names) (c : Nat) (σ : GMap GoString Bool) (v : rabia.examples.rabianet.Deployment),
  c < nC → ρ.bud (cliAddr c) = some 24 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v RbCfg.cfgD ∗ cliCore γ c ∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ ∗
      remoteAddr (Gg := hG.goose_globalGS) (kvR γ) (cliAddr c) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := KIn) }}
    (App (App (Val (@! rabia.examples.rabianet.Client)) (Val #v)) (Val #(W64 c)))
  {{ RET #(); False }}

end good

/-- `Client(d, c)` on a malformed deployment `D` or an index `c` that is no client's: it returns at
once. -/
abbrev Client.specBad : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment) (c : w64),
  ¬ D.WF ∨ D.nc ≤ uint.nat c →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v D }}
    (App (App (Val (@! rabia.examples.rabianet.Client)) (Val #v)) (Val #c))
  {{ RET #(); True }}

end spec

end Perennial.rabia.examples.rabianet
