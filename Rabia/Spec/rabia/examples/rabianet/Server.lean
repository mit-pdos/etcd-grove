/- Lean-first (no Rocq counterpart).

`rabianet.Server(d, i)`'s specs: on the well-formed deployment the proof is about (`RbCfg.cfgD`) and
one of its servers `i`, from server machine `i`'s share of the start (`serverShare`) and its package
state (with which it claims Rabia's `Conf`), it never returns (it runs Rabia server `i`); on a
malformed deployment or an index that is no server's, from nothing, it returns at once.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.Specs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std model Net rabia

local notation "kpkg" => pkg_id.rabia.examples.rabianet

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

section good
variable [RbCfg] [π : NetProtoGS]

/-- `Server(d, i)` on server machine `i` (`i < len(d.Servers)`) of the well-formed deployment `d`
(`RbCfg.cfgD`): it never returns. -/
abbrev Server.spec : Prop :=
  ∀ (γ : Names) (i : Nat) (σ : GMap GoString Bool) (v : rabia.examples.rabianet.Deployment),
  i < maxS →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v RbCfg.cfgD ∗ serverShare γ i ∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }}
    (App (App (Val (@! rabia.examples.rabianet.Server)) (Val #v)) (Val #(W64 i)))
  {{ RET #(); False }}

end good

/-- `Server(d, i)` on a malformed deployment `D` or an index `i` that is no server's: it returns at
once. -/
abbrev Server.specBad : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment) (i : w64),
  ¬ D.WF ∨ D.ns ≤ uint.nat i →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v D }}
    (App (App (Val (@! rabia.examples.rabianet.Server)) (Val #v)) (Val #i))
  {{ RET #(); True }}

end spec

end Perennial.rabia.examples.rabianet
