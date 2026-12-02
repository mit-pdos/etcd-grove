/-
`Master(d)`'s and `Replica(d, i)`'s specs (`ServerProof.lean` proves them): a defs module, so that the
machines' programs (`ProgsLinked.lean`) see them without importing the proofs. On the well-formed
deployment the proof is about (`GryffCfg`): from what the machine's boot hands its entry point
(`serverBoot`: net/http's and net/rpc's first initializations; for a replica also `gryff`'s variables
and trace prophecy), its share of the start (`serverShare`), the bounds and the main thread's token,
the master and replica `i` run; they return only on a listener error. On a malformed deployment (or
an `i` that is no replica's), from nothing, they return at once (`WellFormed`).
-/
module

public import Gryff.Proof.gryff.Shares
public import Gryff.Proof.gryff.Boot.Defs
public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr
public import Gryff.Proof.gryff.examples.gryffnet.Init

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace gryff.examples.gryffnet

open Perennial.gryff
open gryff.boot (gryffGlobals bootProph)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]
variable [gA : examples.gryffnet.Assumptions] [net.rpc.Assumptions] [net.http.Assumptions]

local notation "kpkg" => pkg_id.gryff.examples.gryffnet

/-- **`Master(d)`** on the well-formed deployment the proof is about. -/
abbrev Master.spec [Perennial.gryff.model.GrN] [GryffCfg] [RA : RpcHttpAddr GF] : Prop :=
  ∀ (γ : GryffNames GF) (v : gryff.examples.gryffnet.Deployment),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v GryffCfg.cfgD ∗
      serverBoot (GF := GF) ∗ ⌜threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64⌝ ∗
      serverShare γ 0 ∗ threadTok }}
    (App (Val (@! gryff.examples.gryffnet.Master)) (Val #v))
  {{ RET #(); True }}

/-- **`Replica(d, i)`**, replica `i < model.nR` of the well-formed deployment the proof is about. -/
abbrev Replica.spec [Perennial.gryff.model.GrN] [GryffCfg] [RA : RpcHttpAddr GF] : Prop :=
  ∀ (γ : GryffNames GF) (i : Nat) (v : gryff.examples.gryffnet.Deployment), i < model.nR →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v GryffCfg.cfgD ∗
      serverBoot (GF := GF) ∗ ⌜threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64⌝ ∗
      serverShare γ (i + 1) ∗ gryffGlobals ∗ bootProph ∗ threadTok }}
    (App (App (Val (@! gryff.examples.gryffnet.Replica)) (Val #v)) (Val #(W64 i)))
  {{ RET #(); True }}

/-- `Master(d)` on a malformed deployment `D`: it returns at once. -/
abbrev Master.specBad : Prop :=
  ∀ (v : gryff.examples.gryffnet.Deployment) (D : gryff_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v D }}
    (App (Val (@! gryff.examples.gryffnet.Master)) (Val #v))
  {{ RET #(); True }}

/-- `Replica(d, i)` on a malformed deployment `D`, or for an `i` that is no replica of it: it
returns at once. -/
abbrev Replica.specBad : Prop :=
  ∀ (v : gryff.examples.gryffnet.Deployment) (D : gryff_dist.Deployment) (i : w64),
  (¬ D.WF ∨ D.replicas.length ≤ uint.nat i) →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v D }}
    (App (App (Val (@! gryff.examples.gryffnet.Replica)) (Val #v)) (Val #i))
  {{ RET #(); True }}

end spec

end gryff.examples.gryffnet

end Perennial
