/-
# paxos's driver (`examples/paxosnet`): the specs of its functions (notes/paxos-plain-plan.md)

The codec, model and generator `Orch` and `Client` pass to remote. (The entry points' specs,
over the deployment, are phase 2's B1; the kit's `Orch()`, `Client(c)`, `Server(id)` specs are set
aside in `old/paxos-driver/KitSpecs.lean`.)
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Register

@[expose] public section

variable [Perennial.github_com.xiang90.paxos.PaxosNs]

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! ## The specs -/

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.xiang90.paxos.examples.paxosnet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

local notation "kpkg" => pkg_id.github_com.xiang90.paxos.examples.paxosnet

/-- `Model()`: the register's porcupine model. -/
abbrev Model.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Model)) (Val #()))
  {{ (m : github_com.anishathalye.porcupine.Model), RET #m; isModel (woS (GF := GF)) m }}

/-- `Codec()`: the register's codec. -/
abbrev Codec.spec : Prop :=
  ∀ Γ : Names,
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Codec)) (Val #()))
  {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd; codecOk (woR (Gg := hG.goose_globalGS) Γ) cd }}

/-- `Gen`: client `c`'s input, a bounded string. -/
abbrev Gen.spec : Prop :=
  ⊢ EtcdGrove.lintest.genSpec (GF := GF)
      (functions github_com.xiang90.paxos.examples.paxosnet.Gen [])
      (fun x => iprop(∃ i : BStr, ⌜x = strV i.1⌝))

end specs

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
