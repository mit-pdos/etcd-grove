/-
# gryff's driver's specs (`gryffnet.go`; notes/gryff-plain-plan.md; until 2026-12-01 the kit's)

* `Codec()` meets `codecOk (casR γ)` (`Codec.spec`); `Gen(c, j)` returns an `In` (`Gen.spec`).
* `Orch(d)`: remote's `Check` of the clients' operations against the register's porcupine model
  `casS` (`Orch.spec`, on the deployment the proof is about, `GryffCfg`; it returns: porcupine accepts
  the history); on a malformed deployment it returns at once (`Orch.specBad`).
* `op(sys, x)` (`op.spec`): client `c`'s operation under its lock, given remote's update of the
  input (`slotUpd (casR γ.proto)`: a write's one-shot `lin`, a read's `□ lin`), answers an
  output with `Φ` of it, or the unknown output `Out{Unknown: true}`; `Op` is it under `Sys.mu`.
* `Client(d, c)` (`Client.spec`): client machine `c`'s `*Sys`, made once from its start resources
  (`clientStartRes γ c`), served by remote's `ServeClient` with the persistent token `sysTok`; it
  never returns. On a malformed deployment or a `c` that is no client's, it returns at once
  (`Client.specBad`).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.Store
public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr
public import Gryff.Proof.gryff.Client.Defs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace gryff.examples.gryffnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

instance In.countable [GooseExts] : Pos.Countable In :=
  .ofInjective (fun x => Pos.Countable.encode (x.Op', x.A', x.B'))
    (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; have h := Pos.encode_inj h; simp_all)

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : gryff.examples.gryffnet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS] [AllG GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

local notation "kpkg" => pkg_id.gryff.examples.gryffnet

/-- `Codec()`: the register's codec. -/
abbrev Codec.spec : Prop :=
  ∀ γ : ProtoNames,
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! gryff.examples.gryffnet.Codec)) (Val #()))
  {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd;
      codecOk (casR (GF := GF) γ) cd }}

/-- `Gen(c, j)`: an input. -/
abbrev Gen.spec : Prop :=
  ∀ c j : w64,
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (App (Val (@! gryff.examples.gryffnet.Gen)) (Val #c)) (Val #j))
  {{ (x : In), RET #x; True }}

/-- `Orch(d)` on the well-formed deployment the proof is about (`GryffCfg.cfgD`): it returns
(porcupine accepts the history). -/
abbrev Orch.spec [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg] : Prop :=
  ∀ (γ : ProtoNames) (γp : PendNames) (v : gryff.examples.gryffnet.Deployment),
  receiptBound GF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v GryffCfg.cfgD ∗
      ([∗list] a ∈ clientAddrs, remoteAddr (Gg := hG.goose_globalGS) (casR γ) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := In) ∗
      pendCtx (Gg := hG.goose_globalGS) (casR γ) (casS0 (GF := GF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (casS0 (GF := GF)) γp (casS0 (GF := GF)).M.init ∗
      [∗list] a ∈ clientAddrs, budUnits (Gg := hG.goose_globalGS) a 12 }}
    (App (Val (@! gryff.examples.gryffnet.Orch)) (Val #v))
  {{ RET #(); True }}

/-- `op(sys, x)`: client `c`'s operation under its lock (see the file header). -/
abbrev op.spec [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg] : Prop :=
  ∀ (γ : GryffNames GF) (c : Nat) (sp mu cl : Loc) (i : In) (Φ : w64 → IProp GF), c < nClients →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ □ protoInvs γ ∗ replicaLises γ ∗
      sysFixed c sp mu cl ∗ sysSt γ c sp cl ∗
      slotUpd (Gg := hG.goose_globalGS) (casR γ.proto) i Φ }}
    (App (App (Val (@! gryff.examples.gryffnet.op)) (Val #sp)) (Val #i))
  {{ (v : GoInterface), RET #v; sysSt γ c sp cl ∗
      ((∃ o, ⌜v = outV ⟨false, o⟩⌝ ∗ Φ o) ∨ ⌜v = outV ⟨true, W64 0⟩⌝) }}

/-- `Client(d, c)`: client machine `c` of the deployment the proof is about; it never returns. -/
abbrev Client.spec [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg] : Prop :=
  ∀ (γ : GryffNames GF) (c : Nat) (v : gryff.examples.gryffnet.Deployment), c < nClients →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v GryffCfg.cfgD ∗
      □ protoInvs γ ∗ replicaLises γ ∗ clientStartRes γ c ∗
      remoteAddr (Gg := hG.goose_globalGS) (casR γ.proto) (clientAddrs.getD c []) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := In) }}
    (App (App (Val (@! gryff.examples.gryffnet.Client)) (Val #v)) (Val #(W64 c)))
  {{ RET #(); False }}

end specs

section specsBad
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : gryff.examples.gryffnet.Assumptions]

local notation "kpkg" => pkg_id.gryff.examples.gryffnet

/-- `Orch(d)` on a malformed deployment `D`: it returns at once. -/
abbrev Orch.specBad : Prop :=
  ∀ (v : gryff.examples.gryffnet.Deployment) (D : gryff_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v D }}
    (App (Val (@! gryff.examples.gryffnet.Orch)) (Val #v))
  {{ RET #(); True }}

/-- `Client(d, c)` on a malformed deployment `D`, or for a `c` that is no client of it: it returns at
once. -/
abbrev Client.specBad : Prop :=
  ∀ (v : gryff.examples.gryffnet.Deployment) (D : gryff_dist.Deployment) (c : w64),
  (¬ D.WF ∨ D.clients.length ≤ uint.nat c) →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ gryff_dist.deployRepr v D }}
    (App (App (Val (@! gryff.examples.gryffnet.Client)) (Val #v)) (Val #c))
  {{ RET #(); True }}

end specsBad

end gryff.examples.gryffnet

end Perennial
