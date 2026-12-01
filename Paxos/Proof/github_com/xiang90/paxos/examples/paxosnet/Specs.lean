/-
# paxos's driver (`examples/paxosnet`): the specs of its functions (notes/paxos-plain-plan.md)

The codec, model and generator `Orch` and `Client` pass to remote, and the four entry points':
on the well-formed deployment the proof is about (`PxCfg.cfgD`), from the machine's share of the
start (`Orch.spec`, `Client.spec`, `Acceptor.spec`, `Learner.spec`); on a malformed deployment, or an
index that is no machine's, from nothing: they return at once (`*.specBad`).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Register
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.PxCfg
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployRepr

@[expose] public section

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

section ns
variable [github_com.xiang90.paxos.PaxosNs]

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

end ns

/-- `attempt()`: some duration. -/
abbrev attempt.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.attempt)) (Val #()))
  {{ (d : w64), RET #d; True }}

/-- `digit(n)`: one byte. -/
abbrev digit.spec : Prop :=
  ∀ n : w64,
  {{ (True : IProp GF) }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.digit)) (Val #n))
  {{ (s : GoString), RET #s; ⌜s.length = 1⌝ }}

/-- `digits(n)`: `n` in decimal, at most 20 bytes. -/
abbrev digits.spec : Prop :=
  ∀ n : w64,
  {{ (True : IProp GF) }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.digits)) (Val #n))
  {{ (s : GoString), RET #s; ⌜s.length ≤ 20⌝ }}

/-- `serveAddrs(d)`: a new slice of the clients' serve addresses. -/
abbrev serveAddrs.spec : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v D }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.serveAddrs)) (Val #v))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.serveAddrs }}

section good
variable [PxCfg]

open PxCfg

/-- `runClient(d, c)` on client machine `c` of the well-formed deployment `d`: it never returns (its
node, then `remote.ServeClient`). -/
abbrev runClient.spec : Prop :=
  ∀ (Γ : Names) (c : Nat) (v : github_com.xiang90.paxos.examples.paxosnet.Deployment),
  c < github_com.xiang90.paxos.nC →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v cfgD ∗ isPaxos Γ ∗
      allProtos Γ pxAddrs ∗ clientTok Γ (W64 c) ∗
      remoteAddr (Gg := hG.goose_globalGS) (woR Γ) (serveAddr c) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := BStr) }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.runClient)) (Val #v)) (Val #(W64 c)))
  {{ RET #(); False }}

/-- `Orch(d)` on the well-formed deployment `d` (`PxCfg.cfgD`): it returns (porcupine accepts the
history). -/
abbrev Orch.spec : Prop :=
  ∀ (Γ : Names) (γp : PendNames) (v : github_com.xiang90.paxos.examples.paxosnet.Deployment),
  receiptBound GF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v cfgD ∗
      ([∗list] a ∈ cfgD.serveAddrs, remoteAddr (Gg := hG.goose_globalGS) (woR Γ) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := BStr) ∗
      pendCtx (Gg := hG.goose_globalGS) (woR Γ) (woS0 (GF := GF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (woS0 (GF := GF)) γp (woS0 (GF := GF)).M.init ∗
      [∗list] a ∈ cfgD.serveAddrs, budUnits (Gg := hG.goose_globalGS) a 3 }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Orch)) (Val #v))
  {{ RET #(); True }}

/-- `Client(d, c)` on client machine `c` (`c < len(d.Clients)`) of the well-formed deployment `d`: it
never returns. -/
abbrev Client.spec : Prop :=
  ∀ (Γ : Names) (c : Nat) (v : github_com.xiang90.paxos.examples.paxosnet.Deployment),
  c < github_com.xiang90.paxos.nC →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v cfgD ∗ isPaxos Γ ∗
      allProtos Γ pxAddrs ∗ clientTok Γ (W64 c) ∗
      remoteAddr (Gg := hG.goose_globalGS) (woR Γ) (serveAddr c) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := BStr) }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Client)) (Val #v)) (Val #(W64 c)))
  {{ RET #(); False }}

/-- `Acceptor(d, i)` on acceptor machine `i` (`i < len(d.Acceptors)`) of the well-formed deployment
`d`, holding paxos acceptor `i + 1`'s initial state: it never returns. -/
abbrev Acceptor.spec : Prop :=
  ∀ (Γ : Names) (i : Nat) (v : github_com.xiang90.paxos.examples.paxosnet.Deployment),
  i < github_com.xiang90.paxos.nA →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v cfgD ∗ isPaxos Γ ∗
      allProtos Γ pxAddrs ∗ stOwn Γ (W64 ((i + 1 : Nat) : Int)) AccState.init }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Acceptor)) (Val #v)) (Val #(W64 i)))
  {{ RET #(); False }}

/-- `Learner(d, j)` on learner machine `j` (`j < len(d.Learners)`) of the well-formed deployment `d`:
it never returns. -/
abbrev Learner.spec : Prop :=
  ∀ (Γ : Names) (j : Nat) (v : github_com.xiang90.paxos.examples.paxosnet.Deployment),
  j < github_com.xiang90.paxos.nL →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v cfgD ∗ isPaxos Γ ∗
      allProtos Γ pxAddrs }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Learner)) (Val #v)) (Val #(W64 j)))
  {{ RET #(); False }}

end good

/-- `Orch(d)` on a malformed deployment `D`: it returns at once. -/
abbrev Orch.specBad : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v D }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Orch)) (Val #v))
  {{ RET #(); True }}

/-- `Client(d, c)` on a malformed deployment `D` or an index `c` that is no client's: it returns at
once. -/
abbrev Client.specBad : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment) (c : w64),
  ¬ D.WF ∨ D.nc ≤ uint.nat c →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v D }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Client)) (Val #v)) (Val #c))
  {{ RET #(); True }}

/-- `Acceptor(d, i)` on a malformed deployment `D` or an index `i` that is no acceptor's: it returns
at once. -/
abbrev Acceptor.specBad : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment) (i : w64),
  ¬ D.WF ∨ D.na ≤ uint.nat i →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v D }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Acceptor)) (Val #v)) (Val #i))
  {{ RET #(); True }}

/-- `Learner(d, j)` on a malformed deployment `D` or an index `j` that is no learner's: it returns at
once. -/
abbrev Learner.specBad : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment) (j : w64),
  ¬ D.WF ∨ D.nl ≤ uint.nat j →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ paxos_dist.deployRepr v D }}
    (App (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Learner)) (Val #v)) (Val #j))
  {{ RET #(); True }}

end specs

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
