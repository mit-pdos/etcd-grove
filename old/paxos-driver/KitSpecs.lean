-- Set aside (2026-12-01, notes/paxos-plain-plan.md step A): the kit's specs of `Orch()`, `Client(c)`,
-- `Server(id)`, which no longer match the driver (the entry points take the deployment). Not built.
/-
# The paxos kit on `examples/lib/remote` (notes/dsv-paxos.md): vocabulary and specs

* **The register** `woB`: linkv's pending-writes store (`linkv.PendSpec`) of the write-once register,
  on bounded strings (`BStr`: an input is a proposal's value, `Propose`'s premise
  `len < 2^48`): a proposal of `i` at state `σ` decides `σ.getD i` and answers it. Every proposal is
  a write (one of unknown outcome is pending: it may take effect later, once, or never).
* **The far side's store** `woR Γ` (`remote.RBase`): the register's state is the paxos invariant's
  other half (`own_state Γ`), the mask of the update is `paxosEop` (the paxos invariant and the
  clients' slots), the Go values and bytes are `Codec()`'s. Its linearization point is the paxos
  client's update: `lin_opAU`.
* **The specs** of the kit's functions (`kit.go`): `Client` (client machine `c`: its paxos node and
  `remote.ServeClient`), `Orch` (`remote.Check`), `Server` (`paxos.RunServer`), and the codec, model
  and generator `Orch` and `Client` pass to remote.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Base
public import Paxos.Proof.github_com.xiang90.paxos.Deploy
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! (The client machines' addresses, `clientAddrs`, are in `Addrs.lean`.) -/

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

/-- `Orch()`: the orchestrator; it returns (porcupine accepts the history). -/
abbrev Orch.spec : Prop :=
  ∀ (Γ : Names) (γp : PendNames), receiptBound GF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗
      ([∗list] a ∈ clientAddrs, remoteAddr (Gg := hG.goose_globalGS) (woR Γ) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := BStr) ∗
      pendCtx (Gg := hG.goose_globalGS) (woR Γ) (woS0 (GF := GF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (woS0 (GF := GF)) γp (woS0 (GF := GF)).M.init ∗
      [∗list] a ∈ clientAddrs, budUnits (Gg := hG.goose_globalGS) a 3 }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Orch)) (Val #()))
  {{ RET #(); True }}

/-- `Client(c)`: client machine `c`; it never returns. -/
abbrev Client.spec : Prop :=
  ∀ (Γ : Names) (c : w64), uint.nat c < 4 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ isPaxos Γ ∗ allProtos Γ ∗ clientTok Γ c ∗
      remoteAddr (Gg := hG.goose_globalGS) (woR Γ) (clientAddrs.getD (uint.nat c) []) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := BStr) }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Client)) (Val #c))
  {{ RET #(); False }}

/-- `Server(id)`: server machine `id` (an acceptor, `id ≤ 3`, or a learner); it never returns. -/
abbrev Server.spec : Prop :=
  ∀ (Γ : Names) (id : w64), 1 ≤ uint.nat id ∧ uint.nat id ≤ 5 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ isPaxos Γ ∗ allProtos Γ ∗
      (if uint.nat id ≤ 3 then stOwn Γ id AccState.init else True) }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.Server)) (Val #id))
  {{ RET #(); False }}

end specs

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
