/-
The servers' helpers (`epaxosnet.go`; until 2026-12-01 the kit's `serve`, whose two branches are now
`Master(d)` and `Replica(d, i)`, `ServerProof.lean`): the specs of `digit(n)` and `nodeConfig(id,
port)` (alias `"n"` and the digit, `Port' = port`, no leader, a fresh zero `ProxyInfo`), and the facts
of replica node `k`'s net/rpc address `rpcAddrOf k` (valid: an exact listener).

`epaxos.New`'s spec as `Replica` calls it is `epaxos/New.lean`'s `EpaxosNewSpecEp`.
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ServerDefs
public import Net.Spec.net.Listen
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.New

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net
open github_com.imdea_software.swiftpaxos_epaxos.netrpcw

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open github_com.imdea_software.swiftpaxos_epaxos

/-! ## Replica node `k`'s net/rpc address -/

section addrs
variable [EpCfg]

/-- A replica's rpc address is no wildcard: the listener at it takes only it. -/
theorem lisAccepts_rpcAddrOf {k : Nat} (hk : k ∈ replicaNodes) (a : GoString) :
    lisAccepts (rpcAddrOf k) a ↔ a = rpcAddrOf k := by
  rw [lisAccepts_addrOk (rpcAddrOf_ok hk)]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem rpcAddrOf_listenOk {k : Nat} (hk : k ∈ replicaNodes) : listenOk (rpcAddrOf k) = true := by
  simp [listenOk, rpcAddrOf_ok hk]

end addrs

/-! ## Specs -/

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [log.Assumptions] [net.http.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

local notation "kpkg" => pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

/-- `digit(n)`: the one-byte string of `'0' + n mod 10`. -/
abbrev digit.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! examples.epaxosnet.digit)) (Val #n))
  {{ RET #([W8 (uint.Z (W64 48 + n % W64 10))] : GoString); True }}

/-- `nodeConfig(id, port)`: a fresh configuration with protocol `"epaxos"`, alias `"n<digit>"`,
the port, no leader and a fresh zero `ProxyInfo`. -/
abbrev nodeConfig.spec : Prop :=
  ∀ (id port : w64),
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (App (Val (@! examples.epaxosnet.nodeConfig)) (Val #id)) (Val #port))
  {{ (cfg : Loc), RET #cfg; ∃ c : config.Config, cfg ↦ c ∗
      c.Proxy' ↦ (zeroValDef : config.ProxyInfo) ∗
      ⌜c.Protocol' = go!"epaxos" ∧ c.Alias' = go!"n" ++ [W8 (uint.Z (W64 48 + id % W64 10))] ∧
        c.Port' = port ∧ c.Leader' = null⌝ }}

end specs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
