/- Lean-first (no Rocq counterpart).

`craqnet.Node(d, i)`'s spec: chain machine `i` of the run's deployment waits for the
configuration and runs chain node `i`; it never returns. On a malformed deployment, or an index
that is no chain machine's, it returns at once (`specBad`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.KitSpecs
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployRepr

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

namespace github_com.despreston.go_craq.examples.craqnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.despreston.go_craq

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]

local notation "kpkg" => pkg_id.github_com.despreston.go_craq.examples.craqnet

/-- `Node(d, i)`: chain machine `i`, on a machine of at most `2 ^ 31` threads, its boot resources,
its node's share of the run and join ticket, and its configuration address's protocol. -/
abbrev Node.spec [craq_dist.DeployCfg] : Prop :=
  ∀ (cfg : Cfg GF) (i : Nat) (v : Deployment), threadBound GF ≤ 2 ^ 31 → cfgOf cfg →
    i < craq_dist.DeployCfg.cfgD.nn →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v craq_dist.DeployCfg.cfgD ∗
      codecFresh ∗ muxOwner [] ∗ rpcEnv ∗ defaultSrvFresh ∗ net.http.httpSrvEnv (GF := GF) ∗
      craqCtx cfg ∗
      nodeRes cfg (craq_dist.DeployCfg.cfgD.chain.getD i []) ∗
      joinTicket cfg.γ (craq_dist.DeployCfg.cfgD.chain.getD i []) ∗
      addrProto (Gg := hG.goose_globalGS)
        ((craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.conf).getD i []) confProto confProto ∗
      threadTok }}
    (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Node)) (Val #v))
      (Val #(W64 (i : Int))))
  {{ RET #(); False }}

/-- `Node(d, i)` on a malformed deployment, or with no chain machine `i`: it returns at once. -/
abbrev Node.specBad : Prop :=
  ∀ (v : Deployment) (D : craq_dist.Deployment) (i : w64), ¬ D.WF ∨ D.nn ≤ uint.nat i →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v D }}
    (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Node)) (Val #v)) (Val #i))
  {{ RET #(); True }}

end spec

end github_com.despreston.go_craq.examples.craqnet
end Perennial
