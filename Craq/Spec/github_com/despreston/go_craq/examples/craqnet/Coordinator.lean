/- Lean-first (no Rocq counterpart).

`craqnet.Coordinator(d)`'s spec: the coordinator's machine of the run's deployment serves
net/rpc over HTTP at its address (Net's `http.ListenAndServe`, with the machine's thread token);
on a malformed deployment it returns at once (`specBad`).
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

/-- `Coordinator(d)`: go-craq's coordinator, on a machine of at most `2 ^ 31` threads (net/rpc's
server), its boot resources (`rpcBootRes`, with `rpcEnv` its receipt bound) and the coordinator's share of the run. -/
abbrev Coordinator.spec [craq_dist.DeployCfg] : Prop :=
  ∀ (cfg : Cfg GF) (v : Deployment), threadBound GF ≤ 2 ^ 31 → cfgOf cfg →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v craq_dist.DeployCfg.cfgD ∗
      codecFresh ∗ muxOwner [] ∗ rpcEnv ∗ defaultSrvFresh ∗ net.http.httpSrvEnv (GF := GF) ∗
      craqCtx cfg ∗ coordRes cfg ∗ threadTok }}
    (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Coordinator)) (Val #v))
  {{ RET #(); threadTok }}

/-- `Coordinator(d)` on a malformed deployment: it returns at once. -/
abbrev Coordinator.specBad : Prop :=
  ∀ (v : Deployment) (D : craq_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v D }}
    (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Coordinator)) (Val #v))
  {{ RET #(); True }}

end spec

end github_com.despreston.go_craq.examples.craqnet
end Perennial
