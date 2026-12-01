/- Lean-first (no Rocq counterpart).

`craqnet.Client(d, c)`'s spec: client machine `c` of the run's deployment never returns; on a
malformed deployment, or an index that is no client's, it returns at once (`specBad`).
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

/-- `Client(d, c)`: client machine `c` (`cfgOf`: the run's coordinator and chain are the
deployment's); it never returns. Its machine's codec registry is fresh (`codecFresh`), and its
net/rpc and net/http variables are initialized (`rpcEnv`, what `rpc.DialHTTP` reads). -/
abbrev Client.spec [RemoteGS] [craq_dist.DeployCfg] : Prop :=
  ∀ (cfg : Cfg GF) (c : Nat) (v : Deployment), cfgOf cfg → c < craq_dist.DeployCfg.cfgD.nc →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v craq_dist.DeployCfg.cfgD ∗
      craqCtx cfg ∗ codecFresh ∗ rpcEnv ∗
      addrProto (Gg := hG.goose_globalGS)
        ((craq_dist.DeployCfg.cfgD.clients.map craq_dist.ClientAddrs.conf).getD c []) confProto confProto ∗
      remoteAddr (Gg := hG.goose_globalGS) (kvR cfg.γ) (craq_dist.DeployCfg.cfgD.serveAddrs.getD c []) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := KIn) }}
    (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Client)) (Val #v))
      (Val #(W64 (c : Int))))
  {{ RET #(); False }}

/-- `Client(d, c)` on a malformed deployment, or with no client `c`: it returns at once. -/
abbrev Client.specBad : Prop :=
  ∀ (v : Deployment) (D : craq_dist.Deployment) (c : w64), ¬ D.WF ∨ D.nc ≤ uint.nat c →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v D }}
    (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Client)) (Val #v)) (Val #c))
  {{ RET #(); True }}

end spec

end github_com.despreston.go_craq.examples.craqnet
end Perennial
