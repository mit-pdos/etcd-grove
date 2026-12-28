/-
**What a member that runs etcd's own `main` starts it with** (`server.EtcdMain`, `examples/etcd/dist/server/etcdmain.go`; proposal, branch `p2-realmain`):
the arguments (`argTexts`) and what the wrapper has checked of the environment (`mainEnvOk`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainArgs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Base
public import Proof.net.http.ProxyEnv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- The arguments of the member `c` with the initial cluster `ps`, as etcd's `main` takes them. -/
def argTexts [GooseExts] (c : server.Config) (ps : List server.Peer) : List GoString :=
  go!"etcd" :: (mainArgs c ps).map fun a => flag.argText a.name a.text

/-- Without a discovery service, the command line is `argTexts`. -/
theorem argTextsD_none [GooseExts] (c : server.Config) (ps : List server.Peer) : argTextsD c ps [] = argTexts c ps := by
  unfold argTextsD argTexts clusterTexts
  rw [ite_eq_left rfl, mainArgs_eq]
  simp [settingTexts]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **No variable `ETCD_*` is set** in the process's environment: each of them reads empty. (Said as `http.noProxyEnv`.) -/
def etcdEnvClean : IProp GF :=
  iprop(⌜Fs.EnvIs (L := hG.goose_localGS) (fun e => ∀ n : GoString, go!"ETCD_" <+: n → e n = [])⌝)

/-- **`NOTIFY_SOCKET` is not set** in the process's environment (it reads empty): etcd's `main` then notifies nobody of its readiness
(`daemon.SdNotify`'s early return; `notifySocketSet`, decided 2026-12-28). -/
def notifySocketClean : IProp GF :=
  iprop(⌜Fs.EnvIs (L := hG.goose_localGS) (fun e => e go!"NOTIFY_SOCKET" = go!"")⌝)

/-- **What `EtcdMain` has checked of the environment** when it calls etcd's `main`. One conjunct for each check of the wrapper. -/
def mainEnvOk : IProp GF := iprop(http.noProxyEnv (hG := hG) ∗ etcdEnvClean (hG := hG) ∗ notifySocketClean (hG := hG))

variable [sem : go.Semantics] [main_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **etcd's `main` runs the member `c`**, from what the wrapper gives (the checked environment and the arguments) and `Q`, and never returns. What
`EtcdMain.wp_proof` takes of `etcdmain.Main`; `mainRuns_of_Main` has it from `etcdmain.Main.spec`. -/
abbrev mainRuns (Q : IProp GF) (c : server.Config) (ps : List server.Peer) : Prop :=
  ∀ (argsSl : GoSlice),
  {{ mainEnvOk (hG := hG) ∗ argsSl ↦*□ argTexts c ps ∗ Q }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl))
  {{ (v : val), RET v; False }}

end defs

end server
end etcd_dist
end EtcdGrove
end Perennial
