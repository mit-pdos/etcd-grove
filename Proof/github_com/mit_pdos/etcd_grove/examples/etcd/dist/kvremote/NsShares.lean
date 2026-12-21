/- Lean-first (no Rocq counterpart).

# The kv workload's shares under the namespace (etcd-grove#100, 2026-12-19)

The far side's state of the kv workload with the wrapper is `kvSysNs Γ.kv γr gstOfNs`: the cluster's KV state,
every key under `ns/`, abstracted by `gstOfNs` (the Go model's store of the view under `ns/`, `viewSt`), its
revision counted at `γr` (#101 item 8).

- `kvOrchPreNs eps ns ops` (the orchestrator's share at the members' client endpoints `eps`): the cluster's view
  `Γ` (auth off), every endpoint a member of it, and `Orch`'s precondition at that store (`kvOrchPreS`).
- `kvNodePreNs G c addr eps` (client machine `c`'s, `NodeNS`'s): `kvNodePreT`'s at that store.
- `kvNodePreNsL`: with the level token and the thread bound (`kvNodePreLT`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsView
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Orch
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Net
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open Classical

section pure
variable [GooseExts]

/-- **The kv workload's abstraction of the cluster's KV state** through the wrapper: the Go model's store of
the view under `ns/`. -/
def gstOfNs (σ : KVState) : GSt := gstOf (viewSt nsPfx σ)

end pure

section share
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **The orchestrator's share under the namespace** (see the file header). -/
def kvOrchPreNs (eps ns : List GoString) (ops : w64) : IProp GF :=
  iprop(∃ (Γ : DistView) (γr : GName), ⌜Γ.auth = false⌝ ∗ membersAt (Gg := Gg) eps Γ ∗
    kvOrchPreS (Gg := Gg) (kvSysNs (Gg := Gg) Γ.kv γr gstOfNs) ns ops)

/-- **A client machine's share under the namespace** (see the file header). -/
def kvNodePreNs (G : InM → Prop) (_c : w64) (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γr : GName),
    ⌜Γ.auth = false ∧ plainEndpoints eps ∧
      errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty ∧
      Nonempty (client.WEnv GF)⌝ ∗
    membersAt (Gg := Gg) eps Γ ∗
    remoteAddr (Gg := Gg) (kvRG (GF := GF) G (kvSysNs (Gg := Gg) Γ.kv γr gstOfNs) kvEop) addr)

end share

section machine
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **What `NodeNS` needs**: the level token, the thread bound and its share. -/
def kvNodePreNsL (G : InM → Prop) (c : w64) (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(levelTok 0 ∗ ⌜threadBound GF ≤ 2 ^ 30⌝ ∗ kvNodePreNs (Gg := hG.goose_globalGS) G c addr eps)

end machine

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
