/-
`namingCollect(wch, key)`: with true, the first updates the watch channel `wch` reported since it was opened at the
state `σ₀` (`epSinceAt`: the service's endpoints then, and its events since), up to one for `key`.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals
public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev namingCollect.spec : Prop :=
  ∀ (wch : Loc) (key target : GoString) (γ : KVNames) (γn : EpChanNames) (σ₀ : KVState), epPast target σ₀ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ kvPast γ σ₀ ∗ isEpChan wch γ target γn σ₀ ∗ epConsumer γn 0 σ₀.rev }}
    (App (App (Val (@! client.namingCollect)) (Val #wch)) (Val #key))
  {{ (sl : GoSlice) (ok : Bool), RET (PairV #sl #ok); ⌜ok = true⌝ -∗ ∃ (g rest : List EpUp) (u : EpUp) (c : Nat),
      updsAt sl (g ++ [u]) ∗ ⌜u.key = key⌝ ∗ epSinceAt γ target σ₀ c (g ++ [u] ++ rest) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
