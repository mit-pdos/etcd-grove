/-
Register the endpoints used by the peer prober. A duplicate id leaves the
existing status in place. The caller looks up the live status separately.
-/
module

public import Spec.github_com.xiang90.probing.Status
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

local notation "pr" => github_com.xiang90.probing.prober

/-- The peer monitor calls AddHTTP with a four-second period. The new probe
can retain the entire endpoint slice for the lifetime of the target. -/
abbrev probing.prober.AddHTTP.spec : Prop :=
  ∀ (p : Loc) (id : GoString) (endpoints : GoSlice) (ss : List GoString) (rt : GoInterface),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗
     structFieldRef pr go!"tr" p ↦□ rt ∗ probing.rtProbeOk rt ∗
     (∃ γ, sync.isMutex γ (structFieldRef pr go!"mu" p) (probing.targets p)) ∗
     endpoints ↦* (ss.map fun x => x ++ go!"/raft/probing") }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.xiang90.probing.prober.ty @!! go!"AddHTTP"))
      (Val #id)) (Val #(W64 4000000000))) (Val #endpoints))
  {{ (e : GoInterface), RET #e; True }}

end spec

end EtcdGrove
end Perennial
