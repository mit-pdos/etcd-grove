/-
**What a joined cluster's text says when the registrations are the members' own** (`joined_members`): the returned
`--initial-cluster` is the members' `name=url` texts in some order (that of the registrations), and `types.NewURLsMap` of it
gives the map of the whole cluster (`types.NewURLsMap.wp_perm`). A member is `(id, name, url)`. Lean-first (discovery,
2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery client
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **Every registration of the cluster `tok` in `σ` is a member's own**: of some `(id, name, url)` of `ds`, at that id's key, with
the text `name=url`. -/
def OwnRegs (tok : GoString) (ds : List (w64 × GoString × GoString)) (σ : KVState) : Prop :=
  ∀ m, Reg tok σ σ.rev m → ∃ d ∈ ds, m.peerRegKey' = memberKey tok (types.idStr d.1) ∧
    m.peerURLsMap' = types.clusterStr [(d.2.1, d.2.2)]

/-- The first `ds.length` registrations are the members, in some order. -/
theorem ownRegs_perm {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ)
    {ds : List (w64 × GoString × GoString)} (ho : OwnRegs tok ds σ) (hn : sint.nat size = ds.length) {c : Nat}
    (hc : c ≤ σ.rev) {ms : List memberInfo} (hm : IsRegs tok σ c ms) (hl : sint.nat size ≤ ms.length) :
    ∃ ds' : List (w64 × GoString × GoString), ds'.Perm ds ∧
      (ms.take (sint.nat size)).map (·.peerURLsMap') = ds'.map (fun d => types.clusterStr [(d.2.1, d.2.2)]) := by
  sorry

theorem urlsAt_perm {es es' : List (GoString × GoString)} (hp : es.Perm es') (hnd : (es'.map (·.1)).Nodup)
    (n : GoString) : types.urlsAt es n = types.urlsAt es' n := by
  sorry

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **In every state the KV has been in, the registrations are the members' own** (persistent). -/
def discMembers (γ : KVNames) (tok : GoString) (ds : List (w64 × GoString × GoString)) : IProp GF :=
  iprop(□ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ ⌜OwnRegs tok ds σ⌝)

instance discMembers_persistent (γ : KVNames) (tok : GoString) (ds : List (w64 × GoString × GoString)) :
    Persistent (discMembers (GF := GF) γ tok ds) := by
  unfold discMembers; infer_instance

/-- **The text a successful `JoinCluster` returned is the members' `name=url` texts, in some order**, for the cluster of
the members `ds`. (The members' ids need not be assumed distinct: `size` registrations have as many keys.) -/
theorem joined_members (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString)
    (ds : List (w64 × GoString × GoString)) (hn : sint.nat size = ds.length) :
    joined (GF := GF) γ tok size key config s ∗ discMembers γ tok ds ⊢
      |={⊤}=> ⌜∃ es : List (GoString × GoString), es.Perm (ds.map (·.2)) ∧ s = types.clusterStr es ∧
        (types.clusterStr es).length < 2 ^ 63⌝ := by
  sorry

/-- **`types.NewURLsMap` of the entries `es'` in any order `es`**, their names distinct: `types.NewURLsMap.spec`'s result
for `es'` itself. -/
theorem types.NewURLsMap.wp_perm (wp : types.NewURLsMap.spec (GF := GF) (hG := hG))
    (es es' : List (GoString × GoString)) (hp : es.Perm es') (hnd : (es'.map (·.1)).Nodup)
    (hok : ∀ e ∈ es', W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) (hl : (types.clusterStr es).length < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap)) (Val #(types.clusterStr es)))
    {{ (mp : Loc) (M : GMap GoString GoSlice), RET (PairV #mp #GoInterface.nil);
        mp ↦$ M ∗
        ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗
          ⌜us.length = (types.urlsAt es' n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es' n, types.parsedPeerURL s u⌝) ∗
        ⌜∀ n, (M.lookup n).isSome ↔ n ∈ es'.map (·.1)⌝ }} := by
  sorry

end defs

end v3discovery
end EtcdGrove
end Perennial
