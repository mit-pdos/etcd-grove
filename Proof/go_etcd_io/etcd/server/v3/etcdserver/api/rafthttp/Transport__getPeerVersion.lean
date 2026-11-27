/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Transport__getPeerVersion.lean`,
over `sync.Map.Load`'s spec. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__getPeerVersion
public import Spec.sync.Map__Load

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.Transport.getPeerVersion.wp_proof
    (hLoad : sync.Map.Load.spec (GF := GF) (hG := hG)) :
    rafthttp.Transport.getPeerVersion.spec (GF := GF) (hG := hG) := by
  intro t id
  wp_start as #Hpv
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  iunfold peerVersionsOk at Hpv
  wp_apply hLoad _ _ go_etcd_io.etcd.client.pkg.v3.types.ID.ty id
      (by exact go.IsUnderlying.is_underlying) $$ [] as %v %ok Hv
  · iframe #
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iunfold semverPtrOk
    ileft; ipureintro; rfl
  · simp only [↓reduceIte]
    iunfold peerVerP at Hv
    icases Hv with ⟨%p, %Hvp, #Hp⟩
    subst Hvp
    wp_auto
    iapply HΦ
    iexact Hp

end proof

end EtcdGrove
end Perennial
