/-
Proof of `Spec/go_etcd_io/etcd/client/v3/mirror/NewSyncer.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.mirror.NewSyncer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client mirror

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.mirror.Assumptions]

theorem NewSyncer.wp_proof : NewSyncer.spec (GF := GF) (hG := hG) := by
  intro cl p rev
  wp_start
  iapply wp_fupd
  wp_auto
  wp_alloc s as Hs
  iStructNamed Hs
  ipersist c
  ipersist «prefix'»
  wp_auto
  imodintro
  iapply HΦ
  iunfold isSyncer
  iframe #
  iframe

end proof

end EtcdGrove
end Perennial
