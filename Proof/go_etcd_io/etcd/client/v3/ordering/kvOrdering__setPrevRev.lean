/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/kvOrdering__setPrevRev.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__setPrevRev
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client ordering

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem kvOrdering.setPrevRev.wp_proof : kvOrdering.setPrevRev.spec (GF := GF) (hG := hG) := by
  intro kv R cur
  wp_start as ⟨#Hlk, #HRc⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold ordRevLk at Hlk
  icases Hlk with ⟨#Hguard, -⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (sync.RWMutex.wp_Lock_guard (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) $$ [$Hguard] as ⟨Hlk, HR⟩
  iunfold ordRevP at HR
  icases HR with ⟨%r, Hr, HRr⟩
  try wp_auto
  wp_if_destruct
  · try wp_auto
    wp_apply (sync.RWMutex.wp_Unlock_guard (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) $$ [$Hlk Hr]
    · inext; iunfold ordRevP; iexists cur; iframe; iframe #
    try wp_auto
    iapply HΦ
    itrivial
  · try wp_auto
    wp_apply (sync.RWMutex.wp_Unlock_guard (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) $$ [$Hlk Hr HRr]
    · inext; iunfold ordRevP; iexists r; iframe
    try wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
