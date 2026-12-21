/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/kvOrdering__getPrevRev.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__getPrevRev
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

theorem kvOrdering.getPrevRev.wp_proof : kvOrdering.getPrevRev.spec (GF := GF) (hG := hG) := by
  intro kv R
  wp_start as ⟨#Hlk, Htt⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold ordRevLk at Hlk
  icases Hlk with ⟨#Hguard, %γp, #Hpool⟩
  iapply fupd_wp
  imod threadPool.borrowL ordRevPoolN 0 γp (sync.ownRWMutex (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) ⊤
      (fun _ _ => CoPset.mem_full) $$ [Hpool Htt] with ⟨Hslot, Hloan⟩
  · iframe #; iframe
  imodintro
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (lc := 1) (sync.RWMutex.wp_RLock (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) $$ [$Hslot] as ⟨Hlk, HR⟩
  iunfold ordRevP at HR
  icases HR with ⟨%r, Hr, #HRr⟩
  imod (lc_fupd_elim_later (E := ⊤) (P := iprop(□ R (sint.Z r)))) $$ Hlc1 [] with #HRr'
  · inext; imodintro; iexact HRr
  try wp_auto
  iapply wp_fupd
  wp_apply (sync.RWMutex.wp_RUnlock (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) $$ [$Hlk Hr] as Hslot
  · inext; iunfold ordRevP; iexists r; iframe; iframe #
  imod threadPool.giveBackL ordRevPoolN 0 γp (sync.ownRWMutex (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" kv) (ordRevP kv R)) ⊤
      (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan Hslot] with Htt
  · iframe #; iframe
  imodintro
  try wp_auto
  iapply HΦ
  iframe Htt
  iframe #

end proof

end EtcdGrove
end Perennial
