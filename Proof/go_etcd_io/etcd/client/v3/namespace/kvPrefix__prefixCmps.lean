/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__prefixCmps.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixCmps
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixInterval
public import Spec.go_etcd_io.etcd.client.v3.Cmp__Clone
public import Spec.go_etcd_io.etcd.client.v3.Cmp__KeyBytes
public import Spec.go_etcd_io.etcd.client.v3.Cmp__GetCompare
public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithKeyBytes
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__GetRangeEnd
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem kvPrefix.prefixCmps.wp_proof
    (wp_PI : kvPrefix.prefixInterval.spec (GF := GF) (hG := hG))
    (wp_Clone : Cmp.Clone.spec (GF := GF) (hG := hG))
    (wp_KeyBytes : Cmp.KeyBytes.spec (GF := GF) (hG := hG))
    (wp_GetCompare : Cmp.GetCompare.spec (GF := GF) (hG := hG))
    (wp_WithKeyBytes : Cmp.WithKeyBytes.spec (GF := GF) (hG := hG))
    (wp_GetRangeEnd : Compare.GetRangeEnd.spec (GF := GF) (hG := hG)) :
    kvPrefix.prefixCmps.spec (GF := GF) (hG := hG) := by
  intro kv q csl ms
  wp_start as ⟨#Hq, #Hcs, %Hok⟩
  iunfold cmpsAt at Hcs
  icases Hcs with ⟨%cs, #Hcsl, %Hlen, #Hcm⟩
  ihave %Hcsll := ownSlice_len _ _ _ $$ Hcsl
  wp_auto
  -- WIP (H2b hand-off): next `wp_apply wp_slice_make2 (V := go_etcd_io.etcd.client.v3.Cmp)`, then
  -- `nsWp_slice_range_ro (V := go_etcd_io.etcd.client.v3.Cmp) _ csl cs DFrac.discard _ P` with
  -- P j := ∃ x ncs, i_ptr ↦ x ∗ newCmps_ptr ↦ ns ∗ kv_ptr ↦ kv ∗ cs_ptr ↦ csl ∗ ns ↦* ncs ∗
  --   ⌜ncs.length = cs.length⌝ ∗ □ (∀ k c m, ⌜k < j⌝ -∗ ⌜ncs[k]? = some c⌝ -∗ ⌜ms[k]? = some m⌝ -∗
  --   cmpAt c (m.pfx q)).
  -- Body: elements by `ownSlice_elem_acc` (cs at discard, ns at own 1); cs[i] facts by
  -- `cmpAt_compareAt`; the clone by `compareOwnFresh_unfold`; WithKeyBytes on it; the RangeEnd store
  -- after `iStructNamed`; refreeze by `compareFrozenAt_struct` under `wp_fupd` (as Cmp.WithRange's proof);
  -- the new end is `nsEndGo q e = pfxEnd q e` (`nsEndGo_ok`, nsPfxOk), the empty end unchanged.
  sorry

end proof

end EtcdGrove
end Perennial
