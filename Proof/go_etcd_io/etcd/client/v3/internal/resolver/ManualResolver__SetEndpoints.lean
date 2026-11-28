/-
Proof of `Spec/go_etcd_io/etcd/client/v3/internal/resolver/ManualResolver__SetEndpoints.lean`,
over the translated code (prove-grpc3, 2026-11-21; until then a trust-boundary axiom, item 5, client
construction). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.ManualResolver__SetEndpoints
public import Perennial.Proof.sync.Results
public import Perennial.Proof.internal.sync.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.resolver.Assumptions]
variable [manual_sem : google_golang_org.grpc.resolver.manual.Assumptions]

/-- (prove-grpc3, 2026-11-21: until then a trust-boundary axiom) `SetEndpoints(eps, generation)`
(etcd-io/etcd#22328, pr-nocrash/etcd-22328: under `r.mu`, a new generation clears the leader hint;
`r.endpoints = append([]string(nil), eps...)`, `r.endpointGeneration = generation`) then calls
`updateState`, which, under `r.publishMu`, pushes no state: `getCC` calls the manual resolver's `CC()`,
which panics on a resolver not built (`mr.cc` is `nil`: half of it is `etcdResolverOwn`'s, the other
half the lock invariant's), after its deferred `Unlock`, and `getCC`'s deferred `recover()` makes it
return `nil`. -/
theorem resolver.ManualResolver.SetEndpoints.wp_proof :
    resolver.ManualResolver.SetEndpoints.spec (GF := GF) (hG := hG) := by
  intro r eps0 sl eps gen
  wp_start as ⟨Hown, #Hsl⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold etcdResolverOwn at Hown
  icases Hown with ⟨%mr, %sl0, %g, %ld, %hid, %Hrnn, HR, Hend, -, Hsc, Hgen, Hbn, Hld, Hhid, #Hguard,
    #Hpmu, #Hmu, Hcc⟩
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard _ (fun _ => iprop(True)) $$ [$Hsync $Hguard] as ⟨Hwl, -⟩
  (try wp_auto)
  -- a new generation clears the leader hint
  wp_join iprop(∃ (ld' : GoString) (hid' : w64), r_ptr ↦ r ∗
      r.[go_etcd_io.etcd.client.v3.internal.resolver.ManualResolver, go!"leader"] ↦ ld' ∗
      r.[go_etcd_io.etcd.client.v3.internal.resolver.ManualResolver, go!"leaderHintID"] ↦ hid')
    at next with [Hld Hhid r] as ⟨%ld', %hid', r, Hld, Hhid⟩
  · wp_if_destruct <;> ((try wp_auto); wp_join_done)
  ihave Hnil := ownSlice_nil (V := GoString) (GF := GF) DFrac.discard
  ihave Hncap := ownSliceCap_nil (V := GoString) (GF := GF)
  wp_apply (wp_slice_append_persistent (V := GoString) slice.nil [] sl eps DFrac.discard)
    $$ [$Hnil $Hncap $Hsl] as %sl' ⟨#Hsl', -, -⟩
  rw [List.nil_append]
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Unlock_guard _ (fun _ => iprop(True)) $$ [$Hsync $Hwl]
  (try wp_auto)
  wp_method_call
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock _ _ $$ [$Hpmu] as ⟨Hplocked, -⟩
  (try wp_auto)
  wp_func_call
  (try wp_auto)
  wp_apply wp_with_defer_recover as %defer1 %pnc defer1 pnc
  wp_method_call
  (try wp_auto)
  try dsimp only
  wp_method_call
  (try wp_auto)
  wp_method_call
  (try wp_auto)
  wp_apply wp_with_defer as %defer2 defer2
  wp_apply sync.Mutex.wp_Lock _ _ $$ [$Hmu] as ⟨Hlocked, HRi⟩
  iunfold manualResolverLockInv at HRi
  icases HRi with ⟨%cc0, %ls, Hcc', Hls⟩
  icombine Hcc Hcc' gives %Hcceq
  subst Hcceq
  wp_apply wp_panic
  wp_apply sync.Mutex.wp_Unlock _ _ $$ [Hlocked Hcc' Hls]
  · iframe Hmu Hlocked
    iunfold manualResolverLockInv
    iexists _, _
    iframe
  wp_apply wp_recoverPanic $$ [$pnc] as pnc
  (try wp_auto)
  -- `updateState`'s deferred `publishMu.Unlock()`, which `wp_auto` stepped into: its `mu`'s
  ihave #Hisync : isPkgInit (PROP := IProp GF) pkg_id.internal.sync $$ []
  · iPkgInit
  ihave #Hpl := isMutex_unsealed _ _ $$ Hpmu
  ihave Hpown := ownMutex_unsealed _ $$ Hplocked
  iunfold sync.isMutexDef at Hpl
  iunfold sync.ownMutexDef at Hpown
  wp_apply internal.sync.Mutex.wp_Unlock _ iprop(True) $$ [$Hisync $Hpl $Hpown]
  (try wp_auto)
  iapply HΦ
  iunfold etcdResolverOwn
  iexists mr, sl', _, _, _
  iframe HR Hend Hsc Hsl' Hmu Hpmu Hguard Hcc Hgen Hbn Hld Hhid
  ipureintro; exact Hrnn

end proof

end EtcdGrove
end Perennial
