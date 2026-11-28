/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__SetEndpoints.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__SetEndpoints
public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.ManualResolver__SetEndpoints
public import Spec.slices.Clone
public import Spec.slices.Equal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Client.SetEndpoints.wp_proof
    (wp_Clone : slices.Clone.spec (GF := GF) (hG := hG))
    (wp_Equal : slices.Equal.spec (GF := GF) (hG := hG))
    (wp_rSetEndpoints : resolver.ManualResolver.SetEndpoints.spec (GF := GF) (hG := hG)) :
    Client.SetEndpoints.spec (GF := GF) (hG := hG) := by
  intro c mu r esl0 ceps0 eps0 g0 sl eps Himp
  wp_start as ⟨#Hmu, #Hguard, Heps, #Hesl0, Hgen, #Hlt, #Hr, Hro, #Hsl⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hres : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (wp_Clone (V := GoString) (E := go.string) sl DFrac.discard eps) $$ [$Hsl] as %sl' ⟨-, Hsl', -⟩
  imod ownSlice_persist _ _ _ $$ Hsl' with #Hsl'
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard mu (fun _ => iprop(True)) $$ [$Hsync $Hguard] as ⟨Hwl, -⟩
  (try wp_auto)
  wp_apply (wp_Equal esl0 sl' DFrac.discard DFrac.discard ceps0 eps) $$ [$Hesl0 $Hsl'] as ⟨-, -⟩
  by_cases Heq : ceps0 = eps
  · rw [decide_eq_true Heq]
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard mu (fun _ => iprop(True)) $$ [$Hsync $Hwl]
    (try wp_auto)
    iapply HΦ
    iexists esl0, g0
    obtain rfl := Heq
    obtain rfl := Himp rfl
    iframe
    iframe #
  · rw [decide_eq_false Heq]
    (try wp_auto)
    wp_apply wp_rSetEndpoints r eps0 sl' eps _ $$ [$Hres $Hro $Hsl'] as Hro
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard mu (fun _ => iprop(True)) $$ [$Hsync $Hwl]
    (try wp_auto)
    iapply HΦ
    iexists sl', _
    iframe
    iframe #

end proof

end EtcdGrove
end Perennial
