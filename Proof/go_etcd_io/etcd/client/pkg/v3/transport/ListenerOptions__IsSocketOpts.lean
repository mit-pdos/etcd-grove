/-
The proof of `(*ListenerOptions).IsSocketOpts`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsSocketOpts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.ListenerOptions.IsSocketOpts.wp_proof :
    transport.ListenerOptions.IsSocketOpts.spec (GF := GF) (hG := hG) := by
  intro lo d v ds so
  wp_start as ⟨Hlo, Hso⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hlo with ⟨Hlo, %hlo⟩
  icases typedPointsto_split _ _ _ $$ Hlo with Hlo
  simp only [TypedPointsto.typedPointstoDef]
  icases Hlo with ⟨Listener, ListenConfig, socketOpts, tlsInfo, skipTLSInfoCheck, writeTimeout, readTimeout, -⟩
  wp_auto
  iunfold transport.soptsAt at Hso
  icases Hso with (%hn | Hso)
  · rw [hn]
    simp only [decide_true]
    wp_auto
    ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
    · iapply typedPointsto_combine _ _ _ hlo
      simp only [TypedPointsto.typedPointstoDef, hn]
      iframe
    iapply HΦ
    iframe Hlo
    unfold transport.soptsAt
    isplit
    · ileft; ipureintro; first | exact hn | rfl
    · ipureintro; intro _ _; rfl
  · ihave %hnn := typedPointsto_not_null _ _ _ $$ Hso
    simp only [decide_eq_false hnn]
    icases typedPointsto_split _ _ _ $$ Hso with Hso
    simp only [TypedPointsto.typedPointstoDef]
    icases Hso with ⟨ReusePort, ReuseAddress, -⟩
    wp_auto
    cases hrp : so.ReusePort'
    · wp_auto
      ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
      · iapply typedPointsto_combine _ _ _ hlo
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iapply HΦ
      iframe Hlo
      unfold transport.soptsAt
      isplitl
      · iright
        iapply typedPointsto_combine _ _ _ hnn
        simp only [TypedPointsto.typedPointstoDef, hrp]
        iframe
      · ipureintro; intro _ h; exact h
    · wp_auto
      ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
      · iapply typedPointsto_combine _ _ _ hlo
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iapply HΦ
      iframe Hlo
      unfold transport.soptsAt
      isplitl
      · iright
        iapply typedPointsto_combine _ _ _ hnn
        simp only [TypedPointsto.typedPointstoDef, hrp]
        iframe
      · ipureintro; intro h; cases h

end proof

end EtcdGrove
end Perennial
