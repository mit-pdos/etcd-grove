/-
The proof of `(*ListenerOptions).IsTimeout`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsTimeout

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

theorem transport.ListenerOptions.IsTimeout.wp_proof :
    transport.ListenerOptions.IsTimeout.spec (GF := GF) (hG := hG) := by
  intro lo d v
  wp_start as Hlo
  icases typedPointsto_not_null_dup _ _ _ $$ Hlo with ⟨Hlo, %hlo⟩
  icases typedPointsto_split _ _ _ $$ Hlo with Hlo
  simp only [TypedPointsto.typedPointstoDef]
  icases Hlo with ⟨Listener, ListenConfig, socketOpts, tlsInfo, skipTLSInfoCheck, writeTimeout, readTimeout, -⟩
  wp_auto
  by_cases h : v.readTimeout' = W64 0
  · simp only [h, decide_true, Bool.not_true]
    wp_auto
    ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
    · iapply typedPointsto_combine _ _ _ hlo
      simp only [TypedPointsto.typedPointstoDef, h]
      iframe
    iapply HΦ
    iframe Hlo
    ipureintro; simp
  · simp only [decide_eq_false h, Bool.not_false]
    wp_auto
    ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
    · iapply typedPointsto_combine _ _ _ hlo
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe Hlo
    ipureintro; simp

end proof

end EtcdGrove
end Perennial
