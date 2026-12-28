/-
The proof of `(*ListenerOptions).IsTLS`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsTLS
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__Empty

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

theorem transport.ListenerOptions.IsTLS.wp_proof
    (hEmpty : transport.TLSInfo.Empty.spec (GF := GF) (hG := hG)) :
    transport.ListenerOptions.IsTLS.spec (GF := GF) (hG := hG) := by
  intro lo d v dt ti
  wp_start as ⟨Hlo, Hti⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hlo with ⟨Hlo, %hlo⟩
  icases typedPointsto_split _ _ _ $$ Hlo with Hlo
  simp only [TypedPointsto.typedPointstoDef]
  icases Hlo with ⟨Listener, ListenConfig, socketOpts, tlsInfo, skipTLSInfoCheck, writeTimeout, readTimeout, -⟩
  wp_auto
  iunfold transport.tlsAt at Hti
  icases Hti with (%hn | Hti)
  · rw [hn]
    simp only [decide_true]
    wp_auto
    ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
    · iapply typedPointsto_combine _ _ _ hlo
      simp only [TypedPointsto.typedPointstoDef, hn]
      iframe
    iapply HΦ
    iframe Hlo
    unfold transport.tlsAt
    ileft; ipureintro; first | exact hn | rfl
  · ihave %hnn := typedPointsto_not_null _ _ _ $$ Hti
    simp only [decide_eq_false hnn]
    wp_auto
    wp_apply hEmpty ti as %b -
    ihave Hlo : lo ↦{d} v $$ [Listener ListenConfig socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
    · iapply typedPointsto_combine _ _ _ hlo
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe Hlo
    unfold transport.tlsAt
    iright; iframe Hti

end proof

end EtcdGrove
end Perennial
