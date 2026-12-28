/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/tlsutil/GetTLSVersion.lean`: the switch; the error is `fmt.Errorf`'s.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.tlsutil.GetTLSVersion
public import Proof.fmt.ErrorfBasic

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.tlsutil.Assumptions]

theorem tlsutil.GetTLSVersion.wp_proof (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) :
    tlsutil.GetTLSVersion.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro; exact ⟨rfl, rfl⟩
  wp_if_destruct
  · iapply HΦ; ipureintro; exact ⟨rfl, rfl⟩
  wp_if_destruct
  · iapply HΦ; ipureintro; exact ⟨rfl, rfl⟩
  wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #v]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply fmt.wp_Errorf_basic hErrorf _ _ _ (by rfl) (List.forall_mem_singleton.2 (fmt.basicArg_string (hG := hG) v))
    $$ [Hsl] as %e -
  · iframe #; iframe
  iapply HΦ
  ipureintro
  rw [show tlsutil.versionOf v = none by simp_all [tlsutil.versionOf]]
  exact fun h => by cases h

end proof

end EtcdGrove
end Perennial
