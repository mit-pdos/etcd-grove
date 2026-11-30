/-
The proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/compactor/WriterAt.lean`. Lean-first.

`writer`'s proof (`writer.lean`) with the shared cluster's update: each round's put fires the writer's prefix
share (`k8s_dist.putAuW`: the key is under `cwP`, which no other owner's prefix overlaps).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.WriterAt
public import Spec.strconv.Itoa
public import Perennial.Spec.context.Background
public import Proof.go_etcd_io.etcd.client.v3.ClientCallLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

theorem WriterAt.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (h_client_Put_kv : client.client_Put_kv.law (GF := GF) (hG := hG)) :
    WriterAt.spec (GF := GF) (hG := hG) := by
  intro _ cl key γk γkS γw hs hk hlen
  wp_start as ⟨Hlt, #Hko, #Hsh⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  iunfold k8s_dist.clientKvOkNR at Hko
  icases Hko with ⟨%api, #Hkvf, #Hkv⟩
  ihave #Hnil : optsAt (GF := GF) slice.nil [] $$ []
  · iunfold optsAt
    iexists ([] : List GoFunc)
    isplitl
    · iapply ownSlice_nil
    isplitl
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    simp at Hf
  wp_auto
  ihave IH : (∃ n : w64, "i" ∷ i_ptr ↦ n ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [i Hlt]
  · iexists _; iframe
  wp_for IH
  wp_if_destruct
  · wp_apply +noauto wp_Background
    (try iintro -)
    wp_take_receipt as Hr1
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny EtcdGrove.rpctypesEtcdError_asTarget _) $$ []
      as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
    (try wp_auto)
    wp_apply (wp_Itoa n) as %str %Hstr
    subst Hstr
    (try wp_auto)
    wp_apply (h_client_Put_kv cl api γk false ctx cd key (fmtInt n (W64 10)) slice.nil
        (fun _ => iprop(True))
        (opSizeOk_opPutModel (K := 2 ^ 20) (E := 0) (V := 66) (optsKeep_nil _ _ _) hlen
          (fmtInt_length_le _ _) (by decide))) $$ [$Hlt Hr1] as %resp %err ⟨Hlt, -⟩
    · iframe #
      ihave Hau := k8s_dist.putAuW γkS γk hs γw key (fmtInt n (W64 10)) hk $$ [$Hsh $Hr1]
      iunfold kvOpAu1 at Hau
      iunfold kvAu1 at Hau
      rw [show putWireOf (opPutModel key (fmtInt n (W64 10)) []) =
        client.putKeyOp key (fmtInt n (W64 10)) from rfl]
      simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
      iexact Hau
    (try wp_auto)
    wp_apply Hcancel
    (try iintro -)
    (try wp_auto)
    wp_for_post
    iframe
    iexists _; iframe
  · (try wp_auto)
    iapply HΦ
    iframe Hlt
    try itrivial

end proof

end k8s_compactor
end EtcdGrove
end Perennial
