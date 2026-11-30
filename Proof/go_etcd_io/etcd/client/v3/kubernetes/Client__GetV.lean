/-
Lean-first (no Rocq counterpart).

The proof of `kubernetes.Client.Get` over a client view (`Client.Get.specV`; k8s-dist K8-60): the options
`[WithRev(0), WithLimit(1)]`, then the range through the view's `*kv` (`ClientView.rangeLaw`), and the
response's `KV` from the selection at the revision read (`srvRangeOk_getKey1`; not `nil`: `kvIs_ne_null`);
an error's future-revision soundness from the law's. The prophecy (`NewProph`, then the two `ResolveU64`s)
is of the response's revision and the key's mod revision: the read update used is `Q` at the prophesied
pair, which the resolutions show is the response's.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__GetV
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithLimit
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Proph
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_txnlin

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

theorem Client.Get.wp_proofV (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_WithLimit : WithLimit.spec (GF := GF) (hG := hG)) :
    Client.Get.specV (GF := GF) (hG := hG) := by
  intro _ kc W ci cd key opts Q0 hkf hrange hrev hk
  wp_start as ⟨Hlt, Hcl, #Hctx, #Hce, Hau0⟩
  wp_auto
  wp_apply (linkv.wp_NewProph_typed (τ := w64) github_com.goose_lang.primitive.wp_NewProph)
    as %pr %xs Hpr
  ispecialize Hau0 $$ %(xs.getD 0 (W64 0)) %(xs.getD 1 (W64 0))
  imod Hau0 with #Hau
  generalize hQ : Q0 (xs.getD 0 (W64 0)) (xs.getD 1 (W64 0)) = Q
  (try wp_auto)
  wp_apply wp_WithRev opts.Revision' as %f1 #Hf1
  wp_apply wp_WithLimit (W64 1) as %f2 #Hf2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  wp_auto
  generalize hsl : slice.mk sl _ _ = optsSl
  have hfs : [f1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2 = [f1, f2] := by
    show [f1, zero_val GoFunc].set 1 f2 = [f1, f2]; rfl
  ihave #Hopts : optsAt optsSl ([withRevM opts.Revision', withLimitM (W64 1)] : List (OpFull → OpFull))
    $$ []
  · iunfold optsAt
    iexists _
    iframe Hsl
    isplitr
    · ipureintro; rw [hfs]; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rw [hfs] at Hf
    rcases i with _ | _ | i
    · cases Hf; cases Hg; iexact Hf1
    · cases Hf; cases Hg; iexact Hf2
    · simp at Hf
  ihave ⟨%api, #Hkvf, #Hkv⟩ := hkf kc.Client' $$ Hcl
  ihave #Hopts' := optsAt_res optsSl _ iprop(True) $$ Hopts
  wp_auto
  wp_apply (hrange api ci cd key optsSl
      [withRevM opts.Revision', withLimitM (W64 1)] iprop(True) Q rfl
      (opSizeOk_opGetModel (K := 2 ^ 27) (E := 0) (V := 0)
        (optsKeep_cons (withRevM_keep _) (optsKeep_cons (withLimitM_keep _) (optsKeep_nil _ _ _)))
        hk (by decide))) $$ [$Hlt]
    as %resp %err ⟨Hlt, -, Hout⟩
  · iframe #
    isplitl []
    · rw [show (opGetModel key [withRevM opts.Revision', withLimitM (W64 1)]).base.sortSet = false
        from rfl]
      iapply sortNamesIf_false
    ipureintro
    refine ⟨?_, rfl⟩; unfold opGetPanics opFold OpFull.newOp; simp [withRevM, withLimitM]
  icases Hout with (⟨%Herr, %m, %σ, Hm, #HQ, %Hσ⟩ | ⟨⟨%Herr, %Hrn⟩, #Hke, #Heo⟩)
  · subst Herr
    obtain ⟨hsel, -, hrevσ, hle, hb, hvals⟩ := Hσ
    have hbr : (withRevM opts.Revision' (OpFull.getInit key)).base.rev = opts.Revision' := rfl
    rw [hbr] at hsel hle
    have hkvs := srvRangeOk_getKey1 key opts.Revision' _ m.kvs m.more hsel
    imod rangeRespMsgO_persist _ _ $$ Hm with #Hm
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %sl2, %ps, #Hh, #Hhf, #Hkvf2, #Hsl2, #Hkvs, #Hmore, #Hcount⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hlen, #Hall⟩
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl2
    cases hk : mvcc.findKey key (σ.at (σ.readRev opts.Revision')).kvs with
    | none =>
      rw [hk] at hkvs
      have hps : ps = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Hlen, hkvs]; rfl
      subst hps
      wp_if_destruct
      · exfalso; simp at Hsll; word
      · wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
          $$ [$p $Hpr] as %xs1 ⟨%Hx1, p, Hpr⟩
        (try wp_auto)
        wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
          $$ [$p $Hpr] as %xs2 ⟨%Hx2, p, Hpr⟩
        (try wp_auto)
        subst Hx2; subst Hx1; subst hQ
        isimp only [List.getD_cons_zero, List.getD_cons_succ] at HQ
        have e1 : modAtRev key σ opts.Revision' = W64 0 := by simp [modAtRev, hk]
        iapply HΦ
        iframe Hlt
        ileft
        isplitl []
        · ipureintro; rfl
        iexists σ
        rw [e1, ← hrevσ]
        iframe HQ
        isplitl []
        · ipureintro; exact ⟨rfl, hle, hb, hvals⟩
        rw [hk]
        simp only [kvOut]
        ipureintro; first | rfl | trivial
    | some v =>
      rw [hk] at hkvs
      obtain ⟨p0, Hp0⟩ : ∃ p0, ps[0]? = some p0 := by
        have : 0 < ps.length := by rw [Hlen, hkvs]; simp
        exact ⟨ps[0], List.getElem?_eq_getElem this⟩
      have hv0 : m.kvs[0]? = some v := by rw [hkvs]; rfl
      ihave #Hkv := Hall $$ %0 %p0 %v %Hp0 %hv0
      wp_if_destruct
      · have Hbnd0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl2.len := by
          have := Hsll.1
          constructor <;> word
        simp only [Hbnd0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index _ (sint.Z (W64 0)) _ DFrac.discard p0 Hbnd0.1 $$ [Hsl2] as -
        · iframe Hsl2; ipureintro; exact Hp0
        ihave %Hpn := kvIs_ne_null p0 v $$ Hkv
        ihave #Hkv' := Hkv
        iunfold txn.kvIs at Hkv'
        icases Hkv' with ⟨%ksl, %vsl, -, -, -, #Hmod, -, -, -, -⟩
        wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
          $$ [$p $Hpr] as %xs1 ⟨%Hx1, p, Hpr⟩
        (try wp_auto)
        wp_if_destruct
        · exact absurd rfl Hpn
        · wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
            $$ [$p $Hpr] as %xs2 ⟨%Hx2, p, Hpr⟩
          (try wp_auto)
          subst Hx2; subst Hx1; subst hQ
          isimp only [List.getD_cons_zero, List.getD_cons_succ] at HQ
          have e1 : modAtRev key σ opts.Revision' = v.modRev := by simp [modAtRev, hk]
          iapply HΦ
          iframe Hlt
          ileft
          isplitl []
          · ipureintro; rfl
          iexists σ
          rw [e1, ← hrevσ]
          iframe HQ
          isplitl []
          · ipureintro; exact ⟨rfl, hle, hb, hvals⟩
          rw [hk]
          iapply kvOut_some
          iexact Hkv
      · exfalso
        have h1 : ps.length = 1 := by rw [Hlen, hkvs]; rfl
        obtain ⟨h2, h3⟩ := Hsll
        rw [h1] at h2
        apply Hif
        word
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iunfold kvErr at Hke
    icases Hke with ⟨%Hce, #Hse, #Hcl⟩
    iframe Hse Hcl
    isplitl []
    · ipureintro; exact Herr
    isplitl []
    · ipureintro; exact Hce
    -- the future-revision error's soundness (GAP-1's hypothesis)
    iintro %Hg
    have hck : v3rpc.rangeCheck
        (rangeWireOf (opGetModel key [withRevM opts.Revision', withLimitM (W64 1)])) = none := by
      rw [rangeWireOf_getKey1]; exact rangeCheck_getKey1 key _ Hg.1
    ihave Ho := Heo $$ %(And.intro hck Hg.2)
    iunfold k8s.rangeErrSound at Ho
    iunfold k8s.rangeErrSound
    icases Ho with ⟨%dd, #Hdd, #Ho, #Hoc⟩
    iexists dd
    iframe Hdd
    subst hQ
    isplitl []
    · imodintro
      iintro %Hd %Hty
      ihave Hs := Ho $$ %Hd %Hty
      icases Hs with ⟨%R0, %σ, #HQ, %Hσ⟩
      iexists (xs.getD 0 (W64 0)), σ
      isplitl []
      · imodintro
        iexists (xs.getD 1 (W64 0))
        iexact HQ
      ipureintro
      exact Hσ
    · imodintro
      iintro %Hd %Hty
      ihave Hs := Hoc $$ %Hd %Hty
      icases Hs with ⟨%R0, %σ, %crev, #HQ, %Hσ⟩
      iexists (xs.getD 0 (W64 0)), σ, crev
      isplitl []
      · imodintro
        iexists (xs.getD 1 (W64 0))
        iexact HQ
      ipureintro
      exact Hσ

end proof

end kubernetes
end EtcdGrove
end Perennial
