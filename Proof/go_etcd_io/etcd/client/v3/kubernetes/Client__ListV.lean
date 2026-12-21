/-
Lean-first (no Rocq counterpart).

The proof of `kubernetes.Client.List` over a client view (`Client.List.specV`; k8s-dist K8-61): the range
`[start, GetPrefixRangeEnd prefix)` with the options `[WithRange, WithLimit(opts.Limit), WithRev(opts.Revision)]`
(`start` the continue key or the prefix), then the range through the view's `*kv` (`ClientView.rangeLaw`);
the answer is a page (`srvRangeOk_page`); the reply's `Kvs` slice is owned (`rangeRespKvsOwn`); an error's
future-revision soundness from the law's. The prophecy (`NewProph`, then `ResolveU64` of the response's
revision) picks the read update `Q R` at the response's revision.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__ListV
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithLimit
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.GetPrefixRangeEnd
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
open go_etcd_io.etcd.server.v3.etcdserver etcd_txnlin EtcdGrove.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

theorem Client.List.wp_proofV (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_WithLimit : WithLimit.spec (GF := GF) (hG := hG))
    (wp_WithRange : WithRange.spec (GF := GF) (hG := hG))
    (wp_GetPrefixRangeEnd : GetPrefixRangeEnd.spec (GF := GF) (hG := hG)) :
    Client.List.specV (GF := GF) (hG := hG) := by
  intro _ kc W ci cd pfx opts Q0 hkf hrange hpl hcl hrev hlim hcont
  wp_start as ⟨Hlt, Hcl, #Hctx, #Hce, Hau0⟩
  wp_auto
  wp_apply (linkv.wp_NewProph_typed (τ := w64) github_com.goose_lang.primitive.wp_NewProph)
    as %pr %xs Hpr
  ispecialize Hau0 $$ %(xs.getD 0 (W64 0))
  imod Hau0 with #Hau
  generalize hQ : Q0 (xs.getD 0 (W64 0)) = Q
  (try wp_auto)
  generalize hstart : (if opts.Continue' = [] then pfx else opts.Continue') = start
  have hpst : pfx <+: start := by
    rw [← hstart]; split
    · exact List.prefix_refl _
    · rcases hcont with h | h
      · contradiction
      · exact h
  have hstl : start.length ≤ opKeyMax := by rw [← hstart]; split <;> assumption
  wp_if_destruct
  all_goals (try wp_auto)
  all_goals (
    ihave rangeStart : rangeStart_ptr ↦ start $$ [rangeStart]
    · rw [← hstart]; simp only [Hif, ↓reduceIte]; iexact rangeStart
    wp_apply wp_GetPrefixRangeEnd
    (try wp_auto)
    wp_apply wp_WithRange as %f1 #Hf1
    wp_apply wp_WithLimit as %f2 #Hf2
    wp_apply wp_WithRev as %f3 #Hf3
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    ipersist Hsl
    wp_auto
    generalize hsl : slice.mk sl _ _ = optsSl
    have hfs : ([f1, zero_val GoFunc, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2).set
        (sint.nat (W64 (0 + 1 + 1))) f3 = [f1, f2, f3] := by
      show ([f1, zero_val GoFunc, zero_val GoFunc].set 1 f2).set 2 f3 = [f1, f2, f3]; rfl
    ihave #Hopts : optsAt optsSl ([withRangeM (prefixRangeEnd pfx), withLimitM opts.Limit',
        withRevM opts.Revision'] : List (OpFull → OpFull)) $$ []
    · iunfold optsAt
      iexists _
      iframe Hsl
      isplitr
      · ipureintro; rw [hfs]; rfl
      imodintro
      iintro %i %f %g %Hf %Hg
      rw [hfs] at Hf
      rcases i with _ | _ | _ | i
      · cases Hf; cases Hg; iexact Hf1
      · cases Hf; cases Hg; iexact Hf2
      · cases Hf; cases Hg; iexact Hf3
      · simp at Hf
    ihave ⟨%api, #Hkvf, #Hkv⟩ := hkf kc.Client' $$ Hcl
    ihave #Hopts' := optsAt_res optsSl _ iprop(True) $$ Hopts
    have hel : (prefixRangeEnd pfx).length ≤ 2 ^ 27 := by
      have := prefixRangeEnd_length_le pfx
      simp only [opKeyMax] at hpl
      omega
    wp_auto
    iapply wp_fupd
    wp_apply (hrange api ci cd start optsSl
        [withRangeM (prefixRangeEnd pfx), withLimitM opts.Limit', withRevM opts.Revision']
        iprop(True) Q rfl
        (opSizeOk_opGetModel (K := 2 ^ 27) (E := 2 ^ 27) (V := 0)
          (optsKeep_cons (withRangeM_keep hel) (optsKeep_cons (withLimitM_keep _)
            (optsKeep_cons (withRevM_keep _) (optsKeep_nil _ _ _))))
          hstl (by decide))) $$ [$Hlt]
      as %resp %err ⟨Hlt, -, Hout⟩
    · iframe #
      isplitl []
      · rw [show (opGetModel start [withRangeM (prefixRangeEnd pfx), withLimitM opts.Limit',
            withRevM opts.Revision']).base.sortSet = false from rfl]
        iapply sortNamesIf_false
      ipureintro
      refine ⟨?_, rfl⟩; unfold opGetPanics opFold OpFull.newOp; simp [withRevM, withLimitM, withRangeM]
    icases Hout with (⟨%Herr, %m, %σ, Hm, #HQ, %Hσ⟩ | ⟨⟨%Herr, %Hrn⟩, #Hke, Heo⟩)
    · subst Herr
      obtain ⟨hsel, hcnt, hrevσ, hle, hb, -⟩ := Hσ
      rw [rangeWireOf_page] at hsel hcnt
      obtain ⟨hkvs, hcount⟩ :=
        srvRangeOk_page pfx start opts.Revision' opts.Limit' _ m.kvs m.more hpst hlim hsel
      iunfold rangeRespMsgO at Hm
      icases Hm with ⟨Hrecv, Hown⟩
      iunfold rangeRespRecv at Hrecv
      icases Hrecv with ⟨%Hnn, %h, #Hh, #Hhf, #Hmore, #Hcount⟩
      iunfold rangeRespKvsOwn at Hown
      icases Hown with ⟨%sl2, %ps, #Hkvf2, Hsl2, Hkvs⟩
      imod client.kvsIsK_persist ps _ $$ Hkvs with #Hkvs
      iunfold hdrFull at Hhf
      icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
        $$ [$p $Hpr] as %xs1 ⟨%Hx1, p, Hpr⟩
      (try wp_auto)
      subst Hx1; subst hQ
      isimp only [List.getD_cons_zero] at HQ
      imodintro
      iapply HΦ
      iframe Hlt
      ileft
      isplitl []
      · ipureintro; rfl
      iexists σ
      rw [← hrevσ]
      iframe HQ
      isplitl []
      · ipureintro; exact ⟨hle, hb⟩
      unfold listRespIs
      isplitl []
      · ipureintro
        simp only []
        refine ⟨hrevσ, ?_⟩
        rw [hcnt, hcount]
        simp [limN]
      iexists ps
      simp only []
      iframe Hsl2
      simp only [↓reduceIte]
      rw [← hkvs]
      iapply sepL2_of_kvsIs
      iexact Hkvs
    · cases err with
      | nil => exact absurd rfl Herr
      | ok ei => ?_
      wp_auto
      imodintro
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
      -- the future-revision error's soundness (the law's, on a live client)
      iintro %Hg Hlive
      have hsne : start ≠ [] := by
        intro h; rw [h] at hpst; exact Hg (List.prefix_nil.1 hpst)
      have hck : v3rpc.rangeCheck
          (rangeWireOf (opGetModel start [withRangeM (prefixRangeEnd pfx), withLimitM opts.Limit',
            withRevM opts.Revision'])) = none := by
        rw [rangeWireOf_page]; exact rangeCheck_page pfx start _ _ hsne
      ihave Ho := Heo $$ %hck Hlive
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
        iframe HQ
        ipureintro
        exact Hσ
      · imodintro
        iintro %Hd %Hty
        ihave Hs := Hoc $$ %Hd %Hty
        icases Hs with ⟨%R0, %σ, %crev, #HQ, %Hσ⟩
        iexists (xs.getD 0 (W64 0)), σ, crev
        iframe HQ
        ipureintro
        exact Hσ)

end proof

end kubernetes
end EtcdGrove
end Perennial
