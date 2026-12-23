/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/revision.lean`: `cli.Get(ctx, "health", opts...)` over the client's generic `Get`
(`kv.Get.specG`) at the member's `Range` entry (`etcdRangeSpecVF`). Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.revision
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.KVMembers
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The options of `revision(cli)` and `revision(cli, WithSerializable())`. -/
private abbrev revOpts (ser : Bool) : List (OpFull → OpFull) := if ser then [withSerializableM] else []

/-- What the reply says (`revision.spec`'s postcondition, of the message). -/
private abbrev revAns (ser : Bool) (n : Nat) (Q : KVState → IProp GF) (m : RangeRespM) : IProp GF :=
  iprop(∃ σ : KVState, (⌜ser = true⌝ ∨ □ Q σ) ∗
    ⌜m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ n ≤ σ.rev + 1⌝)

/-- `Range`'s precondition at the member's floor, for `revAns`. -/
private theorem revision_pre (γk : KVNames) (fl : Nat → IProp GF) [hfl : ∀ n, Persistent (fl n)] (ser : Bool) (n : Nat)
    (Q : KVState → IProp GF) (md : GrpcMd) :
    (⌜n = 0⌝ ∨ fl n) ∗ (⌜ser = true⌝ ∨ kvReadAu γk Q) ⊢
      etcdRangeSpecVF γk fl md (rangeWireOf (opGetModel go!"health" (revOpts ser))) (revAns ser n Q)
        (fun _ => iprop(True)) := by
  iintro ⟨#Hn, #Hu⟩
  unfold etcdRangeSpecVF
  iexists n
  iframe Hn
  unfold etcdRangeSpecV
  isplitl []
  · iintro - !> %_; itrivial
  isplitl []
  · iintro !> %_ - - -; itrivial
  cases ser
  · icases Hu with (%hbad | #Hu)
    · exact absurd hbad (by decide)
    iexists Q
    isplitl []
    · unfold rangeUpdKV; iright; iframe Hu; ipureintro; rfl
    isplitl []
    · isplit <;> (iintro -; itrivial)
    iintro %m Hm %hn
    unfold rangeStOkV
    icases Hm with ⟨%σ, HQ, %hσ⟩
    iexists σ
    isplitl [HQ]
    · iright
      rw [show (rangeWireOf (opGetModel go!"health" (revOpts false))).base.serializable = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact HQ
    ipureintro
    have hf := hσ.2.2.2.2.1
    have hr := hσ.2.2.2.1
    refine ⟨hr, hf, ?_⟩
    unfold kvRevFits at hf
    rw [hr] at hn
    word
  · iexists (fun _ => iprop(True))
    isplitl []
    · unfold rangeUpdKV; ileft; ipureintro; rfl
    isplitl []
    · isplit <;> (iintro -; itrivial)
    iintro %m Hm %hn
    unfold rangeStOkV
    icases Hm with ⟨%σ, -, %hσ⟩
    iexists σ
    isplitl []
    · ileft; ipureintro; rfl
    ipureintro
    have hf := hσ.2.2.2.2.1
    have hr := hσ.2.2.2.1
    refine ⟨hr, hf, ?_⟩
    unfold kvRevFits at hf
    rw [hr] at hn
    word

theorem revision.wp_proof
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Get : kv.Get.specG (GF := GF) (hG := hG)) :
    revision.spec (GF := GF) (hG := hG) := by
  intro cl sl ser γk fl _ n Q
  wp_start as ⟨Hlt, #Hc, #Hopts, #Hn, #Hu⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold healthClient at Hc
  icases Hc with ⟨%api, %addr, #Hkvf, #Hobj, #Hreg⟩
  icases (kvObjAt_conn api addr).1 $$ Hobj with ⟨%conn, #Hobj'⟩
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  ihave #HctxO := ctxOk_outgoingC ctx cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  ihave #Hopts' := optsAt_res sl (revOpts ser) iprop(True) $$ Hopts
  have hsz : opSizeOk (opGetModel go!"health" (revOpts ser)) := by
    refine opSizeOk_opGetModel (K := 70) (E := 0) (V := 0) ?_ (by decide) (by decide)
    cases ser
    · exact optsKeep_nil _ _ _
    · exact optsKeep_cons withSerializableM_keep (optsKeep_nil _ _ _)
  have hnp : ¬ opGetPanics (revOpts ser) ∧ (opGetModel go!"health" (revOpts ser)).t = W64 1 := by
    cases ser <;> exact ⟨by unfold opGetPanics opFold OpFull.newOp; simp [revOpts, withSerializableM], rfl⟩
  have hsort : (opGetModel go!"health" (revOpts ser)).base.sortSet = false := by cases ser <;> rfl
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply (wp_Get api conn addr ctx om cd go!"health" sl (revOpts ser) iprop(True) (etcdRangeSpecVF γk fl)
      (revAns ser n Q) (fun _ => iprop(True))) $$ [Hlt] as %resp %err ⟨Hlt, -, -, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · rw [hsort]; iapply sortNamesIf_false
    isplitl []
    · ipureintro; exact hnp
    isplitl []
    · imodintro; inext
      unfold attemptPre
      iintro %md -
      iapply (revision_pre γk fl ser n Q md)
      iframe #
    ipureintro; exact hsz
  imod (rangeCallOut_persist _ resp err) $$ Hout with Hout
  (try wp_auto)
  wp_apply Hcancel
  iunfold rangeCallOutP at Hout
  icases Hout with (⟨%Herr, %m, #Hm, HQ⟩ | ⟨%Herr, -⟩)
  rotate_left
  · obtain ⟨Herr, -⟩ := Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt
    iintro %h; exact absurd h (by decide)
  subst Herr
  iunfold rangeRespMsg at Hm
  icases Hm with ⟨%Hnn, %h, %ksl, %ps, #Hh, #Hhf, -⟩
  iunfold hdrFull at Hhf
  icases Hhf with ⟨%Hhn, -, -, #Hrev, -, -⟩
  (try wp_auto)
  iapply HΦ; iframe Hlt
  iintro -
  iexact HQ

end

end etcd_dist_client
end EtcdGrove
end Perennial
