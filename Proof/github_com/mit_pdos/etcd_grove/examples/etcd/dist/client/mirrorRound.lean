/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

The proof of `mirrorRound`: a syncer of the prefix (`NewSyncer`), its base copy (`SyncBase`, with the workload's read
update `mirReadAu0`), each page's key-values inserted in the copy (`mirIns`); without an error the copy is the prefix's
at the syncer's revision `R` (`mirrorDone_base`, `mirAt_base`); the updates from `R + 1` (`SyncUpdates`, over
`Watch_dist` with the same read update); the round's own put, whose reply's revision is `mirrorUpdates`' `upTo`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorUpdates
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorCallsDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Spec.go_etcd_io.etcd.client.v3.mirror.NewSyncer
public import Spec.go_etcd_io.etcd.client.v3.mirror.syncer__SyncBase
public import Spec.go_etcd_io.etcd.client.v3.mirror.syncer__SyncUpdates
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.RespChan
public import Spec.strconv.Itoa
public import Proof.go_etcd_io.etcd.client.v3.ServerKVGetDefs
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Perennial.Spec.context.Background
public import Perennial.Proof.context.Link
public import Perennial.Proof.context.Results
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- `SyncUpdates`' options. -/
abbrev mirWatchOpts (r : w64) : List (OpFull → OpFull) := [withPrefixM, withRevM r]

/-- The updates' watch: a range watch of the prefix, from a positive revision, of a size that fits. -/
theorem mir_watch_ok (r : w64) (hr : 1 ≤ sint.Z r) :
    (opWatchModel mirrorPfx (mirWatchOpts r)).isRangeWatchP r = true ∧
      ¬ opWatchPanics mirrorPfx (mirWatchOpts r) ∧ 1 ≤ sint.Z r ∧
      watchSizeOk (opWatchModel mirrorPfx (mirWatchOpts r)) := by
  refine ⟨?_, ?_, hr, ?_⟩
  · simp [opWatchModel, opFold, OpFull.getInit, withRevM, withPrefixM, OpFull.isRangeWatchP, OpFull.newOp,
      OpModel.zero, mirrorPfx]
  · simp [opWatchPanics, OpFull.watchPanics, opWatchModel, opFold, OpFull.getInit, withRevM, withPrefixM,
      OpFull.newOp, OpModel.zero, mirrorPfx]
  · exact watchSizeOk_opWatchModel (K := 3) (E := 3) (V := 0)
      (optsKeep_cons (withPrefixM_keep (by decide) (by decide)) (optsKeep_cons (withRevM_keep r) (optsKeep_nil _ _ _)))
      (by decide) (by decide)

/-- The updates' watch as etcd serves it: every event of the prefix. -/
theorem mir_watchNorm (r : w64) :
    (opWatchModel mirrorPfx (mirWatchOpts r)).watchNorm.key = mirrorPfx ∧
      (opWatchModel mirrorPfx (mirWatchOpts r)).watchNorm.base.rangeEnd = prefixRangeEnd mirrorPfx ∧
      ((opWatchModel mirrorPfx (mirWatchOpts r)).watchNorm.base.filterPut = false ∧
        (opWatchModel mirrorPfx (mirWatchOpts r)).watchNorm.base.filterDelete = false) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem mirrorRound.wp_proof
    (wp_mirrorOf : mirrorOf.spec (GF := GF) (hG := hG))
    (wp_mirrorUpdates : mirrorUpdates.spec (GF := GF) (hG := hG))
    (wp_NewSyncer : NewSyncer.spec (GF := GF) (hG := hG))
    (wp_SyncBase : syncer.SyncBase.spec (GF := GF) (hG := hG))
    (wp_SyncUpdates : syncer.SyncUpdates.spec (GF := GF) (hG := hG))
    (wp_Watch : Watch_dist.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (hWTm : context.WithTimeoutBackgroundMd.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_KV_Put : kv.Put.spec (GF := GF) (hG := hG)) :
    mirrorRound.spec (GF := GF) (hG := hG) := by
  intro π cl api w addrs tg V0 i rev Γ γh σ₀ hAs hne hrev
  wp_start as ⟨Hlt, #Hkc, #Hwc, #Htg, #Hmi⟩
  ihave #HcliKV := kvCallsAt_kv cl api Γ $$ Hkc
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pmir : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.mirror $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hsort := sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave #Hwc' := Hwc
  iunfold watchClientAt at Hwc'
  icases Hwc' with ⟨-, -, #Hwf, -⟩
  ihave #Hmc : mirror.mirrorClient (GF := GF) cl Γ.kv false $$ []
  · iunfold kvCallsAt at Hkc
    iunfold mirror.mirrorClient
    iexists api
    iexact Hkc
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bgMd hWTm wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, #Hic, #Hmd, #Hlib⟩
  (try wp_auto)
  wp_apply wp_NewSyncer cl mirrorPfx rev as %s ⟨#Hs, Hsr⟩
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := client.mirrorKV) go.string client.mirrorKV.ty) as %m Hm
  (try wp_auto)
  imod mirReadAu0 (Gg := hG.goose_globalGS) Γ.kv γh σ₀ $$ Hmi with #Hau
  wp_apply (wp_SyncBase s cl Γ.kv false mirrorPfx rev ctx cd (mirSeen (Gg := hG.goose_globalGS) γh σ₀))
    $$ [Hlt Hsr] as %rch %ech ⟨Hlt, %γm, %R, #HsR, %HR, #Hrch, Hrcv, #Hech, Hec⟩
  · iframe Hlt Hsr
    iframe #
    isplitl []
    · iunfold mirror.mirrorReadLaw
      iapply mirSeen_law
    ipureintro; exact ⟨hrev, by decide⟩
  (try wp_auto)
  -- the base's pages
  ihave IB : (∃ (n : Nat) (acc : List EtcdKv) (r0 : Loc), "resp" ∷ resp_ptr ↦ r0 ∗ "Hm" ∷ m ↦$ (mirIns ∅ acc) ∗
      "Hrcv" ∷ mirror.mirrorRecv γm n acc ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [resp Hm Hrcv Hlt]
  · iexists 0, [], _
    simp only [named]
    iframe
  wp_for IB
  wp_apply mirror.wp_mirror_receive γm rch n acc $$ [$Hrch $Hrcv] as %resp %ok H
  cases ok
  rotate_left
  · -- a page
    simp only [↓reduceIte]
    icases H with ⟨%mg, #Hmg, Hrcv⟩
    iunfold rangeRespMsg at Hmg
    icases Hmg with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hkvf, #Hsl, #Hkvs, -, -⟩
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hlen, #Hall⟩
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    (try wp_auto)
    ihave IJ : (∃ (j : w64) (k0 : Loc), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ k0 ∗
        "Hm" ∷ m ↦$ (mirIns (mirIns ∅ acc) (mg.kvs.take (sint.nat j))) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i kv Hm]
    · iexists W64 0, _
      simp only [named, show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      iframe
      ipureintro; exact ⟨by decide, by word⟩
    wp_for IJ
    split
    · -- a key-value of the page
      rename_i Hif
      have Hif' : sint.Z j < sint.Z sl.len := Classical.byContradiction fun h => by
        rw [decide_eq_false h] at Hif; cases Hif
      have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hif'⟩
      have Hjl : sint.nat j < ps.length := by have := Hsll.1; word
      obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem Hjl⟩
      obtain ⟨kv0, hkv0⟩ : ∃ kv0, mg.kvs[sint.nat j]? = some kv0 :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hjl)⟩
      have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have hstep : mirIns (mirIns ∅ acc) (mg.kvs.take (sint.nat (j + W64 1))) =
          <[kv0.key := mkvOf kv0]> (mirIns (mirIns ∅ acc) (mg.kvs.take (sint.nat j))) := by
        rw [hj1, List.take_add_one, hkv0, Option.toList_some]
        unfold mirIns
        rw [List.foldl_append]; rfl
      (try wp_auto)
      simp only [Hb', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl (sint.Z j) ps DFrac.discard p Hj.1 $$ [Hsl] as -
      · iframe #; ipureintro; exact hp
      ihave #Hkvi := Hall $$ %(sint.nat j) %p %kv0 %hp %hkv0
      ihave #Hkvv := kvValAt_of_kvIs p kv0 $$ Hkvi
      iunfold txn.kvIs at Hkvi
      icases Hkvi with ⟨%kSl, %vSl, #HkF, #HkS, -⟩
      (try wp_auto)
      wp_apply wp_mirrorOf p kv0 $$ [Hkvv]
      · iframe #
      (try wp_auto)
      wp_apply wp_bytes_to_string kSl kv0.key DFrac.discard $$ [HkS] as -
      · iframe #
      (try wp_auto)
      wp_apply (wp_mapInsert go.string m _ kv0.key (mkvOf kv0)) $$ [$Hm] as Hm
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, p
      simp only [named]
      rw [hstep]
      iframe
      ipureintro; constructor <;> word
    · -- the page is copied
      rename_i Hif
      have Hif' : ¬ sint.Z j < sint.Z sl.len := fun h => Hif (by rw [decide_eq_true h])
      have hjn : sint.nat j = mg.kvs.length := by rw [← Hlen]; have := Hsll.1; have := Hj.2; word
      have hins : mirIns (mirIns ∅ acc) mg.kvs = mirIns ∅ (acc ++ mg.kvs) := by
        unfold mirIns; rw [List.foldl_append]
      rw [hjn, List.take_length, hins]
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + 1, acc ++ mg.kvs, _
      simp only [named]
      iframe
  -- the channel closed
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases H with ⟨-, #Hfin, #Hacc⟩
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  -- `<-ech`
  ihave #Hech' := Hech
  iunfold mirror.isMirrorErr at Hech'
  wp_apply (wp_spsc_receive (V := GoInterface) γm.err ech _ _ []) $$ [$Hech' $Hec] as %e %ok2 H
  cases ok2
  rotate_left
  · -- an error: no copy
    simp only [↓reduceIte]
    icases H with ⟨%He, -⟩
    cases e with
    | nil => exact absurd rfl He
    | ok ei => ?_
    wp_auto
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ; iframe
    ipureintro; decide
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases H with ⟨Hd, %He⟩
  subst He
  icases Hd with (%Hd | #Hdone)
  · exact Hd.elim
  ihave #Hbase := mirror.mirrorDone_base γm _ mirrorPfx R n acc $$ Hdone Hfin Hacc
  iunfold mirror.mirrorBase at Hbase
  ihave %HR2 : ⌜1 ≤ sint.Z R ∧ sint.Z R + 3 < 2 ^ 63⌝ $$ []
  · icases Hbase with ⟨%σ, -, %h⟩
    ipureintro
    have := h.2.2.1.lt
    exact ⟨h.1, by omega⟩
  ihave ⟨-, #Hat⟩ := mirAt_base (Gg := hG.goose_globalGS) γh σ₀ R acc $$ Hbase
  have hR1 : 1 ≤ sint.Z (R + W64 1) := by word
  have hRs : R + W64 1 - W64 1 = R := by word
  have hR0 : R ≠ W64 0 := by intro h; rw [h] at HR2; exact absurd HR2.1 (by decide)
  obtain ⟨hnk, hnend, hnf⟩ := mir_watchNorm (R + W64 1)
  wp_auto
  -- `wch := s.SyncUpdates(ctx)`
  ihave #Hwau := Hau
  iunfold kvReadAu at Hwau
  iunfold kvAu at Hwau
  wp_apply (wp_SyncUpdates s cl mirrorPfx R DFrac.discard ctx (watcherIfaceOf w)
      (fun ch => iprop(∃ γw : EtcdWatchNames,
        etcdstart.isRespChan ch γw (etcdstart.stateOkD (opWatchModel mirrorPfx (mirWatchOpts (R + W64 1))).watchNorm
          (mirSeen (Gg := hG.goose_globalGS) γh σ₀)) ∗ etcdWatchConsumer γw 0 R)))
    $$ [] as %wch ⟨-, %γw, #Hwch, Hcw⟩
  · iframe #
    isplitl []
    · ipureintro; exact hR0
    iintro %opts_sl !> %Ψ #Hopts HΨ
    iapply (wp_Watch cl w addrs tg V0 Γ ctx cd none mirrorPfx opts_sl (mirWatchOpts (R + W64 1)) (R + W64 1)
      (mirSeen (Gg := hG.goose_globalGS) γh σ₀)) $$ []
    · unfold callerSupplied; iframe #
      isplitr
      · ipureintro; exact hne
      isplitr
      · iapply EtcdGrove.context.watchCtx_of_isContext
        iframe #
        iapply metadata.outgoingCtxOkC_of_outMD $$ Hmd
      ipureintro; exact mir_watch_ok _ hR1
    inext
    iintro %ch %γw ⟨#Hsp, Hcons, Hcur⟩
    iapply HΨ
    iexists γw
    isplitl []
    · iapply etcdstart.isRespChan_of_stateD ch Γ.kv γw _ (mirSeen (Gg := hG.goose_globalGS) γh σ₀) iprop(True) $$ Hsp
    rw [hRs]
    unfold etcdWatchConsumer
    iexists []
    iframe Hcons Hcur
    ipureintro; rfl
  (try wp_auto)
  -- the round's own put
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce, -⟩
  (try wp_auto)
  wp_apply wp_Itoa as %si %Hsi
  have hsl : si.length ≤ 66 := by rw [Hsi]; exact fmtInt_length_le _ _
  (try wp_auto)
  wp_apply (wp_mirPut wp_KV_Put cl api Γ γh σ₀ pctx pcd go!"mi/end" si (by decide)
    (opSizeOk_opPutModel (K := 70) (E := 0) (V := 66) (optsKeep_nil _ _ _) (by decide) hsl (by decide))) $$ [$Hlt]
    as %presp %perr ⟨Hlt, Hput⟩
  · iframe #
  (try wp_auto)
  wp_apply Hpcancel
  icases Hput with (⟨%Hperr, %mp, #Hmp, %Hprev⟩ | %Hperr)
  rotate_left
  · cases perr with
    | nil => exact absurd rfl Hperr
    | ok ei => ?_
    wp_auto
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ; iframe
    ipureintro; decide
  subst Hperr
  iunfold putRespMsg at Hmp
  icases Hmp with ⟨%Hpnn, %ph, %ppk, #Hph, #Hphf, -⟩
  iunfold hdrFull at Hphf
  icases Hphf with ⟨%Hhn, -, -, #HrevF, -, -⟩
  (try wp_auto)
  wp_apply (wp_mirrorUpdates cl api m wch mp.hdr.revision Γ γh σ₀ (mirIns ∅ acc) γw
      (opWatchModel mirrorPfx (mirWatchOpts (R + W64 1))).watchNorm R hAs hnk hnend hnf) $$ [Hlt Hm Hcw]
    as %r ⟨Hlt, %Hr⟩
  · iframe
    iframe #
    ipureintro; exact ⟨HR2.1, Hprev⟩
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ; iframe
  ipureintro; exact Hr

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
