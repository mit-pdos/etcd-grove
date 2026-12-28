/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/endpointManager__watch.lean` (#102 item 7, 2026-12-22).
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__watch
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.go_etcd_io.etcd.client.v3.WatchResponse__Err
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.encoding.json.UnmarshalUpdatePtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

/-- A response's close error is one grpc's `status` accepts. -/
theorem epWatch_closeErr (γ : KVNames) (o : OpFull) (γw : EtcdWatchNames) (Q : KVState → IProp GF) (R : IProp GF)
    (i : Int) (v : go_etcd_io.etcd.client.v3.WatchResponse) :
    watchStateElemPD γ γw o Q R i v ⊢ go_etcd_io.etcd.cache.v3.statusErrOk v.closeErr' := by
  unfold watchStateElemPD watchStateRespOkP watchStateRespOk
  iintro ⟨%r, %σ, %c0, %c1, -, -, -, -, ⟨(⟨%H, #He⟩ | %H | %H | ⟨%H, -⟩), -⟩, -, -⟩
  · iapply closeErrOk_status $$ He
  all_goals
    have hn : v.closeErr' = GoInterface.nil := Classical.byContradiction fun h => H.1 (Or.inl h)
    rw [hn]; iapply go_etcd_io.etcd.cache.v3.statusErrOk_nil

theorem endpointManager.watch.wp_proof (wp_Prefix : EtcdGrove.WithPrefix.spec (GF := GF) (hG := hG))
    (wp_Rev : EtcdGrove.WithRev.spec (GF := GF) (hG := hG))
    (wp_GetLogger : EtcdGrove.Client.GetLogger.spec (GF := GF) (hG := hG))
    (wp_Err : EtcdGrove.WatchResponse.Err.spec (GF := GF) (hG := hG))
    (wp_Warn : EtcdGrove.zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG))
    (wp_Error : EtcdGrove.zap.Error.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : encoding.json.UnmarshalUpdatePtr.spec (GF := GF) (hG := hG)) :
    endpointManager.watch.spec (GF := GF) (hG := hG) := by
  intro m cl w target γ ci cd rev upch γn σ₀ n hsz hrev hn
  wp_start as ⟨#Hm, #Hcli, #Hctx, #HAU, #Hlaw, #Hch, Hprod⟩
  iunfold isEM at Hm
  icases Hm with ⟨#Hmc, #Hmt⟩
  iunfold epWatchCli at Hcli
  icases Hcli with ⟨#Hwf, #Hw, #Hlg⟩
  ihave ⟨%om, #Hom⟩ := EtcdGrove.context.watchCtx_outMD _ _ $$ Hctx
  ihave #Hctx1 := Hctx
  iNamed Hctx1
  ihave #Hchs := Hch
  iunfold isEpChan at Hchs
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_GetLogger cl $$ [] as %lg #Hlgo
  · iframe #
  (try wp_auto)
  wp_apply wp_Rev rev as %f1 #Hf1
  (try wp_auto)
  wp_apply wp_Prefix as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal (l := [f1, f2])
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  ihave #Hopts := optsAt_two _ f1 f2 _ _ $$ [$Hosl $Hf1 $Hf2]
  iunfold kvWatcherW at Hw
  iunfold epWatchAU at HAU
  icases HAU with ⟨%Q, #HAU, #HQp⟩
  ihave #HW := Hw $$ %ci %cd %om %(epDir target) %_ %(epWatchOps rev) %rev %Q
  wp_apply HW $$ [] as %wch %γw ⟨#Hsp, Hcons, #Hcur⟩
  · iframe #
    ipureintro
    exact ⟨(epWatch_ok target rev).1, (epWatch_ok target rev).2, by omega, hsz rev⟩
  (try wp_auto)
  -- the loop: the channel at `(k, c)`, the watch at `cw`, nothing between
  ihave HI : (∃ (rs : List go_etcd_io.etcd.client.v3.WatchResponse) (k c : Nat) (cw : w64),
      "Hcons" ∷ spscConsumer γw.spsc rs ∗ "Hprod" ∷ epProducer γn k c ∗ "#Hcw" ∷ monoListIdxOwn γw.cur rs.length cw ∗
      "#Hskip" ∷ epSkip γ target c (sint.nat cw) ∗ "%Hk" ∷ ⌜k = 0 → epKvs target σ₀.kvs = []⌝ : IProp GF)
    $$ [Hcons Hprod]
  · iexists [], n, σ₀.rev, rev - W64 1
    iframe
    iframe #
    isplitl
    · iunfold epSkip; ileft; ipureintro; word
    · ipureintro; exact hn
  wp_for HI
  wp_apply +noauto HDone as %dch #Hdone
  iunfold EtcdGrove.context.doneOrNil at Hdone
  wp_auto_lc 3
  wp_apply_core chan.wp_select_blocking_nil
  iapply BigAndL.bigAndL_cons.2
  isplit
  · icases Hdone with (%Hnil | ⟨%dγ, #Hdone⟩)
    · iright
      iapply chan.nilClausePre_recv Unit _ _ Hnil
    ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, dγ
    isplit
    · ipureintro; rfl
    isplit
    · iapply _root_.Perennial.context.isContextDone_is_chan $$ Hdone
    iapply _root_.Perennial.context.isContextDone_receive _ _ _ _ $$ Hdone
    iintro -
    (try wp_auto)
    wp_for_post
    wp_apply wp_epChan_close upch γ target γn σ₀ k c $$ [$Hch $Hprod]
    (try wp_auto)
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists go_etcd_io.etcd.client.v3.WatchResponse, inferInstance, inferInstance, inferInstance, inferInstance, wch, γw.spsc.chanName
    isplit
    · ipureintro; rfl
    isplit
    · iunfold isSpsc at Hsp
      icases Hsp with ⟨#H, -⟩; iexact H
    iapply spsc_rcv_au _ _ _ _ rs $$ Hsp [$Hlc1 $Hlc2] Hcons
    inext
    iintro %v %ok Hv
    cases ok
    · -- the watch closed
      (try wp_auto)
      wp_apply wp_String as %fl -
      wp_apply wp_slice_literal (l := [fl])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨Hfsl, -⟩
      (try wp_auto)
      wp_apply wp_Warn lg _ _ $$ []
      · iframe #
      (try wp_auto)
      wp_for_post
      wp_apply wp_epChan_close upch γ target γn σ₀ k c $$ [$Hch $Hprod]
      (try wp_auto)
      iapply HΦ
      itrivial
    simp only [↓reduceIte]
    icases Hv with ⟨He, Hcons⟩
    ihave #Hce : go_etcd_io.etcd.cache.v3.statusErrOk v.closeErr' $$ [He]
    · iapply epWatch_closeErr $$ He
    (try wp_auto)
    wp_apply wp_Err _ v (DFrac.own 1) $$ [$wresp $Hce] as %err ⟨wresp, %Herr, -⟩
    cases err with
    | ok ei =>
      -- an error response
      (try wp_auto)
      wp_apply wp_String as %fl -
      (try wp_auto)
      wp_apply wp_Err _ v (DFrac.own 1) $$ [$wresp $Hce] as %err' ⟨wresp, -⟩
      wp_apply wp_Error err' as %fl2 -
      wp_apply wp_slice_literal (l := [fl, fl2])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨Hfsl, -⟩
      (try wp_auto)
      wp_apply wp_Warn lg _ _ $$ []
      · iframe #
      (try wp_auto)
      wp_for_post
      wp_apply wp_epChan_close upch γ target γn σ₀ k c $$ [$Hch $Hprod]
      (try wp_auto)
      iapply HΦ
      itrivial
    | nil =>
    have hnw : ¬ watchErr v := by
      have h := Herr.1 rfl
      unfold watchErr
      rintro (h' | h' | h') <;> simp_all
    imod epWatch_elem γ target rev γw _ rs.length c cw v hnw Q $$ [$HQp $He $Hcw $Hskip]
      with ⟨%r, %cw', %evs, #Hr, #Hcw', #Hes, #Hev⟩
    -- every put decodes: the state read is one of the past
    ihave Hdec : (|={⊤}=> ⌜∀ ev ∈ evs, ev.del = false → epDec ev.kv.value⌝ ∗
        □ (⌜evs ≠ [] ∧ (k = 0 → epKvs target σ₀.kvs = [])⌝ → epStep γ target σ₀ k c (sint.nat cw') (evs.map epUpOf)) :
        IProp GF) $$ []
    · icases Hev with (⟨%h, -⟩ | ⟨-, %σ, #Hp, %h1, %h2, %h3⟩)
      · imodintro
        isplitl
        · ipureintro; subst h; simp
        · iintro !> %hh; exact absurd h hh.1
      iunfold epLaw at Hlaw
      imod Hlaw $$ %σ Hp with %hwf
      imodintro
      isplitl
      · ipureintro
        intro ev hev hd
        rw [h3] at hev
        exact hwf.2 ev (epEvs_mem_sub target σ (by omega) (by omega) hev) hd
      iintro !> %hh
      iunfold epStep
      iright
      isplitr
      · ipureintro; exact hh.2
      iexists σ
      iframe Hp
      ipureintro; exact ⟨hwf, h1, h2, by rw [h3]⟩
    imod Hdec with ⟨%hdec, #Hstep⟩
    icases respAt_elim $$ Hr with ⟨#Hevs, -, -⟩
    icases eventsAt_elim $$ Hevs with ⟨%ls, #Hls, %Hlen, #Hea⟩
    iunfold eventsIs at Hes
    icases Hes with ⟨%Hel, #Hes⟩
    ihave %Hl := ownSlice_len $$ Hls
    (try wp_auto)
    wp_apply wp_slice_make3 (V := Loc) (W64 0) v.Events'.len ⟨by word, by word⟩ as %d0 ⟨Hd, Hdcap, -⟩
    rw [List.replicate_zero]
    (try wp_auto)
    ihave HJ : (∃ (j : w64) (e0 : Loc) (dsl : GoSlice) (dls : List Loc),
        "i" ∷ i_ptr ↦ j ∗ "e" ∷ e_ptr ↦ e0 ∗ "deltaUps" ∷ deltaUps_ptr ↦ dsl ∗
        "Hd" ∷ dsl ↦* dls ∗ "Hdcap" ∷ ownSliceCap Loc dsl (DFrac.own 1) ∗
        "#Hus" ∷ ([∗list] l;u ∈ dls;(evs.take (sint.nat j)).map epUpOf, l ↦□ u.val) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z v.Events'.len⌝ : IProp GF) $$ [i e deltaUps Hd Hdcap]
    · iexists W64 0, _, d0, []
      iframe
      isplitl
      · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      · ipureintro; exact ⟨by word, by word⟩
    wp_for HJ
    by_cases Hif : sint.Z j < sint.Z v.Events'.len
    · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
      (try wp_auto); cleanup_bool_decide
      obtain ⟨l, hl⟩ : ∃ l, ls[sint.nat j]? = some l := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
      obtain ⟨e, he⟩ : ∃ e, r.events[sint.nat j]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hlen, Hl.1]; word)⟩
      obtain ⟨ev, hev⟩ : ∃ ev, evs[sint.nat j]? = some ev :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hel, ← Hlen, Hl.1]; word)⟩
      have htk : evs.take (sint.nat (j + W64 1)) = evs.take (sint.nat j) ++ [ev] := by
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hev]; rfl
      rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.Events'.len from ⟨Hj.1, Hif⟩)]
      wp_apply wp_load_slice_index v.Events' (sint.Z j) ls DFrac.discard l Hj.1 $$ [Hls] as -
      · iframe #; ipureintro; exact hl
      ihave #Hea' := Hea $$ %(sint.nat j) %l %e %hl %he
      ihave #Hei := Hes $$ %(sint.nat j) %e %ev %he %hev
      iunfold eventIs at Hei
      icases Hei with ⟨%Hei, #Hkv⟩
      icases eventAt_elim $$ Hea' with ⟨%keySl, #Hty, #Hkvf, -, -, -⟩
      icases kvValAt_elim $$ Hkv with ⟨%kSl, %vSl, #Hkf, #HkS, -, -, -, #Hvf, #HvS, -⟩
      (try wp_auto)
      rw [Hei.1]
      cases hd : ev.del
      · -- a put: the registration decodes
        simp only [Bool.false_eq_true, ↓reduceIte]
        (try wp_auto)
        obtain ⟨hua, hva⟩ := epDec_eq (hdec ev (List.mem_of_getElem? hev) hd)
        ihave #HvS' : vSl ↦*□ internal.updateJson (W8 0) (addrOf ev.kv.value) $$ []
        · rw [← hva]; iexact HvS
        wp_apply (wp_Unmarshal vSl DFrac.discard (W8 0) (addrOf ev.kv.value) iup_ptr
          (zero_val endpoints.internal.Update) hua rfl) $$ [iup] as ⟨-, iup⟩
        · iframe iup HvS'
        rw [show endpoints.Add = #(W8 0) from rfl]
        (try wp_auto)
        wp_apply wp_bytes_to_string kSl ev.kv.key DFrac.discard $$ [HkS] as -
        · iframe #
        (try wp_auto)
        ipersist «$r0»
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %l1 ⟨Hl1, _⟩
        wp_apply wp_slice_append $$ [$Hd $Hdcap $Hl1] as %dsl' ⟨Hd, Hdcap, -⟩
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, _, dsl', _
        iframe
        isplitl
        · rw [htk, List.map_append]
          simp only [named, List.map_cons, List.map_nil]
          iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ l u => iprop(l ↦□ EpUp.val u))).2
          iframe Hus
          rw [show (epUpOf ev).val = { Op' := W8 0, Key' := ev.kv.key, Endpoint' :=
              { Addr' := addrOf ev.kv.value, Metadata' := GoInterface.nil } } by simp [epUpOf, hd, EpUp.val]]
          iexact «$r0»
        · ipureintro; word
      · -- a removal
        simp only [↓reduceIte]
        rw [show endpoints.Delete = #(W8 1) from rfl]
        (try wp_auto)
        wp_apply wp_bytes_to_string kSl ev.kv.key DFrac.discard $$ [HkS] as -
        · iframe #
        (try wp_auto)
        ipersist «$r0»
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %l1 ⟨Hl1, _⟩
        wp_apply wp_slice_append $$ [$Hd $Hdcap $Hl1] as %dsl' ⟨Hd, Hdcap, -⟩
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, _, dsl', _
        iframe
        isplitl
        · rw [htk, List.map_append]
          simp only [named, List.map_cons, List.map_nil]
          iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ l u => iprop(l ↦□ EpUp.val u))).2
          iframe Hus
          rw [show (epUpOf ev).val = { Op' := W8 1, Key' := ev.kv.key, Endpoint' :=
              { Addr' := [], Metadata' := GoInterface.nil } } by simp [epUpOf, hd, EpUp.val]]
          iexact «$r0»
        · ipureintro; word
    · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have hall : evs.take (sint.nat j) = evs := List.take_of_length_le (by rw [← Hel, ← Hlen, Hl.1]; word)
      rw [hall]
      ihave %Hdl := ownSlice_len $$ Hd
      ihave %Hdu := BigSepL2.bigSepL2_length $$ Hus
      rw [List.length_map] at Hdu
      by_cases hz : sint.Z (W64 0) < sint.Z dsl.len
      · -- updates: the channel's next value
        (try simp only [decide_eq_true hz])
        (try wp_auto)
        icases Hev with (⟨%h, -⟩ | ⟨%hne, %σ, #Hp, %h1, %h2, %h3⟩)
        · exfalso
          have h0 : dls.length = 0 := by rw [Hdu, h]; rfl
          have := Hdl.1
          word
        ipersist Hd
        ihave ⟨#Hu, #Hst⟩ : updsAt dsl (evs.map epUpOf) ∗ epStep γ target σ₀ k c (sint.nat cw') (evs.map epUpOf) $$ []
        · isplitl []
          · iunfold updsAt; iexists dls; iframe Hd Hus
          iapply Hstep; ipureintro; exact ⟨hne, Hk⟩
        wp_apply wp_epChan_send upch γ target γn σ₀ k c (sint.nat cw') _ dsl $$ [$Hch $Hprod $Hu $Hst] as Hprod
        (try wp_auto)
        wp_for_post
        iframe
        iexists rs ++ [v], k + 1, sint.nat cw', cw'
        iframe
        rw [List.length_append]
        iframe Hcw'
        isplitl
        · iunfold epSkip; ileft; ipureintro; rfl
        · ipureintro; omega
      · (try simp only [decide_eq_false hz])
        (try wp_auto)
        icases Hev with (⟨%h, #Hsk⟩ | ⟨%hne, -⟩)
        · wp_for_post
          iframe
          iexists rs ++ [v], k, c, cw'
          iframe
          rw [List.length_append]
          iframe Hcw'
          iframe Hsk
          ipureintro; exact Hk
        · exfalso
          have := List.length_pos_iff.mpr hne
          word
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end naming
end EtcdGrove
end Perennial
