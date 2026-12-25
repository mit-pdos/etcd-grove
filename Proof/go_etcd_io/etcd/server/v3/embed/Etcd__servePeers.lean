/-
Proof of `embed.Etcd.servePeers.law` (`StartParts.lean`; `server/embed/etcd.go`), over a proof of `etcdhttp.NewPeerHandler`'s law. Lean-first, no
Rocq counterpart.

The network's ghost names are the address's (`embed.peerLis`), so the specs of cmux are taken for all of them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.PeerParts
public import Proof.net.http.AxiomsCore
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__startHandler
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__GetLogger
public import Spec.github_com.soheilhy.cmux.New
public import Spec.github_com.soheilhy.cmux.Any
public import Spec.github_com.soheilhy.cmux.cMux__Match
public import Spec.github_com.soheilhy.cmux.cMux__Serve
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Perennial.Spec.log.New

@[expose] public section

set_option maxRecDepth 100000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger

theorem embed.Etcd.servePeers.wp_proof [ThreadBoundLe GF (2 ^ 30)] (H : http.HttpNet GF) (pa : GoString) (U V : Loc → IProp GF)
    (hU : ∀ srv, U srv ⊢ levelTok 1 ∗ (levelTok 1 -∗ U srv))
    (hV : ∀ srv, V srv ⊢ levelTok 1 ∗ (levelTok 1 -∗ V srv))
    (wp_NewPeerHandler : embed.NewPeerHandler.law (GF := GF) (hG := hG) H pa U V)
    (wp_startHandler : embed.Etcd.startHandler.spec (GF := GF) (hG := hG))
    (wp_GetLogger : embed.Etcd.GetLogger.spec (GF := GF) (hG := hG))
    (wp_New : ∀ (π : NetProtoGS), cmux.New.spec (GF := GF) (hG := hG) (π := π))
    (wp_Any : cmux.Any.spec (GF := GF) (hG := hG))
    (wp_Match : ∀ (π : NetProtoGS), cmux.cMux.Match.spec (GF := GF) (hG := hG) (π := π))
    (wp_Serve : ∀ (π : NetProtoGS), cmux.cMux.Serve.spec (GF := GF) (hG := hG) (π := π))
    (wp_logNew : _root_.Perennial.log.New.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG)) :
    embed.Etcd.servePeers.law (GF := GF) (hG := hG) (embed.peerLis pa (H.proto pa)) U V := by
  intro e c us γ srv peers
  wp_start as ⟨#Hrun, Hh, #Hpeers, Hls, HU⟩
  ihave #Hr := Hrun
  iunfold embed.etcdRunning at Hr
  iNamed Hr
  ihave #Hsh := Hshared
  iunfold embed.etcdShared at Hsh
  iNamed Hsh
  iunfold embed.ownPeerListeners at Hls
  iNamed Hls
  obtain ⟨p, rfl⟩ : ∃ p, ps = [p] := List.length_eq_one_iff.1 Hn
  icases BigSepL.bigSepL_singleton.1 $$ Hls with Hl
  iunfold embed.ownPeerListener at Hl
  icases Hl with ⟨%l, %cl, Hl⟩
  iNamed Hl
  iunfold embed.peerLis at PL
  icases PL with ⟨%hP, %hX, %π, #Haddr, PL⟩
  icases embed.lisClosable_addr l $$ Pc with ⟨%ii, %jj, %hii, #Haddrm, #Hstr⟩
  subst hii
  iunfold fmt.stringMethodSpec at Hstr
  ihave #Hio : (_root_.Perennial.io.isInit : IProp GF) $$ []
  · iapply _root_.Perennial.io.isInit_access
    iPkgInit
  iNamed Hio
  iclear HDiscard
  ihave %hlen := ownSlice_len _ _ _ $$ Hps
  have hlen1 : sint.Z peers.len = 1 := by
    have h1 := hlen.1; have h2 := hlen.2; simp only [List.length_singleton] at h1; word
  (try wp_auto)
  ipersist e
  -- the handler
  icases hU srv $$ HU with ⟨Ht, HU⟩
  wp_apply wp_GetLogger e _ c γ.logger $$ [Ht] as ⟨-, Ht⟩
  · iframe #; iframe Ht
  ihave HU := HU $$ Ht
  (try wp_auto)
  wp_apply wp_NewPeerHandler c.logger' srv $$ [HU] as %h ⟨%Rs, Hhd, Hslots, HV⟩
  · iframe HU; iframe #
  (try wp_auto)
  -- the first loop
  ihave HF : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "p" ∷ (∃ q : Loc, p_ptr ↦ q) ∗ "ph" ∷ ph_ptr ↦ h ∗
      "HS" ∷ ((⌜k = W64 0⌝ ∗ (structFieldRef peerListener go!"serve" p) ↦ (zeroValDef : GoFunc) ∗ (structFieldRef peerListener go!"close" p) ↦ cl ∗
          lisServe (GoInterface.ok ii) (netAccepted pa (fun _ => http.httpCliP (H.proto pa)) (fun _ => http.httpSrvP (H.proto pa))) ∗
          http.handlerOk H pa iprop(Rs ∗ threadTok) h ∗ ([∗list] _x ∈ List.replicate http.httpProcSlots (), Rs)) ∨
        (⌜k = W64 1⌝ ∗ ∃ f : GoFunc, (structFieldRef peerListener go!"serve" p) ↦ f ∗ embed.serveFnOk f)) : IProp GF)
    $$ [i p ph Pserve Pclose PL Hhd Hslots]
  · iexists W64 0; iframe i ph
    isplitl [p]
    · iexists _; iexact p
    ileft; iframe; ipureintro; rfl
  wp_for HF
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  icases HS with (⟨%hk, Pserve, Pclose, PL, Hhd, Hslots⟩ | ⟨%hk, %f, Pserve, Hf⟩)
  · subst hk
    rw [decide_eq_true (show sint.Z (W64 0) < sint.Z peers.len by rw [hlen1]; decide)]
    simp only [↓reduceIte]
    icases p with ⟨%q, p⟩
    (try wp_auto)
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z peers.len from ⟨by decide, by rw [hlen1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index peers (sint.Z (W64 0)) [p] _ p (by decide)) $$ [] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    wp_apply Haddrm
    (try wp_auto)
    wp_apply Hstr
    iintro %ustr
    (try wp_auto)
    wp_apply (wp_New π _ pa _ _) $$ [PL] as %m Hm
    · iframe #; iframe PL
    (try wp_auto)
    wp_apply wp_logNew as %lgr ⟨%hlgr, Hlgr⟩
    rw [show _root_.Perennial.log.isDiscardWriter (interface.mkOk _root_.Perennial.io.discard.ty #_root_.Perennial.io.discard.mk) = true from
      _root_.Perennial.log.isDiscardWriter_discard]
    (try wp_auto)
    wp_apply wp_Any as %f #Hf
    (try wp_auto)
    wp_apply (wp_slice_literal (V := _root_.Perennial.github_com.soheilhy.cmux.Matcher) (l := [f]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    (try wp_auto)
    wp_apply (wp_Match π m _ pa _ _ (fun _ => True) (fun _ => True) _ [f]) $$ [Hm Hsl] as %l' ⟨Hm, Hl', -⟩
    · iframe Hm Hsl; iframe #
      isplitl
      · iapply BigSepL.bigSepL_singleton.2; iapply Hf
      · iapply cmux.sentOk_true
    (try wp_auto)
    iapply fupd_wp
    imod cmux.muxOpen_start m _ pa _ _ $$ Hm with ⟨Hms, -⟩
    imodintro
    ipersist u
    ipersist m
    wp_apply wp_fork $$ [Hl' Hhd Hslots «$r0» Hlgr]
    · (try wp_auto)
      wp_apply (http.ServerServe_ok H _ _ l' pa Rs) $$ [Hl' Hhd Hslots «$r0» Hlgr] as %serr -
      · iframe «$r0» Hhd Hslots
        isplitl [Hlgr]
        · unfold http.httpSrvCfgOk
          isplitr
          · ipureintro; rfl
          isplitl
          · iright
            iunfold log.ownLoggerDiscard at Hlgr
            icases Hlgr with ⟨-, -, -, Hd⟩
            iexact Hd
          · ileft; ipureintro; rfl
        unfold http.httpLisServeP
        isplitr
        · ipureintro; exact hP
        iexists hX, π
        iframe Haddr
        ileft
        iapply lisServe_mono $$ [$Hl']
        iintro !> %x Hx !>
        iapply cmux.muxAccepted_netAccepted $$ Hx
      ipureintro; exact isPanic_intoVal serr
    (try wp_auto)
    wp_for_post
    iframe HΦ Hh HV
    iexists W64 0 + W64 1
    iframe i ph
    isplitl [p]
    · iexists _; iexact p
    iright
    isplitr
    · ipureintro; decide
    iexists _
    iframe Pserve
    unfold embed.serveFnOk
    iintro Ht
    wp_auto
    wp_apply wp_String as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
    isplitr
    · ipureintro; rfl
    iintro %sl1 -
    (try wp_auto)
    wp_apply wp_Info c.logger' _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_apply (wp_Serve π m pa _ _) $$ [Hms Ht] as %serr ⟨-, Ht⟩
    · iframe #; iframe Hms Ht
    (try wp_auto)
    iexists serr
    iframe Ht
    ipureintro; rfl
  subst hk
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z peers.len by rw [hlen1]; decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  -- the second loop
  ipersist Pserve
  ihave HF : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "pl" ∷ (∃ q : Loc, pl_ptr ↦ q) ∗ "Hh" ∷ embed.ownHandlers e γ ∗ "HV" ∷ V srv ∗
      "Hf" ∷ ((⌜k = W64 0⌝ ∗ embed.serveFnOk f) ∨ ⌜k = W64 1⌝) : IProp GF) $$ [i pl Hh HV Hf]
  · iexists W64 0; iframe i Hh HV
    isplitl [pl]
    · iexists _; iexact pl
    ileft; iframe Hf; ipureintro; rfl
  wp_for HF
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  icases Hf with (⟨%hk, Hf⟩ | %hk)
  · subst hk
    rw [decide_eq_true (show sint.Z (W64 0) < sint.Z peers.len by rw [hlen1]; decide)]
    simp only [↓reduceIte]
    icases pl with ⟨%q, pl⟩
    (try wp_auto)
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z peers.len from ⟨by decide, by rw [hlen1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index peers (sint.Z (W64 0)) [p] _ p (by decide)) $$ [] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    icases hV srv $$ HV with ⟨Ht, HV⟩
    ipersist l
    wp_apply wp_startHandler e c γ _ $$ [Hh Ht Hf] as ⟨Hh, Ht⟩
    · iframe Hh Ht; iframe #
      iintro %qe Hq Htk
      icases (threadTokFrom_succ (GF := GF) 1 threadBound_gt).1 $$ Htk with ⟨Ht, Htk⟩
      wp_auto
      wp_apply Haddrm
      (try wp_auto)
      wp_apply Hstr
      iintro %ustr
      (try wp_auto)
      wp_apply wp_String as %f1 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
      isplitr
      · ipureintro; rfl
      iintro %sl1 -
      (try wp_auto)
      wp_apply wp_Info c.logger' _ _ $$ []
      · iframe #
      (try wp_auto)
      iunfold embed.serveFnOk at Hf
      wp_apply_core (wp_wand) $$ [Hf Ht]
      · iapply Hf $$ Ht
      iintro %v ⟨%serr, %hv, Ht⟩
      subst hv
      (try wp_auto)
      iexists serr
      iframe Hq
      isplitr
      · ipureintro; rfl
      iapply (threadTokFrom_succ (GF := GF) 1 threadBound_gt).2
      iframe
    ihave HV := HV $$ Ht
    (try wp_auto)
    wp_for_post
    iframe HΦ
    isplitl [p]
    · iexact p
    iexists W64 0 + W64 1
    iframe i Hh HV
    isplitl [pl]
    · iexists _; iexact pl
    iright
    ipureintro; decide
  subst hk
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z peers.len by rw [hlen1]; decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
