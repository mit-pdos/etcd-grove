/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/startEtcdOrProxyV2.lean`, over `startEtcd`'s shape (`etcdmain.startEtcd.law`), the statements after it
(`etcdmain.afterStart.law`) and the first statement (`etcdmain.storeTracing.law`). (p2-su-main, 2026-12-24) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.identifyDataDirOrDie
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__GetLogger
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__SetupGlobalLoggers
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__UpdateDefaultClusterFromName
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

theorem etcdmain.startEtcdOrProxyV2.wp_proof (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (F : IProp GF) (Q : Loc → Loc → Loc → GoInterface → IProp GF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Roots) (qc : Qp) (D : etcdmain.DataDir)
    (wp_storeTracing : etcdmain.storeTracing.law (GF := GF) (hG := hG))
    (wp_startEtcd : ∀ r0 : embed.CfgRefs, etcdmain.startEtcd.law (GF := GF) (hG := hG) F Q
      (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) R qc D)
    (wp_afterStart : etcdmain.afterStart.law (GF := GF) (hG := hG) Q)
    (wp_newConfig : etcdmain.newConfig.spec (GF := GF) (hG := hG))
    (wp_parse : etcdmain.config.parse.spec (GF := GF) (hG := hG) P)
    (wp_GetLogger : embed.Config.GetLogger.spec (GF := GF) (hG := hG))
    (wp_SetupGlobalLoggers : embed.Config.SetupGlobalLoggers.spec (GF := GF) (hG := hG))
    (wp_UpdateDefault : embed.Config.UpdateDefaultClusterFromName.spec (GF := GF) (hG := hG))
    (wp_identify : etcdmain.identifyDataDirOrDie.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Error.spec (GF := GF) (hG := hG)) :
    etcdmain.startEtcdOrProxyV2.spec (GF := GF) (hG := hG) P F lvl sets R qc D := by
  intro argsSl prog dir g0 σ0 hargs hst hver henv hP hproxy
  wp_start as ⟨#Hlvl, #Hos, #HR, HD, Hown, HF, #Hargs⟩
  -- the package variables, from the packages' facts
  ihave #Hmi := _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.etcdmainInit_of_isPkgInit $$ Hpkg
  iunfold _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.etcdmainInit at Hmi
  icases Hmi with ⟨#Hmv, #Hdt⟩
  -- the packages it reaches, initialized before `etcdmain`
  ihave #Hi1 : isPkgInit (PROP := IProp GF) pkg_id.flag $$ []
  · iPkgInit
  ihave #Hi2 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags $$ []
  · iPkgInit
  ihave #Hi3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate $$ []
  · iPkgInit
  ihave #Hlu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil $$ []
  · iPkgInit
  ihave #Hi4 : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  ihave #Hi5 : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Hi6 : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  ihave #Hi7 : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hi8 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil $$ []
  · iPkgInit
  ihave #Hi9 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hi10 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.features $$ []
  · iPkgInit
  ihave #Hi11 : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Hi12 : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog $$ []
  · iPkgInit
  ihave #Hi13 : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi14 : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hi15 : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hi16 : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hemb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed $$ []
  · iPkgInit
  ihave #Hev : embed.varsInit $$ []
  · ihave #He := _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit_of_isPkgInit $$ Hemb
    iunfold _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit at He
    unfold embed.varsInit
    iexact He
  ihave #Hli := _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit_of_isPkgInit $$ Hlu
  iunfold _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit at Hli
  icases Hli with ⟨-, #Hfmt, -⟩
  ihave #Hraft : embed.raftTimeouts $$ []
  · ihave #Hrp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
    · iPkgInit
    ihave Hri : (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hrp
    icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HC1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HC2, -⟩
    unfold embed.raftTimeouts
    iframe HC1 HC2
  unfold etcdmain.dirTypesInit
  icases Hdt with ⟨#Hdm, #Hdp, #Hde⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_storeTracing g0 σ0 $$ [Hown] as Hown
  · iframe Hown
  generalize pkgInitOff grpcFixers g0 = g
  try wp_auto
  wp_apply wp_newConfig _ g σ0 $$ [Hown] as %p %f %l %m %r0 ⟨Hcmd, Hdisc, Hown, #Hlaw⟩
  · iframe #; iframe Hown
  obtain ⟨hok, hso, hdir⟩ := hst r0
  unfold etcdmain.ownCmd etcdmain.ownMainSt
  icases Hcmd with ⟨⟨Hec, Hst⟩, Hcmd⟩
  try wp_auto
  ihave %hlen := ownSlice_len _ _ _ $$ Hargs
  ihave %hcap := ownSlice_wf _ _ _ $$ Hargs
  have hl1 : 1 ≤ sint.Z argsSl.len := by
    have h1 := hlen.1; have h2 := hlen.2; rw [List.length_cons] at h1; word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z argsSl.len ∧ sint.Z argsSl.len ≤ sint.Z argsSl.cap by
    refine ⟨by decide, ?_, by word⟩
    rw [show sint.Z (W64 1) = 1 by decide]; exact hl1)]
  ihave #Htail : iprop(slice.slice argsSl GoString (W64 1) argsSl.len ↦*□ (sets.map fun a => flag.argText a.name a.text)) $$ []
  · icases (ownSlice_slice (W64 1) argsSl.len argsSl DFrac.discard _ ⟨by decide, by
      rw [show sint.Z (W64 1) = 1 by decide]; exact hl1, Int.le_refl _⟩).1 $$ Hargs with ⟨-, #H, -⟩
    rw [show subslice (sint.nat (W64 1)) (sint.nat argsSl.len) (prog :: sets.map fun a => flag.argText a.name a.text) =
        sets.map fun a => flag.argText a.name a.text by
      rw [← hlen.1, show sint.nat (W64 1) = 1 by decide]
      simp only [subslice, List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.drop_zero]
      exact List.take_of_length_le (by simp)]
    iexact H
  try wp_auto
  wp_apply wp_parse p f l m r0 _ _ sets g σ0 hargs hok hver henv (hP r0) $$ [Hec Hst Hcmd Hown]
    as %r %c0 ⟨%hc0, Hec, #Hlg, Hmu, #Hlgd, Hrefs, Hgate, Hset, Hown⟩
  · unfold etcdmain.ownCmd etcdmain.ownMainSt
    simp only [named]
    iframe Hec Hst Hcmd Hown; iframe #
  obtain ⟨hkr, hsame⟩ := hc0
  ihave %hnn := zapLoggerOk_ne_null $$ Hlg
  try wp_auto
  icases embed.ownLoggerMu_slot $$ Hmu with ⟨Hs, Hback⟩
  wp_apply wp_GetLogger _ (DFrac.own 1) c0 (fun _ => iprop(emp)) $$ [Hec Hs] as ⟨Hec, Hs⟩
  · unfold embed.loggerSlot
    iframe Hec Hs
  ihave Hmu := Hback $$ [Hs]
  · unfold embed.loggerSlot; iexact Hs
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  wp_apply wp_Strings _ _ $$ [] as %f1 -
  try wp_auto
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
  isplitr
  · ipureintro; rfl
  iintro %sl -
  try wp_auto
  wp_apply wp_Info c0.logger' _ _ $$ []
  · iframe #
  try wp_auto
  wp_apply wp_SetupGlobalLoggers _ (DFrac.own 1) c0 g σ0 (by rw [hsame]; exact hso.level) $$ [Hec Hmu Hown] as ⟨Hec, Hmu, Hown⟩
  · iframe Hec Hmu Hown; iframe #
  try wp_auto
  unfold etcdmain.ownParsed
  icases Hrefs with ⟨Hlp, Hlc, H1, H2, Hap, Hac, Hrefs⟩
  have hlpE : c0.ListenPeerUrls' = r.listenPeer := by rw [hsame]; rfl
  have hlcE : c0.ListenClientUrls' = r.listenClient := by rw [hsame]; rfl
  have hapE : c0.AdvertisePeerUrls' = r.advertisePeer := by rw [hsame]; rfl
  have hacE : c0.AdvertiseClientUrls' = r.advertiseClient := by rw [hsame]; rfl
  have hlpn : (embed.urlsSt (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).vals.listenPeer).urls ≠ [] := by
    unfold embed.urlsSt; rw [ite_eq_right hso.listenPeer]; simp
  have hlcn : (embed.urlsSt (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).vals.listenClient).urls ≠ [] := by
    unfold embed.urlsSt; rw [ite_eq_right hso.listenClient]; simp
  wp_apply wp_UpdateDefault _ (DFrac.own 1) c0 _ _ _ _ _ hlpn hlcn hso.plain hso.peer hso.client $$ [Hec Hlp Hlc Hap Hac]
    as %st ⟨Hec, Hlp, Hlc, Hap, Hac⟩
  · rw [hlpE, hlcE, hapE, hacE]
    simp only [named]
    iframe Hec Hlp Hlc Hap Hac; iframe #
  rw [hlpE, hlcE, hapE, hacE]
  try wp_auto
  -- the configuration `startEtcd` gets
  obtain ⟨c, hc⟩ : ∃ c, c = embed.defaultedCluster c0 go!"default=http://localhost:2380"
      (embed.urlsSt (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).vals.advertisePeer).urls := ⟨_, rfl⟩
  have hcfg : etcdmain.startCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) r c := ⟨c0, hsame, hc⟩
  have hdirc : c.Dir' = dir := by rw [hc, ← hdir]; change c0.Dir' = _; rw [hsame]; rfl
  have hdne : c.Dir' ≠ go!"" := by rw [hdirc, ← hdir]; exact hso.dir
  have hlgc : c.logger' = c0.logger' := by rw [hc]; rfl
  have hmuc : c.loggerMu' = c0.loggerMu' := by rw [hc]; rfl
  ihave Hec : iprop((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c) $$ [Hec]
  · rw [hc]; iexact Hec
  rw [← hlgc, ← hmuc]
  ihave #Hlgdc : embed.isLogged c $$ []
  · rw [hc, embed.isLogged_defaultedCluster]; iexact Hlgd
  clear hc
  wp_join at next with [lg dhErr]
  · rcases st with ie | _
    rotate_left
    · try wp_auto
      wp_join_done
    try wp_auto
    wp_apply wp_Error _ $$ [] as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f2]
    isplitr
    · ipureintro; rfl
    iintro %sl2 -
    try wp_auto
    wp_apply wp_Info c.logger' _ _ $$ []
    · iframe #
    try wp_auto
    wp_join_done
  try wp_auto
  rw [decide_eq_false hdne]
  try wp_auto
  icases embed.ownLoggerMu_slot $$ Hmu with ⟨Hs, Hback⟩
  wp_apply wp_GetLogger _ (DFrac.own 1) c (fun _ => iprop(emp)) $$ [Hec Hs] as ⟨Hec, Hs⟩
  · unfold embed.loggerSlot
    iframe Hec Hs
  ihave Hmu := Hback $$ [Hs]
  · unfold embed.loggerSlot; iexact Hs
  try wp_auto
  wp_apply wp_identify c.logger' c.Dir' R qc D $$ [HD] as ⟨HD, -⟩
  · rw [hdirc]; unfold etcdmain.dirTypesInit; iframe HD; iframe #
  try wp_auto
  wp_join iprop(∃ (stopped errc : Loc) (err : GoInterface), stopped_ptr ↦ stopped ∗ errc_ptr ↦ errc ∗ err_ptr ↦ err ∗ cfg_ptr ↦ p ∗
      lg_ptr ↦ c.logger' ∗
      Q (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) stopped errc err) at next with [-HΦ defer]
  · cases hM : D.hasMember
    all_goals
      simp only [etcdmain.DataDir.type, hM, hproxy, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_apply wp_String _ _ $$ [] as %f3 -
      try wp_auto
      wp_apply wp_String _ _ $$ [] as %f4 -
      try wp_auto
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f3, f4]
      isplitr
      · ipureintro; rfl
      iintro %sl3 -
      try wp_auto
      wp_apply wp_Info c.logger' _ _ $$ []
      · iframe #
      try wp_auto
      wp_apply wp_startEtcd r0 g σ0 _ r c $$ [Hec Hmu Hlp Hlc H1 H2 Hap Hac Hrefs Hdisc Hset Hgate HD Hown HF]
        as %stopped %errc %err HQ
      · unfold etcdmain.ownStart etcdmain.ownParsed etcdmain.gateLaw
        rw [hkr.1, hkr.2.2.1, hkr.2.2.2.1, hkr.2.2.2.2, hdirc]
        simp only [named]
        iframe Hec Hmu Hlp Hlc H1 H2 Hap Hac Hrefs Hdisc Hset Hgate HD Hown HF; iframe #
        ipureintro; exact ⟨⟨hso, r0, hok, hkr⟩, hcfg⟩
      try wp_auto
      wp_join_done
  iintro ⟨%stopped, %errc, %err, Hsp, Hep, Herr, Hcp, Hlp, HQ⟩
  -- three steps end the statement; what is next is the copy `etcdmain.afterStart`
  wp_pure
  wp_pure
  wp_pure
  wp_bind (App (App (Val exceptionSeq) _) _)
  have hafter := wp_afterStart cfg_ptr lg_ptr err_ptr stopped_ptr errc_ptr p c.logger' stopped errc err
  unfold etcdmain.afterStart at hafter
  iapply hafter $$ [Hsp Hep Herr Hcp Hlp HQ]
  · iframe Hsp Hep Herr Hcp Hlp HQ; iframe #
  inext
  iintro %v %hF
  exact hF.elim

end proof

end EtcdGrove
end Perennial
