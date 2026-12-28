/-
The proof of `storage.OpenBackend` (`Spec/go_etcd_io/etcd/server/v3/storage/OpenBackend.lean`; until KC-16,
2026-12-02, a trust-boundary axiom, D22 S-f). `OpenBackend(cfg, hooks)` computes `cfg.BackendPath()`, starts a
goroutine that sends `newBackend(cfg, hooks)` on the unbuffered `beOpened` and waits for it (after 10 s,
`time.After`'s timer, it logs and waits again), then logs on the configuration's logger (deferred). The channel
is Perennial's handshake (`isHandshake`): the sender's `P v` is `newBackend`'s post at `v`, the receiver gives
nothing (`Q = True`); the goroutine pays `newBackend`'s thread token with its own (`wp_fork_tok_body`), and does
not panic: storage's `newBackend` has no panic (`newBackend.spec`: `backend.New`'s panic arm needs
`¬ dbOpenOk`, which is `False`). The `select` as `lock.Lock.LockWithTimeout`'s proof.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.newBackend
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.String
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Perennial.Spec.time.After
public import Perennial.Golang.Theory.Chan.Idioms.Handshake
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedStorageSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

private theorem storage.OpenBackend.wp_proofAt
    (NP : BNames → BParams → (BNames → IProp GF) → (BNames → IProp GF) → (BNames → IProp GF) →
      Loc → Data → Option Fs.Ino → (BNames → GMap GoString BktData → IProp GF) → (BNames → Data → IProp GF) → IProp GF)
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_newBackend : ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
        (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
        (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
        (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
        (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
          openPreR cfg h P D W Pk K md Pr Hk ∗ threadTok }}
        (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
      {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
          NP γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
          bFile γ (config.backendPathOf cfg.DataDir') ∗
          openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗ threadTok }}) :
    ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
      (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
      (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
      (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
        openPreR cfg h P D W Pk K md Pr Hk }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
    {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
        RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
        NP γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
        bFile γ (config.backendPathOf cfg.DataDir') ∗
        openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk }} := by
  intro _ _ cfg h P D W Pk K md Qc Qo Pr Hk
  wp_start as ⟨Hfile, Hpre⟩
  imod machineClockLb_min with #Hmclk
  iunfold openPreR at Hpre
  icases Hpre with ⟨%Hc, #Hzl, #Hg, #Hh, Hmk, %Hvoff⟩
  ihave #Hcfgp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  obtain ⟨Hdb, Hmm, HPwf, Hlim, Hdd⟩ := Hc
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamed Hcf
  wp_apply (wp_BackendPath _ _ _ Hdd) $$ [$DataDir] as -
  (try wp_auto)
  wp_apply (wp_Now _) $$ [$Hmclk] as %now -
  wp_apply chan.wp_make1 (V := GoInterface) as %ch %γ ⟨#Hch, -, Hoc⟩
  imod start_handshake (V := GoInterface) ch
    (fun v => iprop(∃ (b : Loc) (γB : BNames) (i0 : Fs.Ino),
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
      NP γB P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γB (config.backendPathOf cfg.DataDir') ∗
      openOutM (config.backendPathOf cfg.DataDir') γB P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk))
    iprop(True) γ $$ Hch Hoc with #Hhs
  (try wp_auto)
  ipersist beOpened
  wp_apply wp_fork_tok_body $$ [Hfile Hmk hooks]
  · iintro Htk
    (try wp_auto)
    wp_apply (wp_newBackend cfg h P D W Pk K md Qc Qo Pr Hk) $$ [Hfile Htk Hmk] as %b %γB %i0 ⟨Hnew, Hhk, Hbf, Hout, Htk⟩
    · iframe Hfile Htk
      iunfold openPreR
      iframe Hmk
      iframe #
      isplitr
      · ipureintro; exact ⟨Hdb, Hmm, HPwf, Hlim, Hdd⟩
      ipureintro; exact Hvoff
    wp_apply (wp_handshake_send (t := go_etcd_io.etcd.server.v3.storage.backend.Backend.ty) γ ch _ _ _)
      $$ [Hnew Hhk Hbf Hout] as -
    · iframe Hhs
      iexists b, γB, i0
      iframe Hnew Hhk Hbf Hout
      ipureintro; rfl
    (try wp_auto)
    iframe Htk
  (try wp_auto)
  wp_apply +noauto (time.After.spec_pkgInit wp_After _)
  iintro %after_ch %γafter #Hafter
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, ch, γ
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hch
    iapply handshake_receive_au γ ch _ _ _ $$ [$Hlc1 $Hlc2] Hhs []
    · itrivial
    inext
    iintro %v ⟨%b, %γB, %i0, %Hv, Hnew, Hhk, Hbf, Hout⟩
    subst Hv
    (try wp_auto)
    repeat (any_goals (first
      | (wp_apply wp_String as %_ -)
      | (wp_apply (wp_Since _) $$ [$Hmclk] as %_ -)
      | (wp_apply wp_Duration as %_ -)
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply wp_Info $$ [$Hzl])); all_goals (try wp_auto))
    iapply HΦ
    iframe Hnew Hhk Hbf Hout
  iapply BigAndL.bigAndL_singleton.2
  simp only [chan.blockingClausePre]
  iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, after_ch, γafter
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply is_bag_is_chan $$ Hafter
  iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hafter
  inext
  iintro %t -
  (try wp_auto)
  repeat (any_goals (first
    | (wp_apply wp_String as %_ -)
    | (wp_apply (wp_Since _) $$ [$Hmclk] as %_ -)
    | (wp_apply wp_Duration as %_ -)
    | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
       iintro %_ -)
    | (wp_apply wp_Info $$ [$Hzl])); all_goals (try wp_auto))
  wp_apply (wp_handshake_receive (t := go_etcd_io.etcd.server.v3.storage.backend.Backend.ty) γ ch _ _)
    $$ [$Hhs] as %v ⟨%b, %γB, %i0, %Hv, Hnew, Hhk, Hbf, Hout⟩
  subst Hv
  (try wp_auto)
  repeat (any_goals (first
    | (wp_apply wp_String as %_ -)
    | (wp_apply (wp_Since _) $$ [$Hmclk] as %_ -)
    | (wp_apply wp_Duration as %_ -)
    | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
       iintro %_ -)
    | (wp_apply wp_Info $$ [$Hzl])); all_goals (try wp_auto))
  iapply HΦ
  iframe Hnew Hhk Hbf Hout

theorem storage.OpenBackend.wp_proof
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_newBackend : storage.newBackend.spec (GF := GF) (hG := hG)) :
    storage.OpenBackend.spec (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofAt (fun γ P W Pk K b D t Pr Hk => newPostKM γ P W Pk K b D t Pr Hk)
    wp_BackendPath wp_Now wp_Since wp_After wp_String wp_Duration wp_Info wp_newBackend

/-- (I-B, W06) Proof of `storage.OpenBackend.specIn` preserving idle `rbOwnIn`. -/
theorem storage.OpenBackend.wp_proofIn
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_newBackend : storage.newBackend.specIn (GF := GF) (hG := hG)) :
    storage.OpenBackend.specIn (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofAt (fun γ P W Pk K b D t Pr Hk => newPostKMIn γ P W Pk K b D t Pr Hk)
    wp_BackendPath wp_Now wp_Since wp_After wp_String wp_Duration wp_Info wp_newBackend

/-- The goroutine and handshake pass the hook resources through unchanged.
Fix the backend parameters here so the same proof covers both hook contracts. -/
private theorem storage.OpenBackend.wp_proofGuarded
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K0 K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (wp_newBackend :
        {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
            newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
            storage.openPreRGH G cfg h P D W Pk Pkh K0 md Pr Hk ∗ threadTok }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
        {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
            RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
            newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
            bFile γ (config.backendPathOf cfg.DataDir') ∗
            openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗
            threadTok }}) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRGH G cfg h P D W Pk Pkh K0 md Pr Hk }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk }} := by
  wp_start as ⟨Hfile, Hpre⟩
  imod machineClockLb_min with #Hmclk
  iunfold openPreRGH at Hpre
  icases Hpre with ⟨%Hc, #Hzl, #Hg, #Hh, Hmk, %Hvoff⟩
  ihave #Hcfgp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  obtain ⟨Hdb, Hmm, HPwf, Hlim, Hdd⟩ := Hc
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamed Hcf
  wp_apply (wp_BackendPath _ _ _ Hdd) $$ [$DataDir] as -
  (try wp_auto)
  wp_apply (wp_Now _) $$ [$Hmclk] as %now -
  wp_apply chan.wp_make1 (V := GoInterface) as %ch %γ ⟨#Hch, -, Hoc⟩
  imod start_handshake (V := GoInterface) ch
    (fun v => iprop(∃ (b : Loc) (γB : BNames) (i0 : Fs.Ino),
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
      newPostKMGInH G γB P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γB (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γB P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk))
    iprop(True) γ $$ Hch Hoc with #Hhs
  (try wp_auto)
  ipersist beOpened
  wp_apply wp_fork_tok_body $$ [Hfile Hmk hooks]
  · iintro Htk
    (try wp_auto)
    wp_apply wp_newBackend $$ [Hfile Htk Hmk] as %b %γB %i0 ⟨Hnew, Hhk, Hbf, Hout, Htk⟩
    · iframe Hfile Htk
      iunfold openPreRGH
      iframe Hmk
      iframe #
      isplitr
      · ipureintro; exact ⟨Hdb, Hmm, HPwf, Hlim, Hdd⟩
      ipureintro; exact Hvoff
    wp_apply (wp_handshake_send (t := go_etcd_io.etcd.server.v3.storage.backend.Backend.ty) γ ch _ _ _)
      $$ [Hnew Hhk Hbf Hout] as -
    · iframe Hhs
      iexists b, γB, i0
      iframe Hnew Hhk Hbf Hout
      ipureintro; rfl
    (try wp_auto)
    iframe Htk
  (try wp_auto)
  wp_apply +noauto (time.After.spec_pkgInit wp_After _)
  iintro %after_ch %γafter #Hafter
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, ch, γ
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hch
    iapply handshake_receive_au γ ch _ _ _ $$ [$Hlc1 $Hlc2] Hhs []
    · itrivial
    inext
    iintro %v ⟨%b, %γB, %i0, %Hv, Hnew, Hhk, Hbf, Hout⟩
    subst Hv
    (try wp_auto)
    repeat (any_goals (first
      | (wp_apply wp_String as %_ -)
      | (wp_apply (wp_Since _) $$ [$Hmclk] as %_ -)
      | (wp_apply wp_Duration as %_ -)
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply wp_Info $$ [$Hzl])); all_goals (try wp_auto))
    iapply HΦ
    iframe Hnew Hhk Hbf Hout
  iapply BigAndL.bigAndL_singleton.2
  simp only [chan.blockingClausePre]
  iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, after_ch, γafter
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply is_bag_is_chan $$ Hafter
  iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hafter
  inext
  iintro %t -
  (try wp_auto)
  repeat (any_goals (first
    | (wp_apply wp_String as %_ -)
    | (wp_apply (wp_Since _) $$ [$Hmclk] as %_ -)
    | (wp_apply wp_Duration as %_ -)
    | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
       iintro %_ -)
    | (wp_apply wp_Info $$ [$Hzl])); all_goals (try wp_auto))
  wp_apply (wp_handshake_receive (t := go_etcd_io.etcd.server.v3.storage.backend.Backend.ty) γ ch _ _)
    $$ [$Hhs] as %v ⟨%b, %γB, %i0, %Hv, Hnew, Hhk, Hbf, Hout⟩
  subst Hv
  (try wp_auto)
  repeat (any_goals (first
    | (wp_apply wp_String as %_ -)
    | (wp_apply (wp_Since _) $$ [$Hmclk] as %_ -)
    | (wp_apply wp_Duration as %_ -)
    | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
       iintro %_ -)
    | (wp_apply wp_Info $$ [$Hzl])); all_goals (try wp_auto))
  iapply HΦ
  iframe Hnew Hhk Hbf Hout

/-- Guarded twin of `storage.OpenBackend.wp_proofIn` returning `newPostKMGIn G`. -/
theorem storage.OpenBackend.wp_proofInG
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_newBackend : storage.newBackend.specInG (GF := GF) (hG := hG)) :
    storage.OpenBackend.specInG (GF := GF) (hG := hG) := by
  intro _ _ G cfg h P D W Pk K md Qc Qo Pr Hk
  have openAt := storage.OpenBackend.wp_proofGuarded wp_BackendPath wp_Now wp_Since wp_After wp_String wp_Duration wp_Info
    G cfg h P D W Pk Pk K K md Qc Qo Pr Hk
  have ctor := wp_newBackend G cfg h P D W Pk K md Qc Qo Pr Hk
  cases md <;> exact openAt ctor

/-- Preserve the commit law for the post-hook predicate until its release to the live lock. -/
theorem storage.OpenBackend.wp_proofInGH
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_newBackend : storage.newBackend.specInGH (GF := GF) (hG := hG)) :
    storage.OpenBackend.specInGH (GF := GF) (hG := hG) := by
  intro _ _ G cfg h P D W Pk Pkh K md Qc Qo Pr Hk hrel
  exact storage.OpenBackend.wp_proofGuarded wp_BackendPath wp_Now wp_Since wp_After wp_String wp_Duration wp_Info
    G cfg h P D W Pk Pkh K K md Qc Qo Pr Hk
    (wp_newBackend G cfg h P D W Pk Pkh K md Qc Qo Pr Hk hrel)

/-- Preserve the constructor's commit handoff. -/
theorem storage.OpenBackend.wp_proofInGHWith
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_newBackend : storage.newBackend.specInGHWith (GF := GF) (hG := hG)) :
    storage.OpenBackend.specInGHWith (GF := GF) (hG := hG) := by
  intro _ _ G cfg h P D W Pk Pkh K md Qc Qo Pr Hk hrel K0 handoff
  exact storage.OpenBackend.wp_proofGuarded wp_BackendPath wp_Now wp_Since wp_After wp_String wp_Duration wp_Info
    G cfg h P D W Pk Pkh K0 K md Qc Qo Pr Hk
    (wp_newBackend G cfg h P D W Pk Pkh K md Qc Qo Pr Hk hrel K0 handoff)

end proof

end EtcdGrove
end Perennial
