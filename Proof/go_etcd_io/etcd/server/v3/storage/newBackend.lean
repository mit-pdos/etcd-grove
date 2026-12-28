/-
The proof of storage's `newBackend` (`Spec/go_etcd_io/etcd/server/v3/storage/newBackend.lean`): the backend
configuration built field by field over `DefaultBackendConfig`'s, then `backend.New`, whose panic arm
(`¬ dbOpenOk`) is `False`. Lean-first (no Rocq counterpart); KC-16, 2026-12-02.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.newBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.New
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.DefaultBackendConfig
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Int
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedStorageSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage

/-- A positive quota's `q + q/10` (`int64`), when at most `2^46` as an integer, is an mmap size bbolt
takes (`openMmapOk`). -/
theorem newBackend_mmap_le (q : w64) (h0 : sint.Z (W64 0) < sint.Z q)
    (h : sint.Z q + sint.Z q / 10 ≤ 2 ^ 46) :
    sint.Z (q + BitVec.sdiv q (W64 10)) ≤ 0xFFFFFFFFFFFF := by
  have hm : q.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by word)
  have hs : BitVec.sdiv q (W64 10) = q / (10 : w64) := by
    simp only [W64]
    unfold BitVec.sdiv
    rw [hm, show (BitVec.ofInt 64 10).msb = false from rfl]
    rfl
  have hd : sint.Z (BitVec.sdiv q (W64 10)) = sint.Z q / 10 := by
    rw [hs]; word_p
  have hq : sint.Z (W64 0) = 0 := rfl
  word

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

set_option maxHeartbeats 8000000 in
private theorem storage.newBackend.wp_proofAt
    (NP : BNames → BParams → (BNames → IProp GF) → (BNames → IProp GF) → (BNames → IProp GF) →
      Loc → Data → Option Fs.Ino → (BNames → GMap GoString BktData → IProp GF) → (BNames → Data → IProp GF) → IProp GF)
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
        (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
        (D : Data) (W Pk K : BNames → IProp GF)
        (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
        (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
          zapLoggerOrNil cfg.Logger' ∗
          newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
          ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
            sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
          hooksOk P W Pk cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
            kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
          threadTok }}
        (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.New)) (Val #cfg))
      {{ (r : val), RET r;
          (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
            ⌜r = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗ NP γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗
              hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
              newOutM cfg.Path' γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
          ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}) :
    ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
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
        openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗ threadTok }} := by
  intro _ _ cfg h P D W Pk K md Qc Qo Pr Hk
  wp_start as ⟨Hfile, Hpre, Htok⟩
  iunfold openPreR at Hpre
  icases Hpre with ⟨%Hc, #Hzl, #Hg, #Hh, Hmk, %Hvoff⟩
  obtain ⟨Hdb, ⟨Hmm, Hml⟩, HPwf, Hlim, Hdd⟩ := Hc
  ihave #Hbk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hcfgp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamed Hcf
  wp_apply wp_DefaultBackendConfig as %bc %Hbc
  obtain ⟨hbi, hbl, hms, hlgc, hpath, hhooks, hmlk, hnf, hnbd, htmo⟩ := Hbc
  (try wp_auto)
  wp_apply (wp_BackendPath _ _ _ Hdd) $$ [$DataDir] as -
  (try wp_auto)
  icases Hg with (%Hn | Hfg)
  · rw [Hn]
    -- `repeat'` steps each path until it is stuck (at `backend.New`), and tries the steps on a
    -- stuck path once, not again on every round; the rare calls go last (a failing `wp_apply` costs
    -- ~0.1s here). Build performance 2026-12-16: 308s -> 88s of CPU for the file.
    repeat' ((first
      | wp_if_destruct
      | (wp_apply wp_Info $$ [$Hzl])
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply wp_Int as %_ -)
      | (wp_apply wp_Duration as %_ -)); all_goals (try wp_auto))
    all_goals
      wp_apply (wp_New _ P D W Pk K md Qc Qo Pr Hk) $$ [Hfile Htok Hmk] as %r Hr
      · iframe Hfile Htok Hmk
        isplitr
        · iapply zapLoggerOk_orNil; iexact Hzl
        isplitr
        · ipureintro
          refine ⟨HPwf, ?_, Hml, htmo, ?_⟩
          · rw [Hlim]; unfold openLimit
            simp only [*, ↓reduceIte]
          · first
              | (rw [hms]; decide)
              | (rcases Hmm with Hq | Hq | Hq
                 · word
                 · word
                 · exact newBackend_mmap_le _ (by assumption) Hq)
        isplitr
        · iexact Hh
        ipureintro; exact Hvoff
      icases Hr with (⟨%b, %γB, %i0, %Hr, Hnew, Hhk, Hbf, Htok, Hout⟩ | %Hpan)
      rotate_left
      · exact absurd trivial Hpan.1
      subst Hr
      (try wp_auto)
      iapply HΦ
      iframe Hnew Hhk Hbf Htok
      iunfold newOutM at Hout
      iunfold openOutM
      iexact Hout
  · iunfold isFeatureGate at Hfg
    icases Hfg with ⟨%fi, %Kf, %Hfi, ⟨%HKs, -⟩, #HE, -⟩
    rw [Hfi]
    repeat' ((first
      | wp_if_destruct
      | (wp_apply wp_Info $$ [$Hzl])
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply HE $$ [] as %_ - <;> try (ipureintro; exact HKs _ (by simp [serverFeatures])))
      | (wp_apply wp_Int as %_ -)
      | (wp_apply wp_Duration as %_ -)); all_goals (try wp_auto))
    all_goals
      wp_apply (wp_New _ P D W Pk K md Qc Qo Pr Hk) $$ [Hfile Htok Hmk] as %r Hr
      · iframe Hfile Htok Hmk
        isplitr
        · iapply zapLoggerOk_orNil; iexact Hzl
        isplitr
        · ipureintro
          refine ⟨HPwf, ?_, Hml, htmo, ?_⟩
          · rw [Hlim]; unfold openLimit
            simp only [*, ↓reduceIte]
          · first
              | (rw [hms]; decide)
              | (rcases Hmm with Hq | Hq | Hq
                 · word
                 · word
                 · exact newBackend_mmap_le _ (by assumption) Hq)
        isplitr
        · iexact Hh
        ipureintro; exact Hvoff
      icases Hr with (⟨%b, %γB, %i0, %Hr, Hnew, Hhk, Hbf, Htok, Hout⟩ | %Hpan)
      rotate_left
      · exact absurd trivial Hpan.1
      subst Hr
      (try wp_auto)
      iapply HΦ
      iframe Hnew Hhk Hbf Htok
      iunfold newOutM at Hout
      iunfold openOutM
      iexact Hout

theorem storage.newBackend.wp_proof
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : backend.New.spec (GF := GF) (hG := hG)) :
    storage.newBackend.spec (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofAt (fun γ P W Pk K b D t Pr Hk => newPostKM γ P W Pk K b D t Pr Hk)
    wp_DefaultBackendConfig wp_BackendPath wp_Info wp_Int wp_Duration wp_New

/-- (I-B, W06) Proof of `storage.newBackend.specIn` preserving idle `rbOwnIn`. -/
theorem storage.newBackend.wp_proofIn
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : backend.New.specIn (GF := GF) (hG := hG)) :
    storage.newBackend.specIn (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofAt (fun γ P W Pk K b D t Pr Hk => newPostKMIn γ P W Pk K b D t Pr Hk)
    wp_DefaultBackendConfig wp_BackendPath wp_Info wp_Int wp_Duration wp_New

set_option maxHeartbeats 8000000 in
/-- The configuration code passes the hook resources through unchanged.
Fix the backend parameters here so the same proof covers both hook contracts. -/
private theorem storage.newBackend.wp_proofGuarded
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K0 K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (wp_New : ∀ (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig),
        {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
            zapLoggerOrNil cfg.Logger' ∗
            newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
            ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
              sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
            hooksOkGH G P W Pk Pkh cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
            (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
              W γ ∗ Pk γ ∗ K0 γ ∗ kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
              G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
            threadTok }}
          (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.New)) (Val #cfg))
        {{ (r : val), RET r;
            (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
              ⌜r = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
              newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
              bFile γ cfg.Path' ∗ threadTok ∗
              newOutMH cfg.Path' γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
            ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRGH G cfg h P D W Pk Pkh K0 md Pr Hk ∗ threadTok }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗
      threadTok }} := by
  wp_start as ⟨Hfile, Hpre, Htok⟩
  iunfold openPreRGH at Hpre
  icases Hpre with ⟨%Hc, #Hzl, #Hg, #Hh, Hmk, %Hvoff⟩
  obtain ⟨Hdb, ⟨Hmm, Hml⟩, HPwf, Hlim, Hdd⟩ := Hc
  ihave #Hbk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hcfgp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamed Hcf
  wp_apply wp_DefaultBackendConfig as %bc %Hbc
  obtain ⟨hbi, hbl, hms, hlgc, hpath, hhooks, hmlk, hnf, hnbd, htmo⟩ := Hbc
  (try wp_auto)
  wp_apply (wp_BackendPath _ _ _ Hdd) $$ [$DataDir] as -
  (try wp_auto)
  icases Hg with (%Hn | Hfg)
  · rw [Hn]
    repeat' ((first
      | wp_if_destruct
      | (wp_apply wp_Info $$ [$Hzl])
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply wp_Int as %_ -)
      | (wp_apply wp_Duration as %_ -)); all_goals (try wp_auto))
    all_goals
      wp_apply (wp_New _) $$ [Hfile Htok Hmk] as %r Hr
      · iframe Hfile Htok Hmk
        isplitr
        · iapply zapLoggerOk_orNil; iexact Hzl
        isplitr
        · ipureintro
          refine ⟨HPwf, ?_, Hml, htmo, ?_⟩
          · rw [Hlim]; unfold openLimit
            simp only [*, ↓reduceIte]
          · first
              | (rw [hms]; decide)
              | (rcases Hmm with Hq | Hq | Hq
                 · word
                 · word
                 · exact newBackend_mmap_le _ (by assumption) Hq)
        isplitr
        · iexact Hh
        ipureintro; exact Hvoff
      icases Hr with (⟨%b, %γB, %i0, %Hr, Hnew, Hhk, Hbf, Htok, Hout⟩ | %Hpan)
      rotate_left
      · exact absurd trivial Hpan.1
      subst Hr
      (try wp_auto)
      iapply HΦ
      iframe Hnew Hhk Hbf Htok
      iunfold newOutMH at Hout
      iunfold openOutMH
      iexact Hout
  · iunfold isFeatureGate at Hfg
    icases Hfg with ⟨%fi, %Kf, %Hfi, ⟨%HKs, -⟩, #HE, -⟩
    rw [Hfi]
    repeat' ((first
      | wp_if_destruct
      | (wp_apply wp_Info $$ [$Hzl])
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply HE $$ [] as %_ - <;> try (ipureintro; exact HKs _ (by simp [serverFeatures])))
      | (wp_apply wp_Int as %_ -)
      | (wp_apply wp_Duration as %_ -)); all_goals (try wp_auto))
    all_goals
      wp_apply (wp_New _) $$ [Hfile Htok Hmk] as %r Hr
      · iframe Hfile Htok Hmk
        isplitr
        · iapply zapLoggerOk_orNil; iexact Hzl
        isplitr
        · ipureintro
          refine ⟨HPwf, ?_, Hml, htmo, ?_⟩
          · rw [Hlim]; unfold openLimit
            simp only [*, ↓reduceIte]
          · first
              | (rw [hms]; decide)
              | (rcases Hmm with Hq | Hq | Hq
                 · word
                 · word
                 · exact newBackend_mmap_le _ (by assumption) Hq)
        isplitr
        · iexact Hh
        ipureintro; exact Hvoff
      icases Hr with (⟨%b, %γB, %i0, %Hr, Hnew, Hhk, Hbf, Htok, Hout⟩ | %Hpan)
      rotate_left
      · exact absurd trivial Hpan.1
      subst Hr
      (try wp_auto)
      iapply HΦ
      iframe Hnew Hhk Hbf Htok
      iunfold newOutMH at Hout
      iunfold openOutMH
      iexact Hout

/-- Guarded twin of `storage.newBackend.wp_proofIn` returning `newPostKMGIn G`. -/
theorem storage.newBackend.wp_proofInG
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : backend.New.specInG (GF := GF) (hG := hG)) :
    storage.newBackend.specInG (GF := GF) (hG := hG) := by
  intro _ _ G cfg h P D W Pk K md Qc Qo Pr Hk
  have openAt := storage.newBackend.wp_proofGuarded wp_DefaultBackendConfig wp_BackendPath wp_Info wp_Int wp_Duration
    G cfg h P D W Pk Pk K K md Qc Qo Pr Hk
  have ctor := fun c => wp_New G c P D W Pk K md Qc Qo Pr Hk
  cases md <;> exact openAt ctor

/-- Preserve the commit law for the post-hook predicate until its release to the live lock. -/
theorem storage.newBackend.wp_proofInGH
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : backend.New.specInGH (GF := GF) (hG := hG)) :
    storage.newBackend.specInGH (GF := GF) (hG := hG) := by
  intro _ _ G cfg h P D W Pk Pkh K md Qc Qo Pr Hk hrel
  exact storage.newBackend.wp_proofGuarded wp_DefaultBackendConfig wp_BackendPath wp_Info wp_Int wp_Duration
    G cfg h P D W Pk Pkh K K md Qc Qo Pr Hk
    (fun c => wp_New G c P D W Pk Pkh K md Qc Qo Pr Hk hrel)

/-- Preserve the constructor's commit handoff. -/
theorem storage.newBackend.wp_proofInGHWith
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : backend.New.specInGHWith (GF := GF) (hG := hG)) :
    storage.newBackend.specInGHWith (GF := GF) (hG := hG) := by
  intro _ _ G cfg h P D W Pk Pkh K md Qc Qo Pr Hk hrel K0 handoff
  exact storage.newBackend.wp_proofGuarded wp_DefaultBackendConfig wp_BackendPath wp_Info wp_Int wp_Duration
    G cfg h P D W Pk Pkh K0 K md Qc Qo Pr Hk
    (fun c => wp_New G c P D W Pk Pkh K md Qc Qo Pr Hk hrel K0 handoff)

end proof

end EtcdGrove
end Perennial
