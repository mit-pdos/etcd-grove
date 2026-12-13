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
theorem storage.newBackend.wp_proof
    (wp_DefaultBackendConfig : backend.DefaultBackendConfig.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_New : backend.New.spec (GF := GF) (hG := hG)) :
    storage.newBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg h P D W Pk K md Qc Qo Pr Hk
  wp_start as ⟨Hfile, Hpre, Htok⟩
  iunfold openPreR at Hpre
  icases Hpre with ⟨%Hc, #Hzl, #Hg, #Hh, Hmk, %Hvoff⟩
  -- (I-B; D67 step 1b) the opener reads nothing of the committed hook keys: its half in its own invariant
  ihave Hmk := fresh_hkcR P D W Pk K (fun i0 => md.at i0) Pr Hk $$ Hmk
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
    repeat (any_goals (first
      | (wp_apply wp_Duration as %_ -)
      | (wp_apply wp_Int as %_ -)
      | (wp_apply wp_Info $$ [$Hzl])
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | wp_if_destruct); all_goals (try wp_auto))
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
    repeat (any_goals (first
      | (wp_apply wp_Duration as %_ -)
      | (wp_apply wp_Int as %_ -)
      | (wp_apply wp_Info $$ [$Hzl])
      | (wp_apply wp_slice_literal; isplitr; · ipureintro; rfl
         iintro %_ -)
      | (wp_apply HE $$ [] as %_ - <;> try (ipureintro; exact HKs _ (by simp [serverFeatures])))
      | wp_if_destruct); all_goals (try wp_auto))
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

end proof

end EtcdGrove
end Perennial
