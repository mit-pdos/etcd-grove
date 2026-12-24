/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__unsafeBegin.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__unsafeBegin
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Fatal
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Proof.go_uber_org.zap.zapcore.ErrEncodable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (S3e) bbolt's canonical spec in the backend's vocabulary, at `theFs` (until then the
`_kv` spec `DB.Begin_kv`). -/
private theorem bbolt.kvGlue_DB__Begin_kv (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) :
  ∀ (db : Loc) (γv : VDB) (γ : DBNames) (D : backend.Data) (w : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownDBN db γv γ D ∗ (if w then wrTok γ else threadTok) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #w))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err); ownDBN db γv γ D ∗ isDB db γ ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err ∗ (if w then wrTok γ else threadTok)) ∨
       (⌜err = GoInterface.nil⌝ ∗ backend.txDB tx γ db ∗
        (if w then ownWTx tx γ D D else txLive tx γ 1 (bbolt.TxView.ro D) ∗ rdRest γ))) }} := by
  intro db γv γ D w
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownDBN, onFs_none hfs]
    iintro %Φ ⟨-, ⟨%gd, -, -, -, H⟩, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.isDB, backend.txLive, backend.ownWTx, backend.ownWTxG,
      backend.txDB, onFs_some hfs]
    cases w <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · iintro %Φ ⟨-, Hown, Htok⟩ HΦ
      icases ownDBN_acc db γv γ D $$ Hown with ⟨#Hdb, %hl, Hs, Hrest⟩
      have hl0 := hl.1
      icases rdRest_split γ hl0 $$ Htok with ⟨Htok, Hrr⟩
      ihave Hau := backend.boltState_read_au_q γ (1 : Qp).half D $$ Hs
      ihave Hau := bbolt.readAU_of_unversioned γ _ $$ Hau
      have h' := h false db γ false (fun p => iprop(bbolt.boltState γ (1 : Qp).half D ∗ ⌜p.1 = D⌝)) 1 false false false
      simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
      iapply wp_fupd
      wp_apply h' $$ [$Hdb $Htok $Hau] as %tx %err Hr
      icases Hr with (⟨%He, #Htd, %D', Htx, %ν, ⟨Hs, %HD⟩, -⟩ | ⟨%He, #Hee, Htok, Hau⟩)
      · subst HD
        imodintro
        ihave Hown := Hrest $$ %_ Hs
        iapply HΦ; iframe Hown Hdb
        iright; isplitr; · ipureintro; exact He
        iframe Htd Htx Hrr
      · imod (backend.boltStateV_au_back_q γ (1 : Qp).half D) $$ Hau with Hs
        ihave Htok := rdRest_join γ $$ [$Htok $Hrr]
        imodintro
        ihave Hown := Hrest $$ %_ Hs
        iapply HΦ; iframe Hown Hdb
        ileft; iframe Htok; isplitr; (ipureintro; exact He.1)
        iapply zapcore.errEncodable_of_storage $$ Hee
    · simp only [backend.wrTok, backend.wTxWr, onFs_some hfs]
      iintro %Φ ⟨-, Hown, Hwr⟩ HΦ
      icases ownDBN_acc db γv γ D $$ Hown with ⟨#Hdb, %hl, Hs, Hrest⟩
      have h' := h false db γ true (fun _ => iprop(emp)) 1 false false false
      simp only [↓reduceIte, Bool.false_eq_true] at h'
      rw [← bbolt.boltWr_eq_M] at h'
      wp_apply h' $$ [$Hdb $Hwr] as %tx %err Hr
      icases Hr with (⟨%He, #Htd, %D', Htx, #Hw, -⟩ | ⟨%He, #Hee, Hwr, -, -⟩)
      · icases persistent_entails_right (bbolt.boltTx_base tx γ 1 (1 : Qp).half (TxView.wr D') D) $$ [Htx Hs]
          with ⟨%Hb, Htx, Hs⟩
        · iframe Htx Hs
        have HD : D' = D := Hb rfl
        subst HD
        ihave Hown := Hrest $$ %_ Hs
        iapply HΦ; iframe Hown Hdb
        iright; isplitr; · ipureintro; exact He
        iframe Htd
        iexists (fun _ => 0)
        rw [← wView_wr]
        iframe Htx Hw
      · ihave Hown := Hrest $$ %_ Hs
        iapply HΦ; iframe Hown Hdb
        ileft; iframe Hwr; isplitr; (ipureintro; exact He.1)
        iapply zapcore.errEncodable_of_storage $$ Hee

theorem backend.backend.unsafeBegin.wp_proof
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG)) :
    backend.backend.unsafeBegin.spec (GF := GF) (hG := hG) := by
  replace hBegin := bbolt.kvGlue_DB__Begin_kv hBegin
  intro γv γd b db q D w
  wp_start as ⟨#Hb, Hdb, Hown, Hwr⟩
  unfold beginCtx
  icases Hb with ⟨%lg, #Hlg, #Hlgn, #-⟩
  wp_auto
  wp_apply (hBegin db γv γd D w) $$ [$Hown $Hwr] as %tx %err ⟨Hown, #Hisdb, Hr⟩
  icases Hr with (⟨%Herr, #Hee, -⟩ | ⟨%Herr, #Htxdb, Htx⟩)
  · rcases err with ei | _
    · wp_auto
      wp_apply hError as %f %hf
      wp_apply wp_slice_literal
      try (isplitr; (ipureintro; rfl))
      try iintro %_ ⟨Hfs, -⟩
      try wp_auto
      wp_apply hFatal lg $$ [Hfs] as %v Hf
      · iframe Hlgn
        subst hf
        zap_fields_ok Hfs
      iexfalso
      iexact Hf
    · exact absurd rfl Herr
  · subst Herr
    wp_auto
    iapply HΦ
    iframe
    iframe #

end proof

end EtcdGrove
end Perennial
