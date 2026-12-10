/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalWalRecordE.lean`, over the protobuf model's
code (#37 stage S3c2; a trust-boundary axiom from 2026-11-14 to 2026-12-03, #37 7361624251): as
`UnmarshalWalRecord.lean`, through `proto.modelUnmarshalRecord`; a failure's error is the model's fresh
`*pbcodec.Error`, a leaf pointer error without an `Is` method (`pbcodecError_leaf`), and `t` is `io.EOF`'s
`*errors.errorString` (`isPkgInit io`), so the error is not `t` by its type and `errors.Is` on it answers
`false` at `t` and returns at every pointer target (`errTreeNot_leaf`, `errTreeTerm_leaf`).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalWalRecordE
public import Spec.google_golang_org.protobuf.proto.modelUnmarshalRecord
public import Proof.google_golang_org.protobuf.proto.UnmarshalWalRecordLemmas
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]
variable [_root_.Perennial.errors.Assumptions]

theorem proto.UnmarshalWalRecordE.wp_proof
    (wp_mu : proto.modelUnmarshalRecord.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalWalRecordE.spec (GF := GF) (hG := hG) := by
  intro b bs dq l t u
  simp only [pbRecordC_blank]
  wp_start as ⟨Hb, Hl, #Ht, #Hu⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #HI := _root_.Perennial.io.isInit_access $$ Hio
  icases HI with ⟨-, -, -, -, #HE1, #HU1, -⟩
  iunfold _root_.Perennial.errors.newVar at HE1 HU1
  icases HE1 with ⟨%x1, #Hx1, -⟩
  icases HU1 with ⟨%x2, #Hx2, -⟩
  icombine Ht Hx1 gives %ht
  icombine Hu Hx2 gives %hu
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_mu _ l _ b dq bs rfl rfl rfl rfl rfl (Or.inr rfl)) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
  iapply HΦ
  iframe Hb
  cases hc : recDecodeC bs with
  | none =>
    icases Hr with ⟨%e, %Herr, -⟩
    subst Herr
    obtain ⟨hp, hleaf, hIs⟩ := pbcodecError_leaf e
    have hne : interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e ≠ t := by
      rw [ht]; exact pbcodecError_ne_errorString e x1
    have hneU : interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e ≠ u := by
      rw [hu]; exact pbcodecError_ne_errorString e x2
    have htp : ∀ tii, t = interface.ok tii → _root_.Perennial.errors.IsPointerError tii := by
      intro tii h; rw [ht] at h; cases h; exact ⟨_, x1, rfl, rfl⟩
    iright
    isplitr
    · ipureintro
      refine ⟨by simp [interface.mkOk], recDecodeC_none_uFail bs ?_ hc, ?_⟩
      · have := Hlen.1; word
      · show recDecode bs = none
        unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl
    isplitr
    · iapply (errIsNot_of_tree _ t htp) $$ Herrs
      iapply (errTreeNot_leaf _ t hp hleaf hIs hne)
    isplitr
    · iapply (errIsTerm_of_tree _) $$ Herrs
      iapply (errTreeTerm_leaf _ hp hleaf hIs)
    · iapply (errTreeNot_leaf _ u hp hleaf hIs hneU)
  | some c =>
    icases Hr with ⟨%Herr, Hm⟩
    ileft
    iexists c.model
    isplitr
    · ipureintro
      refine ⟨Herr, ?_⟩
      show recDecode bs = some c.model
      unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl
    iapply recOwnC_ownRec l c
    iexact Hm

end proof

end EtcdGrove
end Perennial
