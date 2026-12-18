/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/readTx__UnsafeRange.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeRange
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.baseReadTx__UnsafeRange
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.readTx.UnsafeRange.wp_proofG
    (hbase : backend.baseReadTx.UnsafeRange.spec (GF := GF) (hG := hG)) :
    backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b rt rtx nm rv p bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas
  wp_start as ⟨#Hb, #Hrt, Hh, #Hbk, Hk, He⟩
  unfold rtHeldFN
  icases Hh with ⟨%rt', %rd, %H, %L, #Hrt', Hrl, HR, %Hrtx, Hcr⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  obtain ⟨Hrtx, Hnn, Hnm⟩ := Hrtx
  subst Hnm
  subst Hrtx
  iunfold isBackendG at Hb
  icases Hb with ⟨%Pkh, %Sv, %HkC, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt2, %tm, %db, %lg, %h, -, #Hrt2, -, -, -, -, -, #Htm, -, -, -, -, #Hg, -, -, -, -, -, %HPwf, -⟩
  icombine Hrt Hrt2 gives %Heq
  subst Heq
  unfold crTok
  icases Hcr with ⟨⟨%rt3, %tm3, #Hrt3, #Htm3, Hown, Hrdt⟩, Hbm⟩
  icombine Hrt Hrt3 gives %Heq
  subst Heq
  icombine Htm Htm3 gives %Heq
  subst Heq
  unfold rtResAt rtRest rtCore rtIntv
  icases HR with ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs, Hcur, Hcln, Hhist, Hrtxf, Hwg, %Hfacts,
    #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩
  cases hl : rd.live
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hiv with ⟨%Hnull, -⟩
    exact absurd Hnull Hnn
  simp only [↓reduceIte]
  icases Hiv with ⟨Hlive, #Hintv, #Hwgi, Hwo⟩
  wp_apply hbase γ P W Pk b (baseOf rt) (DFrac.own sync.rfrac.half) rd.rtx rv p bk bi key
      endKey kb eb dk de limit Hnil Hsafe Hhas $$ [Hrb Hrtxf Hcm Hown Hlive $Hk $He]
    as %keys %vals ⟨Hbr, Hk, He, Hout⟩
  · isplitl [Hrb Hrtxf Hcm Hown Hlive]
    · unfold baseRd
      iexists m, Pb, cm, tm
      iframe; iframe #
      ipureintro; exact ⟨Hfacts.1, Hfacts.2.1, HPwf, Or.inr Hok⟩
    unfold isBucket; iexact Hbk
  unfold baseRd
  icases Hbr with ⟨%m', %Pb', %cm', %tm', Hrb, Hrtxf, Hcm, #Htm', Hown, -, Hlive, #Hintv', %Hwf'⟩
  icombine Htm Htm' gives %Heq
  subst Heq
  have Hok' : bksOk Pb' rv.2.bks := by
    rcases Hwf'.2.2.2 with h | h
    · cases h
    · exact h
  iapply HΦ
  iframe
  rw [hl]
  simp only [↓reduceIte]
  iframe; iframe #
  ipureintro; exact ⟨⟨Hok', Hfacts⟩, trivial, Hnn, by trivial⟩

theorem backend.readTx.UnsafeRange.wp_proof
    (hbase : backend.baseReadTx.UnsafeRange.spec (GF := GF) (hG := hG)) :
    backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b rt rtx nm rv p bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Hh, #Hbk, Hk, He⟩ HΦ
  iapply (backend.readTx.UnsafeRange.wp_proofG hbase (fun _ => iprop(True)) γ P W Pk Pr b rt rtx rv p
      bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas) $$ [Hh Hk He] HΦ
  iframe Hpkg Hrt Hh Hbk Hk He
  iapply isBackendG_of_true $$ Hb

/-- (I-B; D67 step 1c) Guarded batch lock's holder's read. -/
theorem backend.readTx.UnsafeRange.wp_proofBLG
    (hbase : backend.baseReadTx.UnsafeRange.spec (GF := GF) (hG := hG)) :
    backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b rt rtx nm rv bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas
  wp_start as ⟨#Hb, #Hrt, Hh, #Hbk, Hk, He⟩
  unfold rtHeldBLN rtPhB
  icases Hh with ⟨%rt', %tm', #Hrt', ⟨%m, %Pb, %cm, Hrb, Hcm, Hrtxf, Hlive, #Hintv, Hhkc, %Hf⟩, #Htm', Hown, Hinm⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  iunfold isBackendG at Hb
  icases Hb with ⟨%Pkh, %Sv, %HkC, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt2, %tm, %db, %lg, %h, -, #Hrt2, -, -, -, -, -, #Htm, -, -, -, -, #Hg, -, -, -, -, -, %HPwf, -⟩
  icombine Hrt Hrt2 gives %Heq
  subst Heq
  icombine Htm Htm' gives %Heq
  subst Heq
  wp_apply hbase γ P W Pk b (baseOf rt) (DFrac.own (1 : Qp).half) rtx rv (1 : Qp).half.half bk bi key
      endKey kb eb dk de limit Hnil Hsafe Hhas $$ [Hrb Hrtxf Hcm Hown Hlive $Hk $He]
    as %keys %vals ⟨Hbr, Hk, He, Hout⟩
  · isplitl [Hrb Hrtxf Hcm Hown Hlive]
    · unfold baseRd
      iexists m, Pb, cm, tm
      iframe; iframe #
      ipureintro; exact ⟨Hf.2.1, Hf.2.2.1, HPwf, Or.inr Hf.1⟩
    unfold isBucket; iexact Hbk
  unfold baseRd
  icases Hbr with ⟨%m', %Pb', %cm', %tm2, Hrb, Hrtxf, Hcm, #Htm2, Hown, -, Hlive, #Hintv', %Hwf'⟩
  icombine Htm Htm2 gives %Heq
  subst Heq
  have Hok' : bksOk Pb' rv.2.bks := by
    rcases Hwf'.2.2.2 with h | h
    · cases h
    · exact h
  iapply HΦ
  iframe
  iframe #
  ipureintro; exact ⟨Hok', Hwf'.1, Hwf'.2.1, Hf.2.2.2⟩

/-- (I-B; D67 step 1c) The batch lock's holder's read, over `baseReadTx.UnsafeRange` as the held read's. -/
theorem backend.readTx.UnsafeRange.wp_proofBL
    (hbase : backend.baseReadTx.UnsafeRange.spec (GF := GF) (hG := hG)) :
    backend.readTx.UnsafeRange.specBL (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b rt rtx nm rv bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Hh, #Hbk, Hk, He⟩ HΦ
  iapply (backend.readTx.UnsafeRange.wp_proofBLG hbase (fun _ => iprop(True)) γ P W Pk Pr b rt rtx rv
      bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas) $$ [Hh Hk He] HΦ
  iframe Hpkg Hrt Hh Hbk Hk He
  iapply isBackendG_of_true $$ Hb


end proof

end EtcdGrove
end Perennial
