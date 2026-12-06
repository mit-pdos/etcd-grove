/-
Lean-first (no Rocq counterpart).

The proof of `server.view`: `s.db.View(fn)` (B2, `DB.View.spec` at `nc = true`) over the read LP
(`srvRead.law`), with the operations' slice and the snapshot level framed into the read update's commit
(`readAUOf_frame`), so that they come back on `View`'s error arm too, where the returned update is
committed by the server itself (`readAUOf_self`: the cell back). `fn` raises the read (`srvRaise.law`,
with `View`'s synced mark), learns `valsNE` of the data read (`srvVals.law`) and runs `runOp` on each
operation over its half of the transaction (`ResRel`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__view
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__runOp
public import Spec.go_etcd_io.bbolt.DB__View
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvTxLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem server.view.wp_proof
    (hView : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.View.spec (GF := GF) (hG := hG))
    (wp_runOp : server.runOp.spec (GF := GF) (hG := hG))
    (hRead : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRead.law (GF := GF) (hG := hG))
    (hRaise : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRaise.law (GF := GF) (hG := hG))
    (hVals : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvVals.law (GF := GF) (hG := hG)) :
    server.view.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s g sn c q tok opsl ops dq h3 hok
  wp_start as ⟨Hs, #Hsnap, Hlp, Hcall, Hops, Htt⟩
  icases Hcall with ⟨%τc, #Hcall⟩
  unfold srvShare
  icases Hs with ⟨%db, Hdb, #Hbolt, #Hgen, Hcell, Hkey, %Rk, %dirk, %jk, %γs, #Hsa⟩
  ihave #Hgen' := Hgen
  unfold srvGenCtx
  icases Hgen' with ⟨#Hsrv, #Hlog, #Hclk, %hγ, -, -⟩
  icases (threadTokFrom_lend12 h3).1 $$ Htt with ⟨H1, H2, H3⟩
  ihave Hau := hRead g sn c q.half tok τc hγ.1 $$ [$Hsrv $Hlog $Hclk $Hcell $Hlp $Hcall]
  ihave Hau := readAUOf_frame c.γ _ iprop(opsl ↦*{dq} ops ∗ levelTok 2 ∗ ghostVar sn.key q.half false)
    $$ [$Hau $Hops $H2 $Hkey]
  ihave H1 : levelTok c.γ.lvl $$ [H1]
  · rw [hγ.2]; iexact H1
  try wp_auto
  wp_apply (hView true db c.γ _
      (fun Dν => iprop(readPost sn g c q.half tok Dν ∗
        (opsl ↦*{dq} ops ∗ levelTok 2 ∗ ghostVar sn.key q.half false)))
      (fun err => iprop(⌜err = GoInterface.nil⌝ ∗ srvCell sn q.half (.live c) ∗ opsl ↦*{dq} ops ∗
        levelTok 2 ∗ ghostVar sn.key q.half false ∗ ∃ (rsl : GoSlice) (rs : List ResA), rs_ptr ↦ rsl ∗
          resultsOwn (DFrac.own 1) rsl rs ∗
          (⌜txnGood cOK ops rs⌝ → knownEv tok ⟨false, ops, false⟩ rs))))
    $$ [$Hbolt $H1 $Hau s ops rs] as %err ⟨H1, Hr⟩
  · iintro %tx %D %ν #Htxdb Htx ⟨HP, Hops, H2, Hkey⟩ #Hsyn
    unfold readPost
    icases HP with ⟨Hcell, %es0, %τ, #Hlb, #Hτ, %hD⟩
    try wp_auto
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    ihave Hraise := hRaise g sn c q.half (es0 ++ [Ev.read tok τ]) ν
      (by rw [nCommits_snoc_read]; exact hD.2) $$ [$Hsrv $Hlog $Hcell $Hlb $Hsyn]
    imod Hraise $$ Hnc with ⟨Hnc, Hcell, #Hdur⟩
    ihave Hv := hVals g sn c q.half (es0 ++ [Ev.read tok τ]) $$ [$Hsrv $Hlog $Hcell $Hlb]
    imod Hv $$ Hnc with ⟨Hnc, Hcell, %hv⟩
    rw [stEnd_snoc_read, ← hD.1] at hv
    imodintro
    iframe Hnc
    ihave %Hlo := ownSlice_len $$ Hops
    ihave HI : (∃ (j : w64) (o0 : EOp) (rsl : GoSlice) (xs : List EResult) (rsA : List ResA),
        "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ o0 ∗ "rs" ∷ rs_ptr ↦ rsl ∗
        "Hrs" ∷ rsl ↦* xs ∗
        "Hxs" ∷ ([∗list] r;ra ∈ xs;rsA, resOwn (DFrac.own 1) r ra) ∗
        "Hrcap" ∷ ownSliceCap EResult rsl (DFrac.own 1) ∗
        "%Hrel" ∷ ⌜ResRel false D (ops.take (sint.nat j)) rsA⌝ ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z opsl.len⌝ : IProp GF) $$ [i op rs]
    · iexists W64 0, _, _, [], []
      iframe
      rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      isplitl; · iapply ownSlice_nil
      isplitr; · iapply BigSepL2.bigSepL2_nil.2; iempintro
      isplitl; · iapply ownSliceCap_nil
      ipureintro; exact ⟨ResRel_nil false D, by word⟩
    wp_for HI
    by_cases Hif : sint.Z j < sint.Z opsl.len
    · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
      (try wp_auto); cleanup_bool_decide
      have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z opsl.len := ⟨Hj.1, Hif⟩
      try simp only [Hb', _root_.and_self, ↓reduceIte]
      list_elem ops (sint.nat j) as o
      wp_apply wp_load_slice_index opsl (sint.Z j) ops _ o Hj.1 $$ [Hops] as Hops
      · iframe; ipureintro; exact Ho_lookup
      try wp_auto
      have hoo := hok o (List.mem_of_getElem? Ho_lookup)
      wp_apply wp_runOp s tx c.γ (1 : Qp).half (bbolt.TxView.ro D) false o sn q.half hoo hoo.2.2.2.2.2 rfl
        (fun h => by cases h) (fun _ => rfl) hv $$ [$Hsnap $Htx $H2 Hkey]
        as %r ⟨H2, Hrd, %T', %rA, Htx, Hr, %hT'⟩
      · unfold srvRd; iexists Rk, dirk, jk, γs; iframe Hsa Hkey
      iunfold srvRd at Hrd
      icases Hrd with ⟨%R', %d', %j', %γ', -, Hkey⟩
      obtain ⟨-, -, -, hTT, -, hrA⟩ := hT'
      rw [hTT rfl]
      try wp_auto
      wp_apply wp_slice_literal (V := EResult) [r]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hrs $Hrcap $Hsl2] as %rsl' ⟨Hrs, Hrcap, -⟩
      try wp_auto
      ihave Hxs : ([∗list] x;y ∈ xs ++ [r];rsA ++ [rA], resOwn (DFrac.own 1) x y) $$ [Hxs Hr]
      · iapply BigSepL2.bigSepL2_snoc.2
        iframe
      wp_for_post
      iframe
      iexists j + W64 1, o, rsl', xs ++ [r], rsA ++ [rA]
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Ho_lookup]
      simp only [Option.toList_some]
      iframe
      ipureintro
      refine ⟨ResRel_snoc false o rA D _ rsA Hrel ?_, by word⟩
      rw [runOpsA_ro_fst D _ (fun o' ho' => hok o' (List.mem_of_mem_take ho'))]
      exact hrA
    · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have hall : ops.take (sint.nat j) = ops := List.take_of_length_le (by word)
      rw [hall] at Hrel
      iexists GoInterface.nil
      isplitr; · ipureintro; rfl
      iframe
      isplitr; · ipureintro; rfl
      iexists rsA
      iframe
      isplitl
      · unfold resultsOwn
        iexists xs
        iframe
      iintro %hgood
      unfold knownEv
      iexists es0 ++ [Ev.read tok τ], τ
      iframe Hdur Hτ
      ipureintro
      refine ⟨es0, ?_, rfl⟩
      unfold runTxnA
      rw [← hD.1]
      exact ResRel_good false D ops rsA Hrel hgood.2.2
  icases Hr with (⟨%Herr, Hcell, Hops, H2, Hkey, %rsl, %rs, Hrs, Hres, Hgood⟩ | ⟨%Herr, -, Hau⟩)
  · subst Herr
    try simp only [codeOK, codeErr]
    try wp_auto
    iapply HΦ
    isplitl [Hdb Hcell Hkey]
    · try unfold srvShare
      iexists db
      iframe Hdb Hbolt Hgen Hcell Hkey
      iexists Rk, dirk, jk, γs; iexact Hsa
    ihave H1 : levelTok 1 $$ [H1]
    · rw [← hγ.2]; iexact H1
    isplitl [H1 H2 H3]
    · iapply (threadTokFrom_lend12 h3).2
      iframe
    iframe Hops
    iexists rs
    iframe
  · try simp only [codeOK, codeErr]
    try wp_auto
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    ihave Hself := readAUOf_self c.γ _ $$ Hau
    imod Hself $$ Hnc with ⟨Hnc, %Dν, Hcell, Hops, H2, Hkey⟩
    unfold readPost
    icases Hcell with ⟨Hcell, -⟩
    imodintro
    iframe Hnc
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    isplitl [Hdb Hcell Hkey]
    · try unfold srvShare
      iexists db
      iframe Hdb Hbolt Hgen Hcell Hkey
      iexists Rk, dirk, jk, γs; iexact Hsa
    isplitl [H1 H2 H3]
    · ihave H1 : levelTok 1 $$ [H1]
      · rw [← hγ.2]; iexact H1
      iapply (threadTokFrom_lend12 h3).2
      iframe
    iframe Hops
    iexists []
    isplitl
    · unfold resultsOwn
      iexists []
      isplitl; · iapply ownSlice_nil
      iapply BigSepL2.bigSepL2_nil.2; iempintro
    iintro %hgood
    exact absurd hgood.1 (by decide)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
