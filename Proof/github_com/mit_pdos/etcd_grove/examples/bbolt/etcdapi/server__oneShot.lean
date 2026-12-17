/-
Lean-first (no Rocq counterpart).

The proof of `server.oneShot`: `s.db.Begin(w)` (`DB.Begin.spec` at `nc = true`); a read-only transaction
over the read LP (`srvRead.law`; on `Begin`'s error arm the returned update is committed by the server
itself, `readAUOf_self`) and the raise at its return (`srvRaise.law`), a writable one with the writer's
reset after it (`srvReset.law`); `valsNE` of the data read (`srvVals.law`, `srvValsDur`); `runOp` of
each operation on the whole transaction (`ResRel`); `end(tx, w && commit)` (`«end».spec`: a commit's
durable event, or the reader's slot back).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__oneShot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__runOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.end_
public import Spec.go_etcd_io.bbolt.DB__Begin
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

theorem server.oneShot.wp_proof
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (wp_runOp : server.runOp.spec (GF := GF) (hG := hG))
    (wp_end : «end».spec (GF := GF) (hG := hG))
    (hRead : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRead.law (GF := GF) (hG := hG))
    (hRaise : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRaise.law (GF := GF) (hG := hG))
    (hVals : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvVals.law (GF := GF) (hG := hG))
    (hReset : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvReset.law (GF := GF) (hG := hG)) :
    server.oneShot.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s g sn c q tok w cm opsl ops dq h3 hfs hok
  wp_start as ⟨Hs, #Hsnap, Hlp, HlpC, Hcall, Hask, Hops, Htt⟩
  icases Hcall with ⟨%τc, #Hcall⟩
  unfold srvShare
  icases Hs with ⟨%db, Hdb, #Hbolt, #Hgen, Hcell, Hkey, %Rk, %dirk, %jk, %γs, #Hsa⟩
  ihave #Hgen' := Hgen
  unfold srvGenCtx
  icases Hgen' with ⟨#Hsrv, #Hlog, #Hclk, %hγ, -, -⟩
  icases (threadTokFrom_lend12 h3).1 $$ Htt with ⟨H1, H2, H3⟩
  ihave H1 : levelTok c.γ.lvl $$ [H1]
  · rw [hγ.2]; iexact H1
  -- a share of the writer right, for a writable transaction (R4-A: `srvWrShare`)
  iapply (wp_ncfupd _ _ (by rfl))
  unfold ncfupd
  iintro Hnc
  ihave Hsh := srvWrShare g sn c q.half $$ [$Hsrv $Hcell]
  imod Hsh $$ Hnc with ⟨Hnc, Hcell, %qw, Hwr⟩
  imodintro
  iframe Hnc
  -- what `Begin` takes, and what stays here, by the transaction's kind
  ihave Hpk : (if w then iprop(bbolt.boltWrM c.γ qw false false ∗ (if false then bbolt.boltCloser c.γ else emp))
        else iprop(levelTok c.γ.lvl ∗ readAUOf c.γ (readPost sn g c q.half tok))) ∗
      (if w then iprop(srvCell sn q.half (.live c) ∗ lpR tok ∗ levelTok c.γ.lvl) else emp)
      $$ [Hcell Hlp H1 Hwr]
  · cases w
    · isimp only [Bool.false_eq_true, ↓reduceIte]
      iframe H1
      iapply hRead g sn c q.half tok τc hγ.1
      iframe Hsrv Hlog Hclk Hcell Hlp Hcall
    · isimp only [↓reduceIte, Bool.false_eq_true]
      rw [← bbolt.boltWr_eq_M]
      iframe
  icases Hpk with ⟨Hpre, Hkeep⟩
  try wp_auto
  wp_apply (hBegin true db c.γ w (readPost sn g c q.half tok) qw false false false) $$ [Hbolt Hpre] as %tx %err Hpost
  · iframe Hbolt Hpre
  icases Hpost with (⟨%Herr, #Htxdb, %D, Htx⟩ | ⟨⟨%Herr, %Htx0⟩, -, Hback⟩)
  · -- `Begin` succeeded: the LP, the data's facts
    subst Herr
    ihave Hst : |NC={⊤}=> (srvCell sn q.half (.live c) ∗ (if w then levelTok c.γ.lvl else emp) ∗
        bbolt.boltTx tx c.γ 1 (if w then bbolt.TxView.wr D else bbolt.TxView.ro D) ∗
        ∃ (es0 : List Ev) (τ : Clk), evDur (es0 ++ [Ev.read tok τ]) ∗ clkLb τ ∗
          ⌜D = stEnd es0 ∧ valsNE D⌝) $$ [Htx Hkeep]
    · unfold ncfupd
      iintro Hnc
      cases w
      · isimp only [Bool.false_eq_true, ↓reduceIte] at Htx
        isimp only [Bool.false_eq_true, ↓reduceIte]
        icases Htx with ⟨Htx, %ν, HP, #Hsyn⟩
        iunfold readPost at HP
        icases HP with ⟨Hcell, %es0, %τ, #Hlb, #Hτ, %hD⟩
        ihave Hraise := hRaise g sn c q.half (es0 ++ [Ev.read tok τ]) ν
          (by rw [nCommits_snoc_read]; exact hD.2) $$ [$Hsrv $Hlog $Hcell $Hlb $Hsyn]
        imod Hraise $$ Hnc with ⟨Hnc, Hcell, #Hdur⟩
        ihave Hv := hVals g sn c q.half (es0 ++ [Ev.read tok τ]) $$ [$Hsrv $Hlog $Hcell $Hlb]
        imod Hv $$ Hnc with ⟨Hnc, Hcell, %hv⟩
        rw [stEnd_snoc_read, ← hD.1] at hv
        imodintro
        iframe Hnc Hcell Htx
        iexists es0, τ
        iframe Hdur Hτ
        ipureintro; exact ⟨hD.1, hv⟩
      · isimp only [↓reduceIte] at Htx
        icases Htx with ⟨Htx, -⟩
        isimp only [↓reduceIte] at Hkeep
        isimp only [↓reduceIte]
        icases Hkeep with ⟨Hcell, Hlp, H1⟩
        ihave Hr := hReset g sn c q.half tok τc tx D hfs $$ [$Hsrv $Hlog $Hclk $Hcell $Htx $Hlp $Hcall]
        imod Hr $$ Hnc with ⟨Hnc, Hcell, Htx, %es0, %τ, #Hdur, #Hτ, %hD⟩
        ihave Hv := srvValsDur g sn (es0 ++ [Ev.read tok τ]) $$ [$Hsrv $Hlog $Hdur]
        imod Hv $$ Hnc with ⟨Hnc, %hv⟩
        rw [stEnd_snoc_read, ← hD] at hv
        imodintro
        iframe Hnc Hcell Htx H1
        iexists es0, τ
        iframe Hdur Hτ
        ipureintro; exact ⟨hD, hv⟩
    try wp_auto
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    imod Hst $$ Hnc with ⟨Hnc, Hcell, H1, Htx, %es0, %τ, #Hdur, #Hτ, %hD⟩
    imodintro
    iframe Hnc
    try wp_auto
    ihave %Hlo := ownSlice_len $$ Hops
    ihave HI : (∃ (j : w64) (o0 : EOp) (rsl : GoSlice) (xs : List EResult) (rsA : List ResA)
        (T : bbolt.TxView),
        "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ o0 ∗ "rs" ∷ rs_ptr ↦ rsl ∗
        "Hrs" ∷ rsl ↦* xs ∗
        "Hxs" ∷ ([∗list] r;ra ∈ xs;rsA, resOwn (DFrac.own 1) r ra) ∗
        "Hrcap" ∷ ownSliceCap EResult rsl (DFrac.own 1) ∗
        "Htx" ∷ bbolt.boltTx tx c.γ 1 T ∗
        "%HT" ∷ ⌜T.rw = w ∧ T.base = D ∧ T.cur = (runOpsA D w (ops.take (sint.nat j))).1 ∧
          (w = false → T = bbolt.TxView.ro T.cur) ∧ valsNE T.cur⌝ ∗
        "%Hrel" ∷ ⌜ResRel w D (ops.take (sint.nat j)) rsA⌝ ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z opsl.len⌝ : IProp GF) $$ [i op rs Htx]
    · iexists W64 0, _, _, [], [], _
      iframe
      rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      isplitl; · iapply ownSlice_nil
      isplitr; · iapply BigSepL2.bigSepL2_nil.2; iempintro
      isplitl; · iapply ownSliceCap_nil
      ipureintro
      refine ⟨⟨by cases w <;> rfl, by cases w <;> rfl, by cases w <;> rfl, fun h => by subst h; rfl, ?_⟩,
        ResRel_nil w D, by word⟩
      cases w <;> exact hD.2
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
      have hoo := (hok o (List.mem_of_getElem? Ho_lookup)).1
      wp_apply wp_runOp s tx c.γ 1 T w o sn q.half hoo hoo.2.2.2.2.2 HT.1 (fun _ => rfl) HT.2.2.2.1 HT.2.2.2.2
        $$ [$Hsnap $Htx $H2 Hkey] as %r ⟨H2, Hrd, %T', %rA, Htx, Hr, %hT'⟩
      · unfold srvRd; iexists Rk, dirk, jk, γs; iframe Hsa Hkey
      iunfold srvRd at Hrd
      icases Hrd with ⟨%R', %d', %j', %γ', -, Hkey⟩
      obtain ⟨hrw', hbase', hcur', hro', hv', hrA⟩ := hT'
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
      iexists j + W64 1, o, rsl', xs ++ [r], rsA ++ [rA], T'
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Ho_lookup]
      simp only [Option.toList_some]
      iframe
      ipureintro
      refine ⟨⟨hrw', hbase'.trans HT.2.1, ?_, fun hw => ?_, hv'⟩,
        ResRel_snoc w o rA D _ rsA Hrel (HT.2.2.1 ▸ hrA), by word⟩
      · rw [hcur', HT.2.2.1, runOpsA_snoc]
      · rw [hro' hw]; exact HT.2.2.2.1 hw
    · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have hall : ops.take (sint.nat j) = ops := List.take_of_length_le (by word)
      rw [hall] at HT Hrel
      obtain ⟨hrw, hbase, hcur, hro, hvc⟩ := HT
      cases w
      · -- read-only: `end` rolls back, the reader's slot comes back
        try wp_auto
        wp_apply wp_end tx false g sn c q.half tok ⟨false, ops, cm⟩ T $$ [Htx] as %code ⟨-, Hend⟩
        · iframe Htx
          isimp only [Bool.false_eq_true, ↓reduceIte]
          iempintro
        try isimp only [Bool.false_eq_true, ↓reduceIte] at Hend
        icases Hend with ⟨%hcode, H1⟩
        isimp only [hrw, Bool.false_eq_true, ↓reduceIte] at H1
        try simp only [codeOK, codeErr]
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
        iexists rsA
        isplitl [Hrs Hxs]
        · unfold resultsOwn
          iexists xs
          iframe
        iintro %hgood
        unfold knownEv
        iexists es0 ++ [Ev.read tok τ], τ
        iframe Hdur Hτ
        ipureintro
        refine ⟨es0, ?_, by simp⟩
        unfold runTxnA
        rw [← hD.1]
        exact ResRel_good false D ops rsA Hrel hgood.2.2
      · isimp only [↓reduceIte] at H1
        cases cm
        · -- writable, not committed: `end` rolls back
          try wp_auto
          wp_apply wp_end tx false g sn c q.half tok ⟨true, ops, false⟩ T $$ [Htx] as %code ⟨-, Hend⟩
          · iframe Htx
            isimp only [Bool.false_eq_true, ↓reduceIte]
            iempintro
          try isimp only [Bool.false_eq_true, ↓reduceIte] at Hend
          icases Hend with ⟨%hcode, -⟩
          try simp only [codeOK, codeErr]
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
          iexists rsA
          isplitl [Hrs Hxs]
          · unfold resultsOwn
            iexists xs
            iframe
          iintro %hgood
          unfold knownEv
          iexists es0 ++ [Ev.read tok τ], τ
          iframe Hdur Hτ
          ipureintro
          refine ⟨es0, ?_, by simp⟩
          unfold runTxnA
          rw [← hD.1]
          exact ResRel_good true D ops rsA Hrel hgood.2.2
        · -- writable, committed: `end` over the commit LP
          try wp_auto
          wp_apply wp_end tx true g sn c q.half tok ⟨true, ops, true⟩ T $$ [Htx Hcell HlpC Hask]
            as %code ⟨-, Hend⟩
          · iframe Htx
            isimp only [↓reduceIte]
            iframe Hcell HlpC
            isplitr
            · ipureintro
              refine ⟨hrw, trivial, trivial, ?_, hvc⟩
              rw [hcur, hbase]
              simp [runTxnA]
            isplitr
            · unfold srvGenCtx; iexact Hgen
            iapply Hask
            ipureintro; exact ⟨rfl, rfl⟩
          try isimp only [↓reduceIte] at Hend
          icases Hend with ⟨Hcell, %hcode, Hev⟩
          try simp only [codeOK, codeErr]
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
          iexists rsA
          isplitl [Hrs Hxs]
          · unfold resultsOwn
            iexists xs
            iframe
          iintro %hgood
          ispecialize Hev $$ %hgood.1
          icases Hev with ⟨%es, %τ', #Hdur', #Hτ', %hes⟩
          unfold knownEv
          iexists es ++ [Ev.commit tok ⟨true, ops, true⟩ τ'], τ'
          iframe Hdur' Hτ'
          ipureintro
          refine ⟨es, ?_, by simp⟩
          unfold runTxnA
          rw [hes, hbase]
          exact ResRel_good true D ops rsA Hrel hgood.2.2
  · -- `Begin` failed: the cell back
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    ihave Hcl : |NC={⊤}=> (srvCell sn q.half (.live c) ∗ levelTok c.γ.lvl) $$ [Hback Hkeep]
    · unfold ncfupd
      iintro Hnc
      cases w
      · isimp only [Bool.false_eq_true, ↓reduceIte] at Hback
        icases Hback with ⟨H1, Hau⟩
        ihave Hself := readAUOf_self c.γ _ $$ Hau
        imod Hself $$ Hnc with ⟨Hnc, %Dν, HP⟩
        iunfold readPost at HP
        icases HP with ⟨Hcell, -⟩
        imodintro
        iframe
      · isimp only [↓reduceIte] at Hkeep
        icases Hkeep with ⟨Hcell, -, H1⟩
        imodintro
        iframe
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    imod Hcl $$ Hnc with ⟨Hnc, Hcell, H1⟩
    imodintro
    iframe Hnc
    try simp only [codeOK, codeErr]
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
