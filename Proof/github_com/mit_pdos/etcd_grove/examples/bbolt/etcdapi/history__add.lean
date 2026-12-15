/-
Lean-first (no Rocq counterpart).

The proof of `history.add`: under `h.mu`, the fields lent (`hist_lend`), the append of the operation
to `h.ops` and its store, the fields returned with the record appended (`hist_return_add`); one time
receipt per record (`receipt_add_one_lt`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__add
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Proof.ReceiptTactics
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

theorem history.add.wp_proof (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    history.add.spec (GF := GF) (hG := hG) := by
  intro h ρ q q' x y call ret r
  wp_start as ⟨Hh, #Hx, #Hy, %Hcr, #Hrec, Htok, Hun⟩
  unfold histView
  icases Hh with ⟨%γr, #Hi, Hw⟩
  unfold isHist
  icases Hi with ⟨%Hrb, #Hround, #Hmu, #Hinv, #Hclk⟩
  wp_take_receipt as Hr
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ (hMu h) (histR h γr) $$ [] as ⟨Hlocked, HR⟩
  · iframe Hmu; (try iPkgInit)
  unfold histR
  icases HR with ⟨%c, %sl, %ops, %abs, Hcl, Hops, #Hsl, Hcap, Hrc, Habs, Hl⟩
  icases receipt_add_one_lt (c + ops.length) $$ [$Hr $Hrc] with ⟨%Hlt, Hrc⟩
  have hc : c < 2 ^ 63 := by have := Hrb; omega
  wp_auto_lc 3
  iapply fupd_wp
  imod hist_lend ⊤ (fun _ _ => CoPset.mem_full) ρ h γr q c sl hc $$ [$Hlc1 $Hinv $Hw $Hl $Hcl $Hops]
    with ⟨Hcl, Hops, Hw, Hl⟩
  imodintro
  wp_apply wp_slice_literal (V := Operation) [_]
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  wp_apply wp_slice_append_persistent (V := Operation) sl ops _ _ (DFrac.own 1) $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨#Hsl', Hcap, -⟩
  iapply fupd_wp
  imod hist_return_add ρ h γr q.half q.half q' c sl sl' ops abs _ r (by have := Hrb; omega) (by omega)
    $$ [$Hlc2 $Hlc3 $Hinv $Hclk $Hround $Hw $Hl $Hcl $Hops $Hsl $Hsl' $Habs $Htok $Hun] with ⟨Hw, Hl, Hcl, Hops, Habs⟩
  · unfold opRec
    isplitr
    · unfold ioRep
      iexists x, y
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hx Hy
    isplitr
    · ipureintro; exact Hcr
    iexact Hrec
  imodintro
  rw [Qp.half_add_half]
  wp_apply wp_Unlock _ (hMu h) (histR h γr) $$ [Hlocked Hcl Hops Hcap Hrc Habs Hl]
  · iframe Hlocked
    (try iPkgInit)
    unfold histR
    isplitr
    · iexact Hmu
    inext
    iexists c, sl', ops ++ [_], abs ++ [r]
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
    iframe
    iexact Hsl'
  try wp_auto
  iapply HΦ
  iexists γr
  iframe Hw
  isplitr
  · ipureintro; exact Hrb
  isplitr
  · iexact Hround
  isplitr
  · iexists _; iexact Hmu
  iframe Hinv Hclk

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
