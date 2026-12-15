/-
Lean-first (no Rocq counterpart).

The proof of `history.now`: under `h.mu`, the clock's increment, its store with `histInv` and
`clkInv` opened (`clk_bump`), its bound from the time receipts (`receipt_add_one_lt`: one per call).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__now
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
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

theorem history.now.wp_proof (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    history.now.spec (GF := GF) (hG := hG) := by
  intro h ρ q τ0
  wp_start as ⟨Hh, #Hτ0⟩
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
  wp_auto_lc 3
  icases receipt_add_one_lt (c + ops.length) $$ [$Hr $Hrc] with ⟨%Hlt, Hrc⟩
  have hc : c + 1 < 2 ^ 63 := by have := Hrb; omega
  rw [w64_add_one c]
  iapply fupd_wp
  imod hist_lend ⊤ (fun _ _ => CoPset.mem_full) ρ h γr q c sl (by omega) $$ [$Hlc1 $Hinv $Hw $Hl $Hcl $Hops]
    with ⟨Hcl, Hops, Hw, Hl⟩
  imodintro
  wp_auto
  iapply fupd_wp
  imod hist_return_now ρ h γr q.half q.half c sl τ0 hc $$ [$Hlc2 $Hlc3 $Hinv $Hclk $Hw $Hl $Hcl $Hops $Hτ0]
    with ⟨Hw, Hl, Hcl, Hops, #Hlb, %Hlt2⟩
  imodintro
  rw [Qp.half_add_half]
  wp_apply wp_Unlock _ (hMu h) (histR h γr) $$ [Hlocked Hcl Hops Hcap Hrc Habs Hl]
  · iframe Hlocked
    (try iPkgInit)
    unfold histR
    isplitr
    · iexact Hmu
    inext
    iexists c + 1, sl, ops, abs
    rw [show c + ops.length + 1 = c + 1 + ops.length by omega]
    iframe
    iexact Hsl
  try wp_auto
  iapply HΦ
  obtain ⟨ht, hpos⟩ := w64_succ_facts c hc
  rw [ht]
  iframe
  isplitr
  · isplitr
    · ipureintro; exact Hrb
    isplitr
    · iexact Hround
    isplitr
    · iexists _; iexact Hmu
    iframe Hinv Hclk
  iframe Hlb
  ipureintro
  exact ⟨hpos, Hlt2⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
