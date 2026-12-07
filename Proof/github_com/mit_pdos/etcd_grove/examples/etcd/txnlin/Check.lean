/-
Lean-first (no Rocq counterpart).

The proof of `Check` (linkv-txn stage G, as `linkv/Check.lean`'s): `Run`'s premises. The model
is `Model()`'s (`isModel_of_step` of `Model.spec`'s parts); the closure `func(input any) any {
return Apply(cli, input) }` meets `decApplySpec` (lintest's (A), for txnwork's `txnFam`; until
2026-12-06, kvscw-tw20, `applySpec` over the old model) from `Apply.spec` (its `sortNamesOk` from the
packages' facts, `sortNamesOk_of_init`), its update passed through the closure's return (`Apply`'s mask `linkvE`, disjoint from `lintestN`: `lintestN_linkvE`); `Gen` is
`Gen.spec`'s; the clock is `CounterClock()`'s, its invariant at `clockN`; the library starts at the
model's `pInit TS`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Check
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Apply
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Model
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Run
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.CounterClock
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine go_etcd_io.etcd.server.v3.etcdserver

/-- The clock's invariant's namespace. -/
def clockN : Namespace := nroot .@ "linkvtxn_clock"

/-- `Apply`'s mask is not `lintest`'s. -/
theorem lintestN_linkvE : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ linkvE := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  unfold linkvE at h'
  rcases Iris.Std.LawfulSet.mem_union.1 h' with h' | h'
  · rcases Iris.Std.LawfulSet.mem_union.1 h' with h' | h'
    · exact ndot_ne_disjoint nroot (by decide : "lintest" ≠ "raft_commit") p ⟨hp, h'⟩
    · exact ndot_ne_disjoint nroot (by decide : "lintest" ≠ "server_kv") p ⟨hp, h'⟩
  · exact ndot_ne_disjoint nroot (by decide : "lintest" ≠ "linkvtxn") p ⟨hp, h'⟩

/-- The clock's mask is not `lintest`'s. -/
theorem lintestN_clockN : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ ↑clockN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' =>
    ndot_ne_disjoint nroot (by decide : "lintest" ≠ "linkvtxn_clock") p ⟨hp, h'⟩⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Assumptions]

theorem Check.wp_proof
    (wp_Run : lintest.Run.spec (GF := GF) (hG := hG))
    (wp_CounterClock : lintest.CounterClock.spec (GF := GF) (hG := hG))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Apply : Apply.spec (GF := GF) (hG := hG)) :
    Check.spec (GF := GF) (hG := hG) := by
  intro γ cl api γk clients ops dur hAs Hrb H0 H31 Hops Hmul
  wp_start as ⟨#Hcc, #Hkv, #Hinv, Hst⟩
  wp_auto
  ipersist cli
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  -- the workload library's (`Apply` is `txnwork`'s since 2026-11-27)
  ihave #Ptxw : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork $$ []
  · iPkgInit
  -- (kvscw-tw20) the sort enumerations' names, from the packages' facts
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs
    isplitl [] <;> iPkgInit
  ihave #HA := wp_Apply γ cl api γk hAs $$ Ptxw Pcli Hkv Hsn Hinv
  wp_apply wp_Model as %m ⟨%Hp, #Hmod⟩
  ihave #Hm : iprop(□ ∀ L, isModel (etcd_txnlin.txnFam (GF := GF).S L) m) $$ []
  · iintro !> %L
    icases Hmod $$ %L with ⟨#Hinit, #Hstep, #Heh⟩
    ihave Hm' := isModel_of_step (etcd_txnlin.linkvtxnS L) m $$ [Hinit Hstep Heh]
    · iframe Hinit Hstep Heh
      ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2⟩
    iExactEq Hm'; rfl
  wp_apply wp_CounterClock clockN Hrb as %clock ⟨%clockVal, #Hclk, Hc0⟩
  wp_apply wp_Run (linkv.PSet GSt InM) etcd_txnlin.txnFam m _ _ clock etcd_txnlin.genInOk (linkvState γ) clockVal
    (W64 0) linkvE ↑clockN clients ops dur lintestN_linkvE lintestN_clockN H0 H31 Hops Hmul
    $$ [Hst Hc0]
  · iframe Hc0 Hcc Hm Hclk
    isplitr
    · -- the closure: `Apply`'s update, passed through its return
      unfold lintest.decApplySpec
      iintro %i
      imodintro
      iintro %Φ' ⟨Hin, Htt⟩ HAU
      icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨Hlt, Htt⟩
      wp_auto
      wp_bind (App (App (Val _) (Val _)) (Val _))
      iapply HA $$ %i [Hin Hlt]
      · iframe
      inext
      imod HAU with ⟨%S, Hs, Hc⟩
      imodintro
      iexists S
      iframe Hs
      iintro %S' Hb
      imod Hc $$ %S' Hb with HQ
      imodintro
      iintro %o %d ⟨Hio, %Hu, Hlt⟩
      ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Hlt Htt]
      · iframe
      ihave HQ := HQ $$ %o %d [Hio Htt]
      · isplitl [Hio]
        · iExactEq Hio; rfl
        isplitr
        · ipureintro; exact Hu
        iexact Htt
      wp_auto
      iexact HQ
    isplitr
    · iapply wp_Gen $$ Ptxw
    · iExactEq Hst; rfl
  iintro %r %Hr
  wp_auto
  iapply HΦ
  ipureintro; exact Hr

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
