/-
Lean-first (no Rocq counterpart).

The proof of `Check` (the partition plan's S3a, 2026-10-20; over linkvtxn's workload since
2026-10-20): linkvtxn's (`Proof/.../linkvtxn/Check.lean`, whose clock namespace and disjointness
lemmas it reuses) with the closure
`func(input any) any { return Apply(clis, input) }` meeting `decApplySpec` (lintest's (A), for
txnwork's `txnFam`) from linkv3p's `Apply.spec` over the slice of clients (2026-12-06, kvscw-tw20:
until then `applySpec` over the old model).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.partition.Check
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.partition.Apply
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Model
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Run
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.CounterClock
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Check
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_partition

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.partition.Assumptions]

theorem Check.wp_proof
    (wp_Run : lintest.Run.spec (GF := GF) (hG := hG))
    (wp_CounterClock : lintest.CounterClock.spec (GF := GF) (hG := hG))
    (wp_Model : etcd_txnlin.Model.spec (GF := GF) (hG := hG))
    (wp_Gen : etcd_txnlin.Gen.spec (GF := GF) (hG := hG))
    (wp_Apply : Apply.spec (GF := GF) (hG := hG)) :
    Check.spec (GF := GF) (hG := hG) := by
  intro γ cls clis clients ops dur hAs Hrb hne H0 H31 Hops Hmul
  wp_start as ⟨#Hcc, #Hcls, #Hok, Hst⟩
  wp_auto
  ipersist clis
  ihave #Plkv : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork
      $$ []
  · iPkgInit
  ihave #Plt : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest
      $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #HA := wp_Apply γ cls clis hAs hne $$ Hpkg Plkv Pcli Hcls Hok
  wp_apply wp_Model as %m ⟨%Hp, #Hmod⟩
  ihave #Hm : iprop(□ ∀ L, isModel (etcd_txnlin.txnFam (GF := GF).S L) m) $$ []
  · iintro !> %L
    icases Hmod $$ %L with ⟨#Hinit, #Hstep, #Heh⟩
    ihave Hm' := isModel_of_step (etcd_txnlin.linkvtxnS L) m $$ [Hinit Hstep Heh]
    · iframe Hinit Hstep Heh
      ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2⟩
    iExactEq Hm'; rfl
  wp_apply wp_CounterClock etcd_txnlin.clockN Hrb as %clock ⟨%clockVal, #Hclk, Hc0⟩
  wp_apply wp_Run (linkv.PSet etcd_txnlin.GSt etcd_txnlin.InM) etcd_txnlin.txnFam m _ _ clock
    etcd_txnlin.genInOk (etcd_txnlin.linkvState γ) clockVal (W64 0) etcd_txnlin.linkvE ↑etcd_txnlin.clockN
    clients ops dur etcd_txnlin.lintestN_linkvE etcd_txnlin.lintestN_clockN H0 H31 Hops Hmul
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
    · iapply wp_Gen $$ Plkv
    · iExactEq Hst; rfl
  iintro %r %Hr
  wp_auto
  iapply HΦ
  ipureintro; exact Hr

end proof

end etcd_partition
end EtcdGrove
end Perennial
