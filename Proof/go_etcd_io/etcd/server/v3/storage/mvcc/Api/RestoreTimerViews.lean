/- I-B, I-L. Prepare the restored writer's views at the timer handoff. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreMoves
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreCmp
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.store__RestoreLemmas

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Restore can read its clean half before reclaiming the timer's image witness `I`.
Once the new index is certified, the other half supplies the writer and compaction
views and the writer's pin. This step opens no invariant and needs no mask change. -/
theorem restore_timer_views (γ : StoreNames) (p' : PhysNames) (d' : KBReal) (γb' : GName)
    (I : IProp GF) (L : Log) (r : CmpRecs) (ents : List KvEnt)
    (hb : p'.bucket = γb') (hk : p'.kb = some d') (hd'on : d'.cm = true)
    (hlb : LogB L) (hrec : recsOk L r) (hpos : recsPos r) (hcut : entsCutAt L r.crev ents) :
    I ∗
      (I -∗
        kbViewC (some d') γb' (1 : Qp).half (bucketOfEnts ents) ∗
        kbVals (some d') (recBytes r.fin, recBytes r.sched) ∅) ∗
      ghostVar p'.rcv (1 : Qp).half r.crev ∗
      ghostVar p'.jc (1 : Qp).half ((r.crev, (⟨W64 0, W64 0⟩ : Rev)), ([] : List GoString)) ∗
      monoNatAuthOwn p'.rcl 1 (crevN r.crev) ∗
      ghostVar p'.cmeta 1 (r.sched, r.fin) ∗ monoNatAuthOwn p'.fin 1 (crevN (finRev r.fin)) ∗
      mwSlot (γ.withPhys p') ∗ crevLb γ.idx r.crev ∗ idxCert γ.idx L ⊢
    bucketViewL (γ.withPhys p') (1 : Qp).half.half.half L ∗
      compactRes (γ.withPhys p') L ∗ bucketViewL (γ.withPhys p') (1 : Qp).half.half L := by
  have hon' : kbCmpM (γ.withPhys p').kb := by
    simp only [StoreNames.withPhys_kb, hk]; exact hd'on
  have hcge := CmpRecs.crev_ge L r hrec
  iintro ⟨HpreW, Hjoin, Hrcv, Hjc, Hrcl, Hmeta, Hfin, Hslot, #Hclb, #Hcert⟩
  icases Hjoin $$ HpreW with ⟨HviewW, Hvals⟩
  ihave HviewW : bucketView (GF := GF) (γ.withPhys p') (1 : Qp).half
      (bucketOfEnts ents) $$ [HviewW]
  · iapply bucketViewC_bucketView
    iunfold bucketViewC
    simp only [StoreNames.withPhys_kb, StoreNames.withPhys_bucket, hk, hb]
    iexact HviewW
  icases (bucketView_quarters _ _).1 $$ HviewW with ⟨HviewW, HviewP⟩
  icases (bucketView_halves _ (1 : Qp).half.half _).1 $$ HviewW with ⟨HviewW, HviewC⟩
  ihave HtrC : cmpTrack (GF := GF) (γ.withPhys p') L (bucketOfEnts ents) r
      $$ [Hvals Hrcv Hjc Hrcl]
  · iapply cmpTrack_restored (γ.withPhys p') d' (by simp only [StoreNames.withPhys_kb, hk])
      hd'on L hlb r ents hrec hpos hcut
    rw [StoreNames.withPhys_rcv, StoreNames.withPhys_jc, StoreNames.withPhys_rcl]
    iframe Hvals Hrcv Hjc Hrcl
  isplitl [HviewW]
  · iapply bucketViewL_ofCutW γ p' _ L hlb r.crev ents hcut hcge
    iframe HviewW Hclb Hcert
    ipureintro; exact hon'
  isplitr [HviewP]
  · iunfold compactRes
    iexists r.sched, r.fin, crevN (finRev r.fin), bucketOfEnts ents
    iunfold metaCompact
    simp only [StoreNames.withPhys_cmeta, StoreNames.withPhys_fin]
    iframe Hmeta Hfin Hslot HviewC HtrC
    ipureintro; exact Nat.le_refl _
  iapply bucketViewL_ofCutW γ p' _ L hlb r.crev ents hcut hcge
  iframe HviewP Hclb Hcert
  ipureintro; exact hon'

end Perennial.EtcdGrove.mvcc
