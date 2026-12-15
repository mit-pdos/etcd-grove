/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__snapshotIfNeededAndCompactRaftLog.lean`. Lean-first (no Rocq
counterpart); the request path's unit 4b (2026-10-13).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__snapshotIfNeededAndCompactRaftLog
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__shouldSnapshotToDisk
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__shouldSnapshotToMemory
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__snapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__compactRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SDSnapLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatchLink
    (link : ReadNames → GName → TLink GF)
    (raw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (hD : EtcdServer.shouldSnapshotToDisk.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.shouldSnapshotToMemory.spec (GF := GF) (hG := hG))
    {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hS : EtcdServer.snapshot.spec (GF := GF) (hG := hG) link raw qo CIPc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan))
    (hC : EtcdServer.compactRaftLog.spec (GF := GF) (hG := hG)) :
    EtcdServer.snapshotIfNeededAndCompactRaftLog.specBatch (GF := GF) (hG := hG) link raw qo CIPc HkSp (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) := by
  intro s E γw γ ci b γr ep st ai at' cs a t x ms γs nk γp w TM ρ sa q γn Rm Rt Own Cb Hn rt k0 hok hci hrel hsz
    hγn hpre hnsw
  wp_start as ⟨Hrtm, #Hsrv, #Hsd, #Hal, #Hsdir, HRt, #Hrms, #Hkv, #Hss, #Hsa, #HWP, #HWA, HSS, #Hfz, #Hecs, #Hft, #Hapl, Hai,
    Hat, Hcs, Hst, Hbe, Happ, Hlr, HKV, Hwt, #Hwh, Htt, #Hsup⟩
  ihave #Hsa' := Hsa
  iunfold isServerApplyAll at Hsa'
  icases Hsa' with ⟨%wt, %msc, %sc, -, -, -, -, #Hsc, -, ⟨%scu, #Hscu, %Hscub⟩, #Hinf,
    ⟨%lg, #Hlgf, #Hlgn⟩, -, -⟩
  ihave #Hss' := Hss
  iunfold srvSnapStor at Hss'
  icases Hss' with ⟨#Hcreate, -⟩
  ihave #Hmsi : (letI : MemStorReg GF := ⟨γr.raft.raft.reg⟩; srvCompactMem ms γs γr.raft.raft.cl nk) $$ []
  · iunfold srvCompactMem; iexists γr.cursor; iexact Hcreate
  iunfold srvSnapState at HSS
  icases HSS with ⟨%d, %m, %f, Hd, Hm, Hf, %Hdm, #Hms, #Hslb⟩
  ihave #Hfz' := Hfz
  iunfold srvSnapFrozen at Hfz'
  icases Hfz' with ⟨#Hfa, #Hfb⟩
  (try wp_auto)
  wp_apply hD s ep f ai d sc $$ [Hf Hai Hd] as %r1 ⟨Hf, Hai, Hd, %Hr1⟩
  · iframe #; iframe
  (try wp_auto)
  wp_apply hM s ep ai m $$ [Hai Hm] as %r2 ⟨Hai, Hm, %Hr2⟩
  · iframe #; iframe
  (try wp_auto)
  cases r1 <;> cases r2
  · -- nothing due: return
    (try wp_auto)
    iapply HΦ
    iframe Hrtm HRt
    iexists st
    iframe Hai Hat Hcs Hst Hbe Happ Hlr HKV Hwt Htt Hsup
    isplitl [Hd Hm Hf]
    · iunfold srvSnapState; iexists d, m, f; iframe Hd Hm Hf Hms
      isplitr
      · ipureintro; exact Hdm
      iapply memSnapLb_mono γs _ _ (by simp) $$ Hslb
    iframe Hfz; ipureintro; exact ⟨hok, rfl⟩
  all_goals (
    -- (D19i part 1) the trigger fires only past index `0`
    have Hai1 : 1 ≤ uint.Z ai := by
      first
        | (have := (Hr2 rfl).1; omega)
        | (have h := Hr1 rfl
           have : uint.Z ai ≠ uint.Z d := fun e => h (by word)
           have := Hdm.1
           have : 0 ≤ uint.Z d := by word
           omega)
    ihave #Hecs' : epCsCfg γr k0 ai cs $$ []
    · icases Hecs with (%Hai0 | #H)
      · exfalso; omega
      · iexact H
    (try wp_auto)
    -- (E3p) `snapshot` takes the row's part shared by both auth modes
    icases srvApplyKVM_core s E γw x sa (Chan γ ρ.lw) $$ HKV with ⟨%ua, HKV, HKVk⟩
    first
      | (wp_apply hS s γ ci TM E ρ γr γw b ep st ai at' cs a t x true ms γs nk (W64 0) γp ua q γn Rm Rt Own Cb Hn rt k0
            hok hci hrel (by omega) hsz hγn hpre
            $$ [Hrtm HRt Hd Hm Hf Hai Hat Hcs Hst Hbe Happ Hlr HKV Hwt Hwh Htt]
          as ⟨Hrtm, HRt, %st', HSS, -, Hai, Hat, Hcs, Hst, Hbe, Happ, Hlr, HKV, Hwt, Htt, #Hsup', %hst'⟩
         · iframe #
           iframe Hrtm HRt Hai Hat Hcs Hst Hbe Happ Hlr HKV Hwt Htt
           iunfold srvSnapState; iexists d, m, f; iframe Hd Hm Hf Hms Hslb
           ipureintro; exact Hdm)
      | (wp_apply hS s γ ci TM E ρ γr γw b ep st ai at' cs a t x false ms γs nk (W64 0) γp ua q γn Rm Rt Own Cb Hn rt k0
            hok hci hrel (by omega) hsz hγn hpre
            $$ [Hrtm HRt Hd Hm Hf Hai Hat Hcs Hst Hbe Happ Hlr HKV Hwt Hwh Htt]
          as ⟨Hrtm, HRt, %st', HSS, -, Hai, Hat, Hcs, Hst, Hbe, Happ, Hlr, HKV, Hwt, Htt, #Hsup', %hst'⟩
         · iframe #
           iframe Hrtm HRt Hai Hat Hcs Hst Hbe Happ Hlr HKV Hwt Htt
           iunfold srvSnapState; iexists d, m, f; iframe Hd Hm Hf Hms Hslb
           ipureintro; exact Hdm)
    iunfold srvSnapState at HSS
    icases HSS with ⟨%d', %m', %f', Hd, Hm, Hf, %Hdm', -, #Hslb'⟩
    (try wp_auto)
    have hcI : 1 ≤ compactIdx ai scu ∧ compactIdx ai scu ≤ uint.nat ai := by
      unfold compactIdx; split <;> constructor <;> word
    ihave #Hfr := srvFrozen_get γs (uint.nat ai) (compactIdx ai scu) hcI.1 hcI.2 $$ [$Hfa $Hfb]
    -- (auth-lease S4) in the no-snapshot mode, `ai ≤ w < receiptBound ≤ scu`
    imod srvWTPool_bound_n E γp w $$ HWP HWA with %Hwb
    wp_apply hC s ai ms γs γr.raft.raft nk scu lg Hai1
        (fun hm => by have h1 := hnsw hm; have h2 := Hscub hm; have h3 := uint_nat_eq ai; omega)
      $$ [Hlr] as Hlr
    · iframe #; iframe Hlr
    (try wp_auto)
    ihave HKV := HKVk $$ HKV
    iapply HΦ
    iframe Hrtm HRt
    iexists st'
    iframe Hai Hat Hcs Hst Hbe Happ Hlr HKV Hfz Hwt Htt Hsup'
    isplitl [Hd Hm Hf]
    · iunfold srvSnapState; iexists d', m', f'; iframe Hd Hm Hf Hms
      isplitr
      · ipureintro; exact Hdm'
      iapply memSnapLb_mono γs _ _ (by simp) $$ Hslb'
    ipureintro; exact hst')

/-- I-L. The plain server instance of the batch link. -/
theorem EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatch
    (hD : EtcdServer.shouldSnapshotToDisk.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.shouldSnapshotToMemory.spec (GF := GF) (hG := hG))
    (hS : EtcdServer.snapshot.spec (GF := GF) (hG := hG))
    (hC : EtcdServer.compactRaftLog.spec (GF := GF) (hG := hG)) :
    EtcdServer.snapshotIfNeededAndCompactRaftLog.specBatch (GF := GF) (hG := hG) :=
  EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatchLink (fun γr lw => srvLink γr.raft.raft lw) (fun _ _ _ => iprop(True)) hD hM hS hC

/-- `specNoop`: neither check fires at the snapshot indices. -/
theorem EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofNoop
    (hD : EtcdServer.shouldSnapshotToDisk.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.shouldSnapshotToMemory.spec (GF := GF) (hG := hG)) :
    EtcdServer.snapshotIfNeededAndCompactRaftLog.specNoop (GF := GF) (hG := hG) := by
  intro s γr ep ai hai
  wp_start as ⟨#Hsa, Hfs, Hai, Hd, Hm⟩
  ihave #Hsa' := Hsa
  iunfold isServerApplyAll at Hsa'
  icases Hsa' with ⟨%wt, %msc, %sc, -, -, -, -, #Hsc, -, -, -, -, -, -⟩
  iunfold srvFS at Hfs
  icases Hfs with ⟨%f, Hf⟩
  (try wp_auto)
  wp_apply hD s ep f ai ai sc $$ [Hf Hai Hd] as %r1 ⟨Hf, Hai, Hd, %Hr1⟩
  · iframe #; iframe
  (try wp_auto)
  wp_apply hM s ep ai ai $$ [Hai Hm] as %r2 ⟨Hai, Hm, %Hr2⟩
  · iframe #; iframe
  have h1 : r1 = false := by cases r1 <;> simp_all
  have h2 : r2 = false := by
    cases r2
    · rfl
    · exfalso; have := (Hr2 rfl).2 rfl; omega
  subst h1 h2
  (try wp_auto)
  iapply HΦ
  iframe Hai Hd Hm
  iunfold srvFS; iexists f; iexact Hf

/-- **`snapshotIfNeededAndCompactRaftLog.spec`** (J8b, 2026-11-01): `wp_proofBatch` and
`wp_proofNoop`. -/
theorem EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proof
    (hD : EtcdServer.shouldSnapshotToDisk.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.shouldSnapshotToMemory.spec (GF := GF) (hG := hG))
    (hS : EtcdServer.snapshot.spec (GF := GF) (hG := hG))
    (hC : EtcdServer.compactRaftLog.spec (GF := GF) (hG := hG)) :
    EtcdServer.snapshotIfNeededAndCompactRaftLog.spec (GF := GF) (hG := hG) :=
  ⟨EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatch hD hM hS hC,
    EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofNoop hD hM⟩

end proof

end EtcdGrove
end Perennial
