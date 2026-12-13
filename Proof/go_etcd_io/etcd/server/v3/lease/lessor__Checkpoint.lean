/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Checkpoint.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Checkpoint
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__isPrimary
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__shouldPersistCheckpoints
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__persistTo
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__scheduleCheckpointIfNeeded
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.lessor.Checkpoint.wp_proof
    (hShould : lease.lessor.shouldPersistCheckpoints.spec (GF := GF) (hG := hG))
    (hPersist : lease.Lease.persistTo.spec (GF := GF) (hG := hG))
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hSched : lease.lessor.scheduleCheckpointIfNeeded.spec (GF := GF) (hG := hG)) :
    lease.lessor.Checkpoint.spec (GF := GF) (hG := hG) := by
  intro lp γl id rem P f T Ln R Rb RbP rb Pre Q Post BL
  wp_start as ⟨#Hinv, #Hcfg, #Hbe, Hcs, Hwtk, Hln, Hrtk, HRb, HRbP, %Hrem0⟩
  subst Hrem0
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrdi⟩
  ihave #Hbe' := Hbe
  iunfold lessorBackend at Hbe'
  icases Hbe' with ⟨%b, #Hbk, #Hlens⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I, %rd0, %L, Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx, Hhist⟩
  iunfold lessorExtra at Hx
  icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt⟩
  (try wp_auto)
  wp_apply (wp_map_lookup2 LeaseID.ty (go.GoType.PointerType Lease.ty) lm M id) $$ HM as HM
  cases hM : M !! id with
  | none =>
    simp only [Option.getD_none, Option.isSome_none]
    (try wp_auto)
    ihave Hx : lessorExtra lp γl M 1 $$ [Hdc Hnp Hnot Hh Hhq Hcp Hmeta Hbl Hdt]
    · iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhist]
    · iframe #
      inext
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      ipureintro; exact HL
    iapply HΦ
    iframe Hrtk Hln
    iunfold srvApi.csContractA at Hcs
    icases Hcs with ⟨HPre, -, -⟩
    isplitr
    · ipureintro; rfl
    iright; iframe HPre HRb
  | some l =>
    simp only [Option.getD_some, Option.isSome_some, decide_true]
    (try wp_auto)
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM).1 $$ Hmeta
      with ⟨Hml, Hmeta⟩
    iunfold leaseMeta at Hml
    icases Hml with ⟨#HID, ⟨%t, #Httl⟩, #Hrc, Hrem, Hexp, #HexG⟩
    (try wp_auto)
    wp_apply (hShould lp) $$ [$Hpkg $Hcfg] as %sp -
    wp_join iprop(le_ptr ↦ lp ∗ l_ptr ↦ l ∗ lsF go!"remainingTTL" l ↦ (W64 0) ∗
        ((Post ∗ ∃ t : w64,
            Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse (leaseEnc id t (W64 0)))) ∨
          (Pre ∗ Rb rb)) ∗ R ∗ Ln)
      with [le l Hrem Hcs Hwtk Hln Hrtk HRb HRbP] as ⟨le, l, Hrem, HPP, Hrtk, Hln⟩
    · iunfold srvApi.csContractA at Hcs
      icases Hcs with ⟨HPre, -, -⟩
      iframe
      iright; iframe
    · -- (S7c) `le.b`, read with the lent part's fraction
      ihave ⟨%dqb, Hb, Hln⟩ := Hlens $$ Hln
      (try wp_auto)
      ihave Hln := Hln $$ Hb
      ihave HRbP := HRbP $$ %t
      wp_apply (hPersist l b P f T R Rb RbP rb Pre Q Post id t (W64 0) DFrac.discard DFrac.discard
        (DFrac.own 1) BL)
        $$ [$Hpkg $Hbk $Hcs $Hwtk $Hrtk $HRb $HRbP $HID $Httl $Hrem] as ⟨HPost, Hrtk, HRb, -, -, Hrem⟩
      wp_join_done
      iframe le l Hrem Hrtk Hln
      ileft; iframe HPost; iexists t; iexact HRb
    wp_apply (hPrim lp dc (DFrac.own 1)) $$ [$Hdc] as Hdc
    wp_join iprop(le_ptr ↦ lp ∗ l_ptr ↦ l ∗ lsF go!"remainingTTL" l ↦ (W64 0) ∗ lF go!"cp" lp ↦ func.nil ∗
        ∃ (h' : GoSlice) (hx' : List (Loc × w64)), lF go!"leaseCheckpointHeap" lp ↦ h' ∗
          queueAt h' hx' 1)
      with [le l Hrem Hcp Hh Hhq] as ⟨le, l, Hrem, Hcp, %h', %hx', Hh, Hhq⟩
    · (try wp_auto)
      wp_apply (hSched lp l func.nil h hx id (W64 0) t (DFrac.own 1) (DFrac.own 1) DFrac.discard)
        $$ [$Hpkg $Hcfg $Hcp $Hh $Hhq $HID $Hrem $Httl] as ⟨Hcp, ⟨%h', %hx', Hh, Hhq⟩, Hrem, -⟩
      wp_join_done
    (try wp_auto)
    ihave Hmeta := Hmeta $$ [Hrem Hexp]
    · iunfold leaseMeta
      iframe HID HexG
      isplitr
      · iexists t; iexact Httl
      iframe Hrc
      isplitl [Hrem]
      · iexact Hrem
      iexact Hexp
    ihave Hx : lessorExtra lp γl M 1 $$ [Hdc Hnp Hnot Hh Hhq Hcp Hmeta Hbl Hdt]
    · iunfold lessorExtra; iexists dc, np, h', hx', bl; iframe
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhist]
    · iframe #
      inext
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      ipureintro; exact HL
    iapply HΦ
    iframe Hrtk Hln
    iframe
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
