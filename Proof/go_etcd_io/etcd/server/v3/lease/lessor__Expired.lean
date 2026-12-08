/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Expired.lean` (lease-fix5, #90, 2026-12-08).
Lean-first (no Rocq counterpart).

`Lookup`'s steps (the read lock, the map's lookup, `lessorMu` back) with `l.expired()` inside the lock:
the lock's share of the lease's `leaseMeta` (out of `lessorExtra`) lent to `Lease.expired.spec`, which
borrows the lease's expiry slot with the caller's loan of the lessor's reader pool (`leaseSlotRight`'s
second case; lease-timing 2026-12-08, `notes/lease-fix5-race.md`, "Levels").
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Expired
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__expired
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.lessor.Expired.wp_proof
    (hExp : lease.Lease.expired.spec (GF := GF) (hG := hG)) :
    lease.lessor.Expired.spec (GF := GF) (hG := hG) := by
  intro lp γl id m
  wp_start as ⟨#Hinv, Hrd, #Hlb, Hloan, %Hbound⟩
  iunfold lessorInv at Hinv
  icases Hinv with ⟨%Hlp, #Hpin, #Hmu, #Hrdi⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold lessorRd at Hrd
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I', %rd0, %L', Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx,
    %γr, %hs, #Hpr, Hhl, %Hlast⟩
  obtain ⟨Tq, Hlast⟩ := Hlast
  icases lockHist_at γl γr _ hs (M, I', Tq) m Hlast $$ [$Hlb $Hpr $Hhl] with ⟨Hhl, %Hm, #Hat⟩
  wp_auto
  wp_apply (wp_map_lookup1 LeaseID.ty (go.GoType.PointerType Lease.ty) lm M id) $$ HM as HM
  cases hM : M.lookup id with
  | none =>
    simp only [Option.getD_none]
    (try wp_auto)
    (try wp_if_destruct)
    all_goals (try wp_auto)
    all_goals
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhl] as Hrd
      · inext
        iunfold lessorMu
        iexists lm, im, M, I', rd0, L'
        iframe
        iframe Hsz Hls
        isplitr
        · ipureintro; exact HL
        iframe Hpr; ipureintro; exact ⟨Tq, Hlast⟩
      iapply HΦ
      iunfold lessorRd
      iframe Hrd Hloan
      isplitr
      · ipureintro; intro h; cases h
      ileft; ipureintro; rfl
  | some l =>
    simp only [Option.getD_some]
    ihave #Hlo := BigSepM.bigSepM_lookup hM $$ Hls
    ihave #Hlo' := Hlo
    iunfold isLeaseObj at Hlo'
    icases Hlo' with ⟨%Hnn, -⟩
    -- the lock's share of the lease's metadata, lent to `expired()`
    iunfold lessorExtra at Hx
    icases Hx with ⟨%dc, %np, %h, %hx, %b, Hdc, Hnp, Hns, Hh, Hq, Hcp, Hmetas, Hb, Hdt, Hstr⟩
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x _) hM).1 $$ Hmetas
      with ⟨Hml, Hmetas⟩
    icases (leaseMeta_at γl id l _).1 $$ Hml with ⟨%e, %oa, Hml, Hxe⟩
    (try wp_auto)
    (try wp_if_destruct)
    all_goals (try wp_auto)
    -- `l != nil` is false: excluded, the map's leases are non-nil (`isLeaseObj`)
    all_goals (try (exfalso; exact Hnn rfl))
    all_goals (try (exfalso; apply Hnn; assumption))
    all_goals (try (exfalso; apply Hnn; symm; assumption))
    · imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
      wp_apply (hExp γl l id _ e oa clockMinReading (lessorLoan γl) (.inr rfl)) $$ [$Hmin0 $Hpkg $Hlo $Hml $Hloan]
        as %ex ⟨Hml, Hloan, %Hex, Hreal⟩
      · ipureintro; exact Hbound
      (try wp_auto)
      ihave Hml := (leaseMeta_at γl id l _).2 $$ [Hml Hxe]
      · iexists e, oa; iframe Hml Hxe
      ihave Hmetas := Hmetas $$ Hml
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hns Hh Hq Hcp Hmetas Hb
          Hdt Hstr Hhl] as Hrd
      · inext
        iunfold lessorMu
        iexists lm, im, M, I', rd0, L'
        iframe Hlm HM Him HI Hrdf Ha Hg
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        isplitl [Hdc Hnp Hns Hh Hq Hcp Hmetas Hb Hdt Hstr]
        · iunfold lessorExtra; iexists dc, np, h, hx, b; iframe
        iexists γr, hs; iframe Hpr Hhl; ipureintro; exact ⟨Tq, Hlast⟩
      iapply HΦ
      iunfold lessorRd
      iframe Hrd Hloan
      isplitr
      · ipureintro; exact Hex
      icases Hreal with (⟨%Hf, -⟩ | ⟨%τn, #Hτ, %Hτn⟩)
      · ileft; ipureintro; exact Hf
      iright
      iexists l
      iframe Hlo
      isplitr
      · iunfold leaseLiveFrom
        iexists hs.length - 1, (M, I', Tq)
        iframe Hat
        ipureintro; exact ⟨Hm, hM⟩
      iexists τn, e, oa
      iframe Hτ
      ipureintro; exact Hτn
    all_goals
      ihave Hml := (leaseMeta_at γl id l _).2 $$ [Hml Hxe]
      · iexists e, oa; iframe Hml Hxe
      ihave Hmetas := Hmetas $$ Hml
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hns Hh Hq Hcp Hmetas Hb
          Hdt Hstr Hhl] as Hrd
      · inext
        iunfold lessorMu
        iexists lm, im, M, I', rd0, L'
        iframe Hlm HM Him HI Hrdf Ha Hg
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        isplitl [Hdc Hnp Hns Hh Hq Hcp Hmetas Hb Hdt Hstr]
        · iunfold lessorExtra; iexists dc, np, h, hx, b; iframe
        iexists γr, hs; iframe Hpr Hhl; ipureintro; exact ⟨Tq, Hlast⟩
      iapply HΦ
      iunfold lessorRd
      iframe Hrd Hloan
      isplitr
      · ipureintro; intro h; cases h
      ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
