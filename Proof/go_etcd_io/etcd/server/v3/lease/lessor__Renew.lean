/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Renew.lean` (prove-ps2-renew, 2026-11-21; a
names-only trust-boundary contract since the lease-renew plan's C1, 2026-11-01). Under the read lock
(a slot of the lessor's reader pool): `isPrimary`, `demotec` (a close-once channel, `demote_recv`,
through the lock's share of its ghost variable), the lease's lookup and its `revokec` (`leaseMeta`),
`le.cp` (`nil`: `clearRemainingTTL` is `false`); after it, `l.expired()` (stepped into: `Remaining`, with the token
back), and, if expired, the `select` on `revokec`, `demotec` and `stopC` (`lessorStopRecv`), each a
close-once channel whose receive completes only once it is closed (`once_recvAu`); under the write
lock (the guard), the lookup again, `refreshKeepLater()` (the fork's renewal fix: `refresh(0)` keeping a later expiry) and `RegisterOrUpdate` of a fresh item; then
`leaseRenewed.Inc()` (`leaseInit`'s counter) and `l.ttl`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Renew
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__isPrimary
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__refreshKeepLater
public import Spec.go_etcd_io.etcd.server.v3.lease.LeaseExpiredNotifier__RegisterOrUpdate
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.NotifCell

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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.lessor.Renew.wp_proof
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refreshKeepLater.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG)) :
    lease.lessor.Renew.spec (GF := GF) (hG := hG) := by
  intro lp γl id
  wp_start as ⟨#Hinv, #Hpool, Htt, %Hb⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave Hli : (leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, -, -, -, -, ⟨-, ⟨%crn, #Hcrn, #Hcrns⟩⟩, -, -, -, -, #Hnp, -⟩
  iunfold leaseErrVar at Hnf Hnp
  icases Hnf with ⟨%enf, #Henf, -⟩
  icases Hnp with ⟨%enp, #Henp, -⟩
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrdi⟩
  -- a reader slot borrowed from the pool with the token, for the read lock
  iapply fupd_wp
  imod lease.lessorRdPool_borrow γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Htt]
    with ⟨Hrdo, Hback⟩
  · iframe #; iframe
  imodintro
  (try wp_auto)
  iunfold lessorRdOf at Hrdo
  icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
  ihave %Heq := lessorPin_agree γl lp lp' $$ [$Hpin $Hpin']
  subst Heq
  iunfold lessorRd at Hrd
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I', %rd0, %L', Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx,
    Hhist⟩
  iunfold lessorExtra at Hx
  icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt, #Hstr, Htm⟩
  (try wp_auto)
  wp_apply (hPrim lp dc _) $$ [$Hpkg $Hdc] as Hdc
  by_cases hdc : dc = chan.nil
  · -- not the primary
    subst hdc
    simp only [decide_true, Bool.not_true, Bool.not_false]
    (try wp_auto)
    wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp Hmeta
        Hbl Hdt Htm Hhist] as Hrd
    · inext
      iunfold lessorMu
      iexists lm, im, M, I', rd0, L'
      iframe Hlm HM Him HI Hrdf Ha Hg Hhist
      isplitr
      · ipureintro; exact HL
      iframe Hsz Hls
      iunfold lessorExtra; iexists chan.nil, np, h, hx, bl; iframe; iframe Hstr
    iapply fupd_wp
    imod Hback $$ [Hrd] with Htt
    · iunfold lessorRdOf; iexists lp; iframe Hpin; iunfold lessorRd; iexact Hrd
    imodintro
    (try wp_auto)
    iapply HΦ
    iframe Htt
    iright; ileft
    iexists enp; iframe Henp; (try (ipureintro; rfl))
  simp only [hdc, decide_false, Bool.not_false, Bool.not_true]
  -- `demotec`: a close-once channel, out of the lessor's `demotec` invariant
  iunfold demoteTie at Hdt
  icases Hdt with ⟨%γr', #Hpr', Hgv, #Hout⟩
  wp_auto_lc 1
  iapply fupd_wp
  imod demote_recv γr'.2.2.2.2.2.2.1 _ dc hdc $$ [$Hlc1 $Hgv $Hout] with ⟨Hgv, %γtd, #Hdr⟩
  imodintro
  ihave Hdt : demoteTie γl _ dc $$ [Hgv]
  · iunfold demoteTie; iexists γr'; iframe Hpr' Hout Hgv
  wp_apply (wp_map_lookup1 LeaseID.ty (go.GoType.PointerType Lease.ty) lm M id) $$ HM as HM
  cases hM : M.lookup id with
  | none =>
    simp only [Option.getD_none]
    (try wp_auto)
    wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp Hmeta
        Hbl Hdt Htm Hhist] as Hrd
    · inext
      iunfold lessorMu
      iexists lm, im, M, I', rd0, L'
      iframe Hlm HM Him HI Hrdf Ha Hg Hhist
      isplitr
      · ipureintro; exact HL
      iframe Hsz Hls
      iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe; iframe Hstr
    iapply fupd_wp
    imod Hback $$ [Hrd] with Htt
    · iunfold lessorRdOf; iexists lp; iframe Hpin; iunfold lessorRd; iexact Hrd
    imodintro
    (try wp_auto)
    iapply HΦ
    iframe Htt
    iright; iright
    iexists enf; iframe Henf; (try (ipureintro; rfl))
  | some l =>
    simp only [Option.getD_some]
    ihave #Hlo := BigSepM.bigSepM_lookup hM $$ Hls
    ihave #Hlo' := Hlo
    iunfold isLeaseObj at Hlo'
    icases Hlo' with ⟨%Hnn, -⟩
    -- the lease's `revokec`, from its `leaseMeta` (persistent)
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x _) hM).1 $$ Hmeta
      with ⟨Hml, Hmeta⟩
    iunfold leaseMeta at Hml
    icases Hml with ⟨#HID, #Httl, #Hrc, Hrem, Hexp, #HexG⟩
    ihave Hmeta := Hmeta $$ [Hrem Hexp]
    · iunfold leaseMeta; iframe HID Httl Hrc Hrem Hexp HexG
    icases Hrc with ⟨%rc, #Hrc, #Hrr⟩
    simp only [Hnn, decide_false]
    (try wp_auto)
    wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp Hmeta
        Hbl Hdt Htm Hhist] as Hrd
    · inext
      iunfold lessorMu
      iexists lm, im, M, I', rd0, L'
      iframe Hlm HM Him HI Hrdf Ha Hg Hhist
      isplitr
      · ipureintro; exact HL
      iframe Hsz Hls
      iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe; iframe Hstr
    iapply fupd_wp
    imod Hback $$ [Hrd] with Htt
    · iunfold lessorRdOf; iexists lp; iframe Hpin; iunfold lessorRd; iexact Hrd
    imodintro
    (try wp_auto)
    -- `l.expired()`: `l.Remaining() <= 0`, stepped into (its `Remaining` with the token back)
    wp_method_call
    wp_call
    (try wp_auto)
    imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
    wp_apply (hRem γl l none none clockMinReading _ (.inl rfl)) $$ [$Hmin0 $Hpkg $Hlo $Htt] as %d ⟨Htt, -, -⟩
    · isplitr
      · ipureintro; exact Hb
      isplitr
      · simp only [expiryFrag]; itrivial
      iapply leaseAnchor_none_intro
    (try wp_auto)
    wp_if_destruct
    · -- expired: wait for the revocation, the demotion or the stop
      iunfold lessorStopRecv at Hstr
      icases Hstr with ⟨⟨%sc, %γts, #Hsc, #Hsr⟩, -⟩
      iunfold revokeRecv at Hrr
      icases Hrr with ⟨%γtr, #Hrr⟩
      iunfold onceRecv at Hrr Hdr Hsr
      icases Hrr with ⟨%γcr, #Hchr, #Hcir⟩
      icases Hdr with ⟨%γcd, #Hchd, #Hcid⟩
      icases Hsr with ⟨%γcs, #Hchs, #Hcis⟩
      (try wp_auto)
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_cons.2
      isplit
      · -- `revokec` closed: the lease was revoked
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, rc, γcr
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hchr
        iapply once_recvAu γcr γtr _ $$ Hcir
        iintro %v
        (try wp_auto)
        iapply HΦ
        iframe Htt
        iright; iright
        iexists enf; iframe Henf; (try (ipureintro; rfl))
      iapply BigAndL.bigAndL_cons.2
      isplit
      · -- `demotec` closed: demoted
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dc, γcd
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hchd
        iapply once_recvAu γcd γtd _ $$ Hcid
        iintro %v
        (try wp_auto)
        iapply HΦ
        iframe Htt
        iright; ileft
        iexists enp; iframe Henp; (try (ipureintro; rfl))
      iapply BigAndL.bigAndL_cons.2
      isplit
      · -- `stopC` closed: stopped
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sc, γcs
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hchs
        iapply once_recvAu γcs γts _ $$ Hcis
        iintro %v
        (try wp_auto)
        iapply HΦ
        iframe Htt
        iright; ileft
        iexists enp; iframe Henp; (try (ipureintro; rfl))
      iapply BigAndL.bigAndL_nil.2
      itrivial
    -- not expired (or after the wait): the write lock, through the guard
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
    iunfold lessorMu at HR
    icases HR with ⟨%lm, %im, %M, %I, %rd0, %L, Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx,
      Hhist⟩
    iunfold lessorExtra at Hx
    icases Hx with ⟨%dc2, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt, #Hstr', Htm⟩
    imod (notif_wopen lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot] with ⟨Hnp, Hnot, Hntk⟩
    (try wp_auto)
    -- (lease-fix9, 2026-12-08) `if le.demotec != demotec`: a `Demote` (and any `Promote` after it) since the
    -- first section replaced the channel; the renewal is refused (`ErrNotPrimary`), the lock given back
    by_cases hdd : dc2 = dc
    rotate_left
    · simp only [hdd, decide_false, Bool.not_false]
      (try wp_auto)
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hdt Htm Hhist]
      · iframe #
        inext
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe Hlm HM Him HI Hrdf Ha Hg Hhist
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        iunfold lessorExtra; iexists dc2, np, h, hx, bl; iframe; iframe Hstr'
      (try wp_auto)
      iapply HΦ
      iframe Htt
      iright; ileft
      iexists enp; iframe Henp; (try (ipureintro; rfl))
    subst dc2
    simp only [eq_self, _root_.decide_true, Bool.not_true]
    (try wp_auto)
    wp_apply (wp_map_lookup1 LeaseID.ty (go.GoType.PointerType Lease.ty) lm M id) $$ HM as HM
    cases hM' : M.lookup id with
    | none =>
      simp only [Option.getD_none]
      (try wp_auto)
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hdt Htm Hhist]
      · iframe #
        inext
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe Hlm HM Him HI Hrdf Ha Hg Hhist
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe; iframe Hstr'
      (try wp_auto)
      iapply HΦ
      iframe Htt
      iright; iright
      iexists enf; iframe Henf; (try (ipureintro; rfl))
    | some l' =>
      simp only [Option.getD_some]
      ihave #Hlo2 := BigSepM.bigSepM_lookup hM' $$ Hls
      ihave #Hlo2' := Hlo2
      iunfold isLeaseObj at Hlo2'
      icases Hlo2' with ⟨%Hnn2, -⟩
      simp only [Hnn2, decide_false]
      -- the fix's second `l.expired()`, under the write lock (a lease the revoke loop found expired is
      -- not renewed under the same claim): `Remaining` again, with the token
      (try wp_auto)
      wp_method_call
      wp_call
      (try wp_auto)
      imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
      wp_apply (hRem γl l' none none clockMinReading _ (.inl rfl)) $$ [$Hmin0 $Hpkg $Hlo2 $Htt] as %d2 ⟨Htt, -, -⟩
      · isplitr
        · ipureintro; exact Hb
        isplitr
        · simp only [expiryFrag]; itrivial
        iapply leaseAnchor_none_intro
      (try wp_auto)
      wp_if_destruct
      · -- expired under the lock: unlock, then wait for the revocation, the demotion or the stop
        icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM').1 $$ Hmeta
          with ⟨Hml, Hmeta⟩
        iunfold leaseMeta at Hml
        icases Hml with ⟨#HID2, #Httl2, #Hrc2, Hrem2, Hexp2, #HexG2⟩
        ihave Hmeta := Hmeta $$ [Hrem2 Hexp2]
        · iunfold leaseMeta; iframe HID2 Httl2 Hrc2 Hrem2 Hexp2 HexG2
        icases Hrc2 with ⟨%rc2, #Hrc2, #Hrr2⟩
        imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
        wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
            Hmeta Hbl Hdt Htm Hhist]
        · iframe #
          inext
          iunfold lessorMu
          iexists lm, im, M, I, rd0, L
          iframe Hlm HM Him HI Hrdf Ha Hg Hhist
          isplitr
          · ipureintro; exact HL
          iframe Hsz Hls
          iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe; iframe Hstr'
        (try wp_auto)
        iunfold lessorStopRecv at Hstr
        icases Hstr with ⟨⟨%sc, %γts, #Hsc, #Hsr⟩, -⟩
        iunfold revokeRecv at Hrr2
        icases Hrr2 with ⟨%γtr, #Hrr2⟩
        iunfold onceRecv at Hrr2 Hdr Hsr
        icases Hrr2 with ⟨%γcr, #Hchr, #Hcir⟩
        icases Hdr with ⟨%γcd, #Hchd, #Hcid⟩
        icases Hsr with ⟨%γcs, #Hchs, #Hcis⟩
        (try wp_auto)
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, rc2, γcr
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hchr
          iapply once_recvAu γcr γtr _ $$ Hcir
          iintro %v
          (try wp_auto)
          iapply HΦ
          iframe Htt
          iright; iright
          iexists enf; iframe Henf; (try (ipureintro; rfl))
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, _, γcd
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hchd
          iapply once_recvAu γcd γtd _ $$ Hcid
          iintro %v
          (try wp_auto)
          iapply HΦ
          iframe Htt
          iright; ileft
          iexists enp; iframe Henp; (try (ipureintro; rfl))
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sc, γcs
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hchs
          iapply once_recvAu γcs γts _ $$ Hcis
          iintro %v
          (try wp_auto)
          iapply HΦ
          iframe Htt
          iright; ileft
          iexists enp; iframe Henp; (try (ipureintro; rfl))
        iapply BigAndL.bigAndL_nil.2
        itrivial
      icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM').1 $$ Hmeta
        with ⟨Hml, Hmeta⟩
      iunfold leaseMeta at Hml
      icases Hml with ⟨#HID, ⟨%t, #Httl⟩, #Hrc, Hrem, ⟨%e, %oa0, Hexp, #Hoa0, Hxe⟩, #HexG⟩
      (try wp_auto)
      wp_apply (hRefresh l' (W64 0) t (DFrac.own 1) DFrac.discard e (fun _ _ => iprop(True))) $$
        [$Hpkg $Hrem $Httl $Hexp $HexG] as ⟨Hrem, -, %ne, %ra, Hexp, #Hra, -⟩
      · iapply Clock.readAU_true
      -- (milestone 2d) the lessor's record of the expiry follows it
      imod (lessorTimeMu_update (GF := GF) γl _ _ id (xv e)
        (xv (if _root_.Perennial.time.Time.after ne e then ne else e))) $$ [$Htm $Hxe] with ⟨Htm, Hxe⟩
      (try wp_auto)
      iStructNamed «$r0»
      ipersist id
      iunfold notifierAt at Hnot
      icases Hnot with ⟨%Mn, Hnot⟩
      imod (preceipt_zero (GF := GF)) with #Hz0
      wp_apply (hReg np «$r0_ptr» _ (W64 0) Mn 0) $$ [$Hpkg $Hz0 $Hnot id time index] as ⟨-, Hnot⟩
      · ileft; iunfold lwtAt; iframe; iframe #
      (try wp_auto)
      ihave Hmeta := Hmeta $$ [Hrem Hexp Hxe]
      · iunfold leaseMeta
        iframe HID HexG Hrc
        isplitr
        · iexists t; iexact Httl
        isplitl [Hrem]
        · iexact Hrem
        -- the later of the two: the new reading's anchor, or the kept expiry's
        by_cases hlater : _root_.Perennial.time.Time.after ne e = true
        · rw [if_pos hlater]; iexists ne, (some ra); iframe Hexp Hxe; iexact Hra
        · rw [if_neg hlater]; iexists e, oa0; iframe Hexp Hxe; iexact Hoa0
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hdt Htm Hhist]
      · iframe #
        inext
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe Hlm HM Him HI Hrdf Ha Hg Hhist
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe; iframe Hstr'
      (try wp_auto)
      iunfold counterSpec at Hcrns
      icases Hcrns with #Hcrns
      wp_apply Hcrns
      (try wp_auto)
      iapply HΦ
      iframe Htt
      ileft
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
