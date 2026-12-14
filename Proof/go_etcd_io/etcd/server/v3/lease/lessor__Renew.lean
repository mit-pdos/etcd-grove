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
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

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

/-- (#90 pg49, S8b) **`Renew`'s mint, as its post states it**: the renewal mints' token and live-set witness (under a
later, which the credit strips), with the promise of every send time up to the refresh's reading `aτ`, give the
`nil` arm's mint for the caller's optional send time `oτ0` (reached before the reading, `hτ`). -/
theorem renew_mintPost (γl : GName) (id : w64) (oτ0 : Option Nat) (c : Nat) (t : w64) (aτ : Nat)
    (hτ : ∀ τ0 : Nat, oτ0 = some τ0 → ((τ0 : Nat) : Rat) ≤ (aτ : Rat)) :
    £ 1 ∗ (∃ (ε n : Nat) (x : XEntry), renewTok (GF := GF) γl id ε n x ∗
        ▷ (∃ k : Nat, lessorWv (GF := GF) γl k [id] ε) ∗
        ⌜c ≤ ε ∧ x.t = sint.Z t ∧ (xS3 → ∀ τ0 : Rat, τ0 ≤ (aτ : Rat) →
          τ0 + ((sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho) ≤ x.E)⌝) ∗
      ▷ ttlRec γl id (sint.Z t) ⊢
      |={⊤}=> (⌜xS3⌝ -∗ ∃ (ε n k : Nat) (x : XEntry),
          renewTok γl id ε n x ∗ lessorWv γl k [id] ε ∗ ⌜c ≤ ε ∧ x.t = sint.Z t⌝ ∗
          ttlRec γl id (sint.Z t) ∗
          (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntilK (τ0 : Rat) t ≤ x.E⌝)) := by
  iintro ⟨Hlc, ⟨%ε, %n, %x, #Htok, Hw, %hx⟩, #HtR⟩
  ihave Hw2 := later_sep.2 $$ [$Hw $HtR]
  imod (lc_fupd_elim_later (E := ⊤)) $$ Hlc Hw2 with ⟨⟨%k, #Hw⟩, #HtR⟩
  imodintro
  iintro %hS
  iexists ε, n, k, x
  iframe Htok Hw HtR
  isplitr
  · ipureintro; exact ⟨hx.1, hx.2.1⟩
  iintro %τ0 %hτ0
  ipureintro
  unfold promiseUntilK
  exact hx.2.2 hS _ (hτ τ0 hτ0)

theorem lease.lessor.Renew.wp_proof
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refreshKeepLater.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG)) :
    lease.lessor.Renew.spec (GF := GF) (hG := hG) := by
  intro lp γl id oτ0 c ans0
  wp_start as ⟨#Hinv, #Hpool, Htt, %Hb, #HτX, #Hc, #Hans0⟩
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
    -- (#90 keepAliveOnce R (2)) the lookup missed: the anchors' evidence, from the lock's history
    icases lessorHist_gone γl _ M I' ans0 id hM $$ [$Hhist $Hans0] with ⟨Hhist, #Hgone⟩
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
    iexists enf
    isplitr
    · iexact Henf
    isplitr
    · ipureintro; rfl
    ileft; iexact Hgone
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
    wp_apply (hRem false (fun h => absurd h (by decide)) γl l none none clockMinReading _ (.inl rfl)) $$ [$Hmin0 $Hpkg $Hlo $Htt] as %d ⟨Htt, -, -⟩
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
        iapply once_recvAuP γcr γtr _ _ $$ Hcir
        iintro %v #Hrev
        (try wp_auto)
        iapply HΦ
        iframe Htt
        iright; iright
        iexists enf
        isplitr
        · iexact Henf
        isplitr
        · ipureintro; rfl
        iright; iexact Hrev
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
      -- (#90 keepAliveOnce R (2)) the lookup missed: the anchors' evidence, from the lock's history
      icases lessorHist_gone γl _ M I ans0 id hM' $$ [$Hhist $Hans0] with ⟨Hhist, #Hgone⟩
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
      iexists enf
      isplitr
      · iexact Henf
      isplitr
      · ipureintro; rfl
      ileft; iexact Hgone
    | some l' =>
      simp only [Option.getD_some]
      ihave #Hlo2 := BigSepM.bigSepM_lookup hM' $$ Hls
      ihave #Hlo2' := Hlo2
      iunfold isLeaseObj at Hlo2'
      icases Hlo2' with ⟨%Hnn2, -⟩
      simp only [Hnn2, decide_false]
      -- (#90 r36) the lease's state, opened before the re-check: its expiry `e` and the lessor's record of it
      icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM').1 $$ Hmeta
        with ⟨Hml, Hmeta⟩
      iunfold leaseMeta at Hml
      icases Hml with ⟨#HID, ⟨%t, #Httl⟩, #Hrc, Hrem, ⟨%e, %oa0, Hexp, #Hoa0, Hxe⟩, #HexG⟩
      -- the fix's second `l.expired()`, under the write lock (a lease the revoke loop found expired is
      -- not renewed under the same claim): `Remaining` again, with the token
      wp_auto_lc 1
      wp_method_call
      wp_call
      (try wp_auto)
      imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
      -- (#90 r36) before it, under S3 with a monotonic record, the peek (`lessorTimeMuT_peek`): the record frozen
      -- (no seal of its segment until the append), or sealed, and the clock past its monotonic value: the
      -- re-check runs at that bound (`xClockPast_lb`, the `▷` stripped with the credit), which refutes the seal
      ihave Hmode : |={⊤}=> xexpFrag (GF := GF) γl id 1 (xv e) ∗ ∃ r1 : w64, machineClockLb r1 ∗
          ((lessorTimeMuT γl M dc 1 ∗ (⌜¬ xS3⌝ ∨ ∃ s : w64,
              globalAddr _root_.Perennial.time.startNano ↦□ s ∗
              ⌜xvMono (xv e) ∧ sint.Z e.ext' + sint.Z s ≤ sint.Z r1⌝)) ∨
            (⌜xS3⌝ ∗ lessorTimeMuF γl M dc id ∗ £ 1)) $$ [Htm Hxe Hlc1]
      · by_cases hSm : xS3 ∧ xvMono (xv e)
        · imod (lessorTimeMuT_peek (GF := GF) γl M dc id (xv e) ⊤ (fun _ _ => CoPset.mem_full) hSm.1 hSm.2)
            $$ [$Hrdi $Htm $Hxe] with ⟨Hxe, (⟨Htm, %s, #Hs, Hlat⟩ | Hf)⟩
          · imod (lc_fupd_elim_later (E := ⊤)) $$ Hlc1 Hlat with ⟨#Hcp, %Hcp2⟩
            icases (xClockPast_lbAt (GF := GF) _) $$ Hcp with ⟨%r1, #Hr1, %Hr1le⟩
            imodintro
            iframe Hxe
            iexists r1
            isplitl []
            · iexact Hr1
            ileft
            iframe Htm
            iright
            iexists s
            iframe Hs
            ipureintro
            exact ⟨hSm.2, Hr1le⟩
          · imodintro
            iframe Hxe
            iexists clockMinReading
            iframe Hmin0
            iright
            iframe Hf Hlc1
            ipureintro
            exact hSm.1
        · by_cases hS0 : xS3
          · -- (#90 r39) under S3 a record without a monotonic reading is frozen too (`lessorTimeMuT_freeze`):
            -- no start of the epoch is needed (`lessorTimeMuT_wall` asked one, which `nx = true` withholds)
            imod (lessorTimeMuT_freeze (GF := GF) γl M dc id (xv e) ⊤ (fun _ _ => CoPset.mem_full) hS0 hdc
              (fun h => hSm ⟨hS0, h⟩)) $$ [$Hrdi $Htm $Hxe] with ⟨Hxe, Hf⟩
            imodintro
            iframe Hxe
            iexists clockMinReading
            iframe Hmin0
            iright
            iframe Hf Hlc1
            ipureintro
            exact hS0
          · imodintro
            iframe Hxe
            iexists clockMinReading
            iframe Hmin0
            ileft
            iframe Htm
            ileft
            ipureintro
            exact hS0
      iapply fupd_wp
      imod Hmode with ⟨Hxe, %r1, #Hr1, Hmode⟩
      imodintro
      wp_apply (hRem false (fun h => absurd h (by decide)) γl l' (some (DFrac.own (1 : Qp).half, e)) none r1 _ (.inl rfl))
        $$ [$Hr1 $Hpkg $Hlo2 $Htt Hexp] as %d2 ⟨Htt, Hexp, %e2, %He2, -, #HLb, -⟩
      · isplitr
        · ipureintro; exact Hb
        isplitl [Hexp]
        · simp only [expiryFrag]; iexact Hexp
        iapply leaseAnchor_none_intro
      have he2 : e = e2 := He2 _ rfl
      subst he2
      simp only [expiryFrag]
      (try wp_auto)
      wp_if_destruct
      · -- expired under the lock: the record unchanged (the freeze lifted), unlock, then wait for the revocation,
        -- the demotion or the stop
        ihave Htm : |={⊤}=> lessorTimeMuT (GF := GF) γl M dc 1 $$ [Hmode]
        · icases Hmode with (⟨Htm, -⟩ | ⟨-, Hf, -⟩)
          · imodintro; iexact Htm
          · iapply (lessorTimeMuF_unfreeze (GF := GF) γl M dc id ⊤ (fun _ _ => CoPset.mem_full))
              $$ [$Hrdi $Hf]
        iapply fupd_wp
        imod Htm
        imodintro
        ihave Hmeta := Hmeta $$ [Hrem Hexp Hxe]
        · iunfold leaseMeta
          iframe HID Hrc Hrem HexG
          isplitr
          · iexists t; iexact Httl
          iexists e, oa0; iframe Hexp Hxe Hoa0
        icases Hrc with ⟨%rc2, #Hrc2, #Hrr2⟩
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
          iapply once_recvAuP γcr γtr _ _ $$ Hcir
          iintro %v #Hrev
          (try wp_auto)
          iapply HΦ
          iframe Htt
          iright; iright
          iexists enf
          isplitr
          · iexact Henf
          isplitr
          · ipureintro; rfl
          iright; iexact Hrev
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
      -- not expired: the refresh (H4: `remainingTTL` is `0`, so its TTL is `l.ttl`'s `t`)
      have hd2 : 0 < sint.Z d2 := by
        rename_i hc
        have h0 : sint.Z (W64 0 : w64) = 0 := by decide
        simp at hc
        omega
      (try wp_auto)
      wp_apply (hRefresh l' (W64 0) t (DFrac.own 1) DFrac.discard e
          (fun τ' _ => iprop(⌜∀ τ0 : Nat, oτ0 = some τ0 → ((τ0 : Nat) : Rat) ≤ (τ' : Rat)⌝))) $$
        [$Hpkg $Hrem $Httl $Hexp $HexG] as ⟨Hrem, -, %ne, %ra, Hexp, #Hra, %Hτ, -, %Hp2, %Hp3, -, -⟩
      · iapply (realTimeLbX_readAU (GF := GF) oτ0 clockMinReading)
        iexact HτX
      have hrt : (if 0 < sint.Z (W64 0 : w64) then (W64 0 : w64) else t) = t := by
        have h0 : sint.Z (W64 0 : w64) = 0 := by decide
        simp
      rw [hrt] at Hp3 Hp2
      -- (milestone 2d) the lessor's record of the expiry follows it: without S3 the tie is vacuous; under S3 a
      -- record without a monotonic reading has its wall past Go's window (`lessorTimeMuT_wall`), which the
      -- refresh keeps (`after_wall_false`); a sealed one was refuted by the re-check; a frozen one gets the
      -- renewal's entry (`lessorTimeMuT_renew`)
      -- (#90 pg76, S8c (B)) the lease's TTL record (the last snapshot's tie), under the readers' later
      icases Hhist with ⟨%γrh, %hsh, #Hprh, Hhh, %Hlasth, HLt⟩
      imod (lessor_ttlRec (GF := GF) γl γrh _ hsh M I id l' t ⊤ (fun _ _ => CoPset.mem_full) Hlasth hM')
        $$ [$Hrdi $Hprh $Hhh $Httl] with ⟨Hhh, #HtR⟩
      ihave Hhist : iprop(∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR (GF := GF) γl γr ∗
          monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝ ∗
          lessorLtMu γl 1 hs) $$ [Hhh HLt]
      · iexists γrh, hsh; iframe Hprh Hhh HLt; ipureintro; exact Hlasth
      ihave Hupd : |={⊤}=> lessorTimeMuT (GF := GF) γl M dc 1 ∗
          xexpFrag γl id 1 (xv (if _root_.Perennial.time.Time.after ne e then ne else e)) ∗
          (⌜xS3⌝ -∗ ∃ (ε n k : Nat) (x : XEntry),
            renewTok γl id ε n x ∗ lessorWv γl k [id] ε ∗ ⌜c ≤ ε ∧ x.t = sint.Z t⌝ ∗
            ttlRec γl id (sint.Z t) ∗
            (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntilK (τ0 : Rat) t ≤ x.E⌝)) $$ [Hmode Hxe]
      · by_cases hS : xS3
        rotate_left
        · icases Hmode with (⟨Htm, -⟩ | ⟨%hSm, -⟩)
          · imod (lessorTimeMuT_update_noS3 (GF := GF) γl M dc id _ _ ⊤ (fun _ _ => CoPset.mem_full) hS)
              $$ [$Hrdi $Htm $Hxe] with ⟨Htm, Hxe⟩
            imodintro
            iframe Htm Hxe
            iintro %h
            exact absurd h hS
          · exact absurd hSm hS
        icases Hmode with (⟨Htm, Hsd⟩ | ⟨%hSm, Hf, Hlc⟩)
        · icases (lessorTimeMuT_ttl (GF := GF) γl M dc 1 id l' t hS hdc hM') $$ [$Htm $Httl] with ⟨Htm, %Htc⟩
          have hn : ne.hasMono = true := by
            refine Hp3 ?_ Htc.1 Htc.2
            exact hS _
          icases Hsd with (%hnm | ⟨%s, #Hs, %Hsl⟩)
          · exact absurd hS hnm
          · -- sealed: the re-check, at a bound past the seal's value, found the lease not expired
            ihave #HnE := remainingLb_pos (GF := GF) hd2 $$ HLb
            iexfalso
            iapply (seal_notExpired_false (GF := GF) e r1 s ((xvMono_xv e).mp Hsl.1) Hsl.2)
              $$ [$Hs $HnE]
        · icases (lessorTimeMuF_ttl (GF := GF) γl M dc id id l' t hS hdc hM') $$ [$Hf $Httl] with ⟨Hf, %Htc⟩
          have hn : ne.hasMono = true := by
            refine Hp3 ?_ Htc.1 Htc.2
            exact hS _
          ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
          · iPkgInit
          ihave ⟨%s0, %mono0, #Hs0, -, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
          have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
          ihave #Hra2 := Hra
          icases (leaseAnchor_xAnchor (GF := GF) ra) $$ Hra2 with ⟨-, #Hsa⟩
          icombine Hs0 Hsa gives %Es
          rw [Es] at hs0
          -- (#90 pg49) the refresh's new expiry is its reading plus the TTL (`hnw`, the mints' bound)
          have hT : ttlDurationZ (sint.Z t) = sint.Z t * 1000000000 := by
            have := Htc.1; have := Htc.2
            simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
          have hNe : sint.Z ne.ext' + sint.Z ra.s = sint.Z ra.mono + sint.Z t * 1000000000 := by
            rw [← hT]; exact (Hp2 (hS _) hn).1
          by_cases hem : xvMono (xv e)
          · have he : e.hasMono = true := (xvMono_xv e).mp hem
            have hwm : xvMono (xv (if _root_.Perennial.time.Time.after ne e then ne else e)) := by
              rw [xvMono_xv]; split <;> assumption
            have hw : xv (if _root_.Perennial.time.Time.after ne e then ne else e) ≠ xvForever :=
              fun h => xvMono_forever (h ▸ hwm)
            have hlater : xvMono (xv e) → sint.Z (xv e).2 + sint.Z ra.s ≤
                sint.Z (if _root_.Perennial.time.Time.after ne e then ne else e).ext' + sint.Z ra.s := by
              intro _
              show sint.Z e.ext' + sint.Z ra.s ≤ _
              split
              · next hc => have := after_mono_lt ne e hn he hc; omega
              · omega
            have hnw : xS3 → sint.Z ra.mono + sint.Z t * 1000000000 ≤
                sint.Z (if _root_.Perennial.time.Time.after ne e then ne else e).ext' + sint.Z ra.s := by
              intro _
              split
              · omega
              · next hc =>
                have hge : sint.Z ne.ext' ≤ sint.Z e.ext' := by
                  simp only [_root_.Perennial.time.Time.after, _root_.Perennial.time.Time.before, hn, he,
                    Bool.and_self, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at hc
                  omega
                omega
            imod (lessorTimeMuT_renewMint (GF := GF) γl M dc id l' t (xv e)
                (xv (if _root_.Perennial.time.Time.after ne e then ne else e)) ra
                (sint.Z (if _root_.Perennial.time.Time.after ne e then ne else e).ext' + sint.Z ra.s) ⊤
                (fun _ _ => CoPset.mem_full) hM' hdc hS (fun h => absurd hem h) hw hwm hlater
                (by rw [if_pos hwm]; rfl) (sint.Z t) Htc.1 Htc.2 hs0 (fun _ h => absurd hwm h) c hnw)
              $$ [$Hrdi $Hf $Hxe $Httl $Hra $Hc $HtR] with ⟨Htm, Hxe, Hmint⟩
            imod (renew_mintPost (GF := GF) γl id oτ0 c t ra.τ Hτ) $$ [$Hlc $Hmint $HtR] with Hmint
            imodintro
            iframe
          · -- (#90 r39) frozen without a monotonic reading: replaced only when the refresh is `After` it, so its wall
            -- is not past Go's window (`after_wall_false`), as `lessorTimeMuT_renew` asks; else kept, unfrozen
            have he : e.hasMono = false := Bool.eq_false_iff.mpr (fun h => hem ((xvMono_xv e).mpr h))
            by_cases haf : _root_.Perennial.time.Time.after ne e = true
            · have hW : ¬ xWall (xv e) := fun hW => by rw [after_wall_false ne e hn he hW] at haf; cases haf
              have hwm : xvMono (xv (if _root_.Perennial.time.Time.after ne e then ne else e)) := by
                rw [if_pos haf, xvMono_xv]; exact hn
              have hw : xv (if _root_.Perennial.time.Time.after ne e then ne else e) ≠ xvForever :=
                fun h => xvMono_forever (h ▸ hwm)
              have hnw : xS3 → sint.Z ra.mono + sint.Z t * 1000000000 ≤
                  sint.Z (if _root_.Perennial.time.Time.after ne e then ne else e).ext' + sint.Z ra.s := by
                intro _; rw [if_pos haf]; omega
              imod (lessorTimeMuT_renewMint (GF := GF) γl M dc id l' t (xv e)
                  (xv (if _root_.Perennial.time.Time.after ne e then ne else e)) ra
                  (sint.Z (if _root_.Perennial.time.Time.after ne e then ne else e).ext' + sint.Z ra.s) ⊤
                  (fun _ _ => CoPset.mem_full) hM' hdc hS (fun _ => hW) hw hwm (fun h => absurd h hem)
                  (by rw [if_pos hwm]; rfl) (sint.Z t) Htc.1 Htc.2 hs0 (fun _ h => absurd hwm h) c hnw)
                $$ [$Hrdi $Hf $Hxe $Httl $Hra $Hc $HtR] with ⟨Htm, Hxe, Hmint⟩
              imod (renew_mintPost (GF := GF) γl id oτ0 c t ra.τ Hτ) $$ [$Hlc $Hmint $HtR] with Hmint
              imodintro
              iframe
            · -- (#90 pg49) kept: the record stays, the history gets a `.renew` entry anyway (its mint)
              rw [if_neg haf]
              imod (lessorTimeMuT_renewKeepMint (GF := GF) γl M dc id l' t (xv e) ra ⊤
                  (fun _ _ => CoPset.mem_full) hM' hdc hS hem Htc.1 c)
                $$ [$Hrdi $Hf $Hxe $Httl $Hra $Hc $HtR] with ⟨Htm, Hxe, Hmint⟩
              imod (renew_mintPost (GF := GF) γl id oτ0 c t ra.τ Hτ) $$ [$Hlc $Hmint $HtR] with Hmint
              imodintro
              iframe
      iapply fupd_wp
      imod Hupd with ⟨Htm, Hxe, Hmint⟩
      imodintro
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
      -- (#90 T1) the TTL positive (`lessorTtls`)
      ihave #Hstr2 := Hstr'
      icases Hstr2 with ⟨-, -, #Htts⟩
      ihave %Htpos := lessorTtls_pos (GF := GF) lp M id l' t hM' $$ [$Htts $Httl]
      iapply HΦ
      iframe Htt
      ileft
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact Htpos
      iexact Hmint

end proof

end EtcdGrove
end Perennial
