/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Promote.lean` (prove-ps2-promote, 2026-11-21;
a names-only trust-boundary axiom until then: float arithmetic, a float-to-integer conversion and
`sort.Sort` over `Remaining()`). Under the write lock (the guard): a fresh `demotec`, a close-once
channel (its invariant and token allocated at the `make`), swapped into the lessor's `demotec`
invariant (`promote_swap`), after the old channel, if set, is closed as `Demote` closes it
(`demote_close`; lease-fix11, 2026-12-08: until then the old channel's token was dropped and the
channel never closed); every lease of the map
refreshed, registered with the expiry notifier (a fresh item) and its checkpoint scheduled
(`leaseMeta`); then, with `leaseRevokeRate` or more leases, `unsafeLeases`, the sort of
`leasesByExpiry` (`sorter_byExpiry`, with the level-0 token), and a pass over the sorted leases:
`Remaining()` of each (the token again), and for each lease past the window's target the delay
`promoteDelay` (lease-fix10, 2026-12-08: in integers, where upstream's float arithmetic was
Perennial's uninterpreted `FloatOps` and its conversion any value) and `addDurationSat(delay, extend)`,
and the same refresh, registration and scheduling, through the lease's `leaseMeta` in the lock's map
(each lease of the slice is in the map).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Promote
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__unsafeLeases
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__scheduleCheckpointIfNeeded
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__refresh
public import Spec.go_etcd_io.etcd.server.v3.lease.promoteDelay
public import Spec.go_etcd_io.etcd.server.v3.lease.addDurationSat
public import Spec.go_etcd_io.etcd.server.v3.lease.LeaseExpiredNotifier__RegisterOrUpdate
public import Proof.go_etcd_io.etcd.server.v3.lease.SortByExpiry
public import Proof.go_etcd_io.etcd.server.v3.lease.NotifCell
public import Proof.go_etcd_io.etcd.server.v3.lease.DemoteClose
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeAppend
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie
public import Proof.ReceiptTactics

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

/-- **The new `demotec` `c` swapped into the lessor's `demotec` invariant** (`Promote`, under the
write lock, with the lock's half of its ghost variable `γd`): the variable set to `c` (both
halves), `c`'s close token put in; the old channel's token, if any, dropped. `Promote` calls it at
`dc = nil` since lease-fix11 (2026-12-08): it first closes a set old channel (`demote_close`). -/
theorem promote_swap (γd γt : GName) (dc c : GoChan) :
    £ 1 ∗ ghostVar (GF := GF) γd (1 : Qp).half dc ∗ inv demoteOuterN (demoteOuter γd) ∗
      onceRecv c γt ∗ token γt ⊢ |={⊤}=> ghostVar γd (1 : Qp).half c := by
  iintro ⟨Hlc, Hv, #Hout, #Hrecv, Htok⟩
  iinv Hout with Ho Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑demoteOuterN) $$ Hlc Ho with Ho
  iunfold demoteOuter at Ho
  icases Ho with ⟨%dc', Hv', -⟩
  imod ghostVar_update_halves c _ _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Htok] with -
  · inext; iunfold demoteOuter; iexists c; iframe Hv'; iright; iexists γt; iframe Hrecv Htok
  imodintro
  iexact Hv

/-- A key of `keys.take (p + 1)` other than the `p`-th is one of `keys.take p` (`Promote`'s first loop). -/
theorem lease.take_step_mem {ks : List w64} {p : Int} {k id : w64} (hk : ks[p.toNat]? = some k)
    (h : id ∈ ks.take (p + 1).toNat) (hne : id ≠ k) : id ∈ ks.take p.toNat := by
  rcases Int.lt_or_le p 0 with hp | hp
  · have h0 : (p + 1).toNat = 0 := by omega
    rw [h0] at h; simp at h
  · have h1 : (p + 1).toNat = p.toNat + 1 := by omega
    rw [h1, List.take_add_one, hk] at h
    simp only [List.mem_append, Option.toList_some, List.mem_singleton] at h
    rcases h with h | h
    · exact h
    · exact absurd h hne

set_option maxHeartbeats 1000000 in
theorem lease.lessor.Promote.wp_proof
    (hUL : lease.lessor.unsafeLeases.spec (GF := GF) (hG := hG))
    (hSort : sort.«Sort».gapLessSpec (GF := GF) (hG := hG))
    (hLen : lease.leasesByExpiry.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.leasesByExpiry.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.leasesByExpiry.Swap.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refresh.spec (GF := GF) (hG := hG))
    (hPD : lease.promoteDelay.spec (GF := GF) (hG := hG))
    (hADS : lease.addDurationSat.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG))
    (hSched : lease.lessor.scheduleCheckpointIfNeeded.spec (GF := GF) (hG := hG)) :
    lease.lessor.Promote.spec (GF := GF) (hG := hG) := by
  intro lp γl d ε
  wp_start as ⟨#Hinv, #Hcfg, Htt, Heh, %Hb, %Hrb, %Hd0, %HdM, #HWp⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrdi⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I, %rd0, %L, Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx, Hhist⟩
  iunfold lessorExtra at Hx
  icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt, #Hstr, Htm⟩
  -- (milestone 2d) the time share at `nil` (it does not depend on `demotec` yet): the loops below name it
  ihave Htm := lessorTimeMu_dc (GF := GF) γl M dc chan.nil 1 $$ Htm
  -- (ruling 1 (a)) a promotion starts a fresh epoch: both halves move to `ε + 1`
  imod (lessorTimeMu_bump (GF := GF) γl M chan.nil ε ⊤) $$ [$Htm $Heh] with ⟨Htm, Heh, -⟩
  -- (#90 r11 item 1) fresh at `ε + 1` until the first loop's first reading records the epoch's start
  imod (notif_wopen lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot] with ⟨Hnp, Hnot, Hntk⟩
  (try wp_auto)
  -- (lease-fix11) the old `demotec`, if set, closed (`demote_close`), as `Demote` does: the variable
  -- of the lessor's `demotec` invariant to `nil` in both cases
  iunfold demoteTie at Hdt
  icases Hdt with ⟨%γr, #Hpr, Hgv, #Hout⟩
  by_cases hdc : dc = chan.nil
  all_goals first
    | (subst hdc
       simp only [_root_.decide_true, Bool.not_true]
       (try wp_auto))
    | (simp only [hdc, decide_false, Bool.not_false]
       wp_auto_lc 1
       wp_apply (demote_close dc γr.2.2.2.2.2.2.1 hdc) $$ [$Hlc1 $Hgv $Hout] as Hgv
       (try wp_auto))
  all_goals
    -- the fresh `demotec`: a close-once channel, swapped into the lessor's invariant
    wp_apply +noauto chan.wp_make1 (V := Unit) as %c %γc ⟨#Hch, -, Hown⟩
    imod (token_alloc (GF := GF)) with ⟨%γt, Htok⟩
    imod (inv_alloc onceChanN ⊤ (onceChanInv γc γt)) $$ [Hown] with #Hci
    · inext; iunfold onceChanInv; iexists .Idle; dsimp only; iframe Hown
    ihave #Hrecv : onceRecv (GF := GF) c γt $$ []
    · iunfold onceRecv; iexists γc; iframe Hch Hci
    wp_auto_lc 1
    iapply fupd_wp
    imod promote_swap γr.2.2.2.2.2.2.1 γt chan.nil c $$ [$Hlc1 $Hgv $Hout $Hrecv $Htok] with Hgv
    imodintro
    (try wp_auto)
    ipersist le
    ipersist extend
    -- every lease refreshed, registered with the notifier, its checkpoint scheduled; (#90 r17) a bound of the clock
    -- threaded through the refreshes (each reads at or after it)
    imod (machineClockLb_min (L := hG.goose_localGS)) with #HminA
    -- (#90 r19) `startNano`'s value `s0` (the keys' offset), and the leases' remaining TTLs and TTLs by id, for the
    -- bridge: each refreshed lease's expiry meets its first fact (`firstFact`)
    ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
    · iPkgInit
    ihave ⟨%s0, %mono0, #Hs0, #Hlb0, -⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
    icases (lease.leaseMetaF_init (GF := GF) γl M) $$ Hmeta with ⟨%Rm, %Tw, %HRm, Hmeta⟩
    -- (#90 r24) the persistent receipt counts the first loop's steps, 64 per lease
    imod (preceipt_zero (GF := GF)) with #Hk0
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (K := w64) (V := Loc) (fun (ks : List w64) (p : Int) =>
        iprop(∃ (x : Loc) (mτ : w64), "l" ∷ l_ptr ↦ x ∗
          "Hmeta" ∷ ([∗map] id ↦ l ∈ M, lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id)
            (fun e => id ∈ ks.take p.toNat → lease.firstFact s0 (sint.Z d) (Rm id) (Tw id) (sint.Z mτ) e)) ∗
          "Htm" ∷ ((⌜p = 0⌝ ∗ lessorTimeMuFresh (GF := GF) γl M (ε + 1)) ∨
            (lessorTimeMu γl M chan.nil 1 ∗ promoteStarted γl (ε + 1) (sint.Z d) mτ)) ∗
          "Hnp" ∷ lF go!"leaseExpiredNotifier" lp ↦ np ∗ "Hnot" ∷ notifierAt np 1 ∗
          "Hcp" ∷ lF go!"cp" lp ↦ func.nil ∗
          "Hh" ∷ (∃ (h' : GoSlice) (hx' : List (Loc × w64)), lF go!"leaseCheckpointHeap" lp ↦ h' ∗
            queueAt h' hx' 1) ∗
          "Hclk" ∷ machineClockLb mτ ∗ "Hk" ∷ ⧖ (64 * p.toNat))) $$ HM
    iintro %keys %Hkeys
    isplitl [l Hmeta Htm Hnp Hnot Hcp Hh Hhq]
    · iexists _, clockMinReading
      iframe l
      isplitl [Hmeta]
      · iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
          (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i) (fun _ => True))
          (fun {i x} _ => lease.leaseMetaF_mono γl i x _ _ (fun _ _ h => by simp at h)))
        iexact Hmeta
      iframe
      -- (#90 r18) and, once started, the start kept (`promoteStarted`, at the loop's clock bound)
      isplitl [Htm]
      · ileft; isplitr
        · ipureintro; rfl
        iexact Htm
      isplitl [Hh Hhq]
      · iexists h, hx; iframe
      isplitr
      · iexact HminA
      iapply (preceipt_mono (m := 64 * (0 : Int).toNat) (n := 0) (by omega))
      iexact Hk0
    isplitr
    · imodintro
      iintro %p %k %o ⟨%Hkp, %Ho⟩ HP
      icases HP with ⟨%x0, %mτ, HP⟩
      iNamed HP
      icases Hk with #Hk
      icases Hh with ⟨%h1, %hx1, Hh, Hhq⟩
      ihave #Hmτ := Hclk
      -- (#90 r24) a receipt at each counted instruction the iteration walks through, its callees' included
      wp_tick_store Hk l
      wp_tick_loadp Hk extend
      wp_tick_load Hk l
      wp_tick Hk
      icases (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
          (fun e => i ∈ keys.take p.toNat → lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mτ) e)) Ho).1 $$
        Hmeta with ⟨Hml, Hmeta⟩
      iunfold lease.leaseMetaF at Hml
      icases Hml with ⟨#HID, #Httl, #Hrc, Hrem, ⟨%e, %oa0, Hexp, -, Hxe, -⟩, #HexG⟩
      wp_apply +noauto (hRefresh o d (Rm k) (Tw k) (DFrac.own 1) DFrac.discard e mτ (fun _ _ => iprop(True)) _) $$
        [$Hpkg $Hk $Hrem $Httl $Hexp $HexG $Hmτ]
        as ⟨#Hk1, Hrem, -, %e', %ra, Hexp, #Hra, -, %Hr0a, -, %Hs3a, %Hin, -⟩
      · iapply Clock.readAU_true
      -- (#90 r19) the bridge's fact of this lease: in class, a monotonic expiry with its key in range
      ihave ⟨-, #Hsa0⟩ := leaseAnchor_xAnchor (GF := GF) ra $$ Hra
      icombine Hs0 Hsa0 gives %Hs0a
      ihave %Hpos := leaseAnchor_mono_lt (GF := GF) ra $$ Hra
      have Hff : lease.firstFact s0 (sint.Z d) (Rm k) (Tw k) (sint.Z ra.mono) e' :=
        lease.firstFact_refresh (m := ra.mono) Hs0a.symm (Int.le_refl _) (fun hS => (Hpos (hS _)).1)
          (fun hS => Hin (hS _)) (fun hS hm => (Hs3a (hS _) hm).1)
      ihave ⟨#Hmra, -, -⟩ := leaseAnchor_some_elim (GF := GF) ra $$ Hra
      -- (#90 r11 item 1) the epoch's start, at the first reading; (#90 r18) kept, at or before this reading
      ihave Htm : iprop(lessorTimeMuFresh (GF := GF) γl M (ε + 1) ∨
          (lessorTimeMu γl M chan.nil 1 ∗ promoteStarted γl (ε + 1) (sint.Z d) mτ)) $$ [Htm]
      · icases Htm with (⟨-, Htm⟩ | Htm)
        · ileft; iexact Htm
        · iright; iexact Htm
      imod (lessorTimeMu_startP (GF := GF) γl M chan.nil (ε + 1) (sint.Z d) ra mτ Hr0a ⊤
        (fun _ _ => CoPset.mem_full)) $$ [$Hrdi $Hra $Htm] with ⟨Htm, #Hst⟩
      -- (#90 r18) this refresh's `.promote` entry meets the floor at the epoch's start (what its append needs)
      ihave ⟨#Hxa, -⟩ := leaseAnchor_xAnchor (GF := GF) ra $$ Hra
      ihave #Hst' := Hst
      iunfold promoteStarted at Hst'
      icases Hst' with ⟨%sa1, -, #Hsxa1, -, %Hsa1⟩
      ihave %Hpair1 := xAnchor_pairOk (GF := GF) sa1 (ra.mono, ra.τ) $$ [$Hsxa1 $Hxa]
      have _Hfloor1 : xS3 → e'.hasMono = true → 0 ≤ sint.Z d →
          floorOk (sa1.2 : Rat) (sint.Z d) (promoteEntry (ε + 1) (ra.mono, ra.τ) (sint.Z e'.ext' + sint.Z ra.s)
            (sint.Z (if 0 < sint.Z (Rm k) then Rm k else Tw k))) := fun hS hmono hD0 =>
        promote_floor_first_at hD0 (sint_range64 d).2 (Hpair1 hS) Hsa1.1 (Hs3a (hS _) hmono).1
          (Hs3a (hS _) hmono).2
      -- (milestone 2d) the lessor's record of the expiry follows it
      imod (lessorTimeMu_update (GF := GF) γl _ _ k (xv e) (xv e')) $$ [$Htm $Hxe] with ⟨Htm, Hxe⟩
      ihave Htm : iprop((⌜p + 1 = 0⌝ ∗ lessorTimeMuFresh (GF := GF) γl M (ε + 1)) ∨
          (lessorTimeMu γl M chan.nil 1 ∗ promoteStarted γl (ε + 1) (sint.Z d) ra.mono)) $$ [Htm]
      · iright; iframe Htm; iexact Hst
      wp_tick_load Hk1 l
      wp_tick Hk1
      wp_tick_loadp Hk1 HID
      wp_tick_load Hk1 l
      wp_tick Hk1
      wp_load
      wp_tick Hk1
      wp_tick Hk1
      wp_tick Hk1
      wp_tick Hk1
      wp_tick Hk1
      wp_tick Hk1
      wp_to_instr
      wp_alloc_auto
      wp_tick Hk1
      wp_tick_alloc Hk1 item_ptr item
      wp_tick_store Hk1 item
      wp_tick_load Hk1 item
      wp_tick_loadp Hk1 le
      wp_tick Hk1
      wp_tick_load Hk1 Hnp
      wp_tick Hk1
      iStructNamed «$r0»
      ipersist id
      iunfold notifierAt at Hnot
      icases Hnot with ⟨%Mn, Hnot⟩
      wp_apply +noauto (hReg np «$r0_ptr» _ (W64 0) Mn _) $$ [$Hpkg $Hk1 $Hnot id time index] as ⟨#Hk2, Hnot⟩
      · ileft; iunfold lwtAt; iframe; iframe #
      wp_tick_load Hk2 l
      wp_tick_loadp Hk2 le
      wp_tick Hk2
      wp_apply +noauto (hSched lp o func.nil h1 hx1 k (Rm k) (Tw k) (DFrac.own 1) (DFrac.own 1) DFrac.discard) $$
        [$Hpkg $Hcfg $Hcp $Hh $Hhq $HID $Hrem $Httl] as ⟨Hcp, Hh, Hrem, -⟩
      ihave #Hk3 : iprop(⧖ (64 * (p + 1).toNat)) $$ []
      · iapply (preceipt_mono (m := 64 * (p + 1).toNat) (n := 64 * p.toNat + 71) (by omega))
        iexact Hk2
      (try wp_auto)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      ihave Hclk : machineClockLb ra.mono $$ []
      · iexact Hmra
      iexists o, ra.mono
      iframe
      isplitl
      rotate_left
      · iexact Hk3
      iapply (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take (p + 1).toNat → lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z ra.mono) e))
        Ho).2
      isplitl [Hrem Hexp Hxe]
      · iunfold lease.leaseMetaF
        iframe HID Httl Hrc HexG Hrem
        iexists e', (some ra); iframe Hexp Hxe Hra
        ipureintro; intro _; exact Hff
      iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
        (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
          (fun e => i ∈ keys.take p.toNat → lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mτ) e))
        (fun {i x} hi => lease.leaseMetaF_mono γl i x _ _ (fun e h hm =>
          lease.firstFact_le (h (lease.take_step_mem Hkp hm (lease.lookup_delete_ne hi).1)) Hr0a)))
      iexact Hmeta
    iintro HP HM
    icases HP with ⟨%x0, %mT, HP⟩
    iNamed HP
    -- (#90 r24) the first loop's count: 64 receipts per lease
    ihave %Hk64 := preceipt_lt _ $$ Hk
    -- (#90 r19) every lease refreshed: each lease's expiry meets its first fact at the loop's last bound `mT`
    have Hmem : ∀ (i : w64) (x : Loc), M.lookup i = some x →
        i ∈ keys.take ((GMap.size M : Nat) : Int).toNat := by
      intro i x hi
      have h1 : ((GMap.size M : Nat) : Int).toNat = keys.length := by have := Hkeys.2.1; omega
      rw [h1, List.take_of_length_le (Nat.le_refl _)]
      exact (Hkeys.1 i).2 (Option.isSome_iff_exists.2 ⟨x, hi⟩)
    ihave Hmeta := BigSepM.bigSepM_mono (PROP := IProp GF)
      (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take ((GMap.size M : Nat) : Int).toNat →
          lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e))
      (Ψ := fun i x => iprop(∃ e, ⌜lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e⌝ ∗
        lsF go!"expiry" x ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE (GF := GF) γl i x e))
      (fun {i x} hi => (lease.leaseMetaF_mono γl i x _ _ (fun e h => h (Hmem i x hi))).trans
        (lease.leaseMetaF_E γl i x _ _ _ (HRm i))) $$ Hmeta
    -- (#90 r18) the epoch started, unless the map is empty
    ihave Htm : iprop(lessorTimeMu (GF := GF) γl M chan.nil 1 ∗
        (⌜GMap.size M = 0⌝ ∨ promoteStarted γl (ε + 1) (sint.Z d) mT)) $$ [Htm]
    · icases Htm with (⟨%h0, Htm⟩ | ⟨Htm, #Hst⟩)
      · isplitl [Htm]
        · iapply lessorTimeMuFresh_weak; iexact Htm
        ileft; ipureintro; omega
      · iframe Htm; iright; iexact Hst
    icases Htm with ⟨Htm, Hst0⟩
    icases Hh with ⟨%h1, %hx1, Hh, Hhq⟩
    wp_auto
    ihave #Hcfg' := Hcfg
    iunfold lessorCfg at Hcfg'
    icases Hcfg' with ⟨%mt, %cpp, %cl, %ci, %lg, %rr, -, -, -, -, -, -, -, #Hrr, %Hrr0, -⟩
    wp_apply (wp_map_len_lt lm M (DFrac.own 1)) $$ [$HM] as ⟨HM, %Hmlt⟩
    (try wp_auto)
    by_cases hlt : sint.Z (W64 (GMap.size M)) < sint.Z rr
    · -- fewer leases than the revoke rate: no pile-up, return
      simp only [hlt, _root_.decide_true]
      (try wp_auto)
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      ihave Hmeta := BigSepM.bigSepM_mono (PROP := IProp GF)
        (Φ := fun i x => iprop(∃ e, ⌜lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e⌝ ∗
          lsF go!"expiry" x ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE (GF := GF) γl i x e))
        (Ψ := fun i x => leaseMeta (GF := GF) γl i x 1)
        (fun {i x} _ => by
          iintro ⟨%e, -, H⟩
          iapply (lease.leaseMeta_splitE (GF := GF) γl i x).2
          iexists e; iexact H) $$ Hmeta
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hgv Hhist Htm]
      · iframe #
        inext
        ihave Htm := lessorTimeMu_dc (GF := GF) γl M _ c 1 $$ Htm
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe
        iframe Hsz Hls
        isplitr
        · ipureintro; exact HL
        iunfold lessorExtra
        iexists c, np, h1, hx1, bl
        iframe
        iframe Hstr
        iunfold demoteTie
        iexists γr
        iframe Hpr Hout Hgv
      (try wp_auto)
      iapply HΦ
      iframe Htt Heh
    simp only [hlt, decide_false]
    (try wp_auto)
    -- the leases, sorted by their remaining time
    ihave %Hszlt := preceipt_lt _ $$ Hsz
    wp_apply (hUL lp lm M 1) $$ [$Hpkg $Hlm $HM] as %sl %ls ⟨Hlm, HM, Hsl, %Hls0⟩
    obtain ⟨Hnd, Hpairs⟩ := Hls0
    have Hlen : ls.length = GMap.size M := by
      rw [GMap.size_eq_length M (ls.map Prod.snd) Hnd, List.length_map]
      intro k
      constructor
      · intro hk
        obtain ⟨⟨l, k'⟩, hmem, rfl⟩ := List.mem_map.1 hk
        rw [(Hpairs k' l).1 hmem]; rfl
      · intro hk
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hk
        exact List.mem_map.2 ⟨(l, k), (Hpairs k l).2 hl, rfl⟩
    ihave #Hobjs : [∗list] x ∈ ls, isLeaseObj (GF := GF) γl x.1 $$ [Hls]
    · iapply (lease.bigSepM_pairs (P := fun _ l => isLeaseObj (GF := GF) γl l) M ls Hpairs)
      iexact Hls
    (try wp_auto)
    ihave #Hpsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
    · iPkgInit
    ihave #HobjsF : [∗list] p ∈ ls.map Prod.fst, isLeaseObj (GF := GF) γl p $$ [Hobjs]
    · rw [BigSepL.bigSepL_map]; iexact Hobjs
    -- (#90 r24) the sort's lease bound from the first loop's count, `64·|M| < receiptBound` (`Hk64`; with the
    -- server's `receiptBound ≤ 2^48`, fewer than `2^42` leases)
    have hlen62 : ls.length ≤ 2 ^ 62 := by
      have h64 := Hk64
      simp only [Int.toNat_natCast] at h64
      omega
    -- (#90 r16) the lessor's halves of the leases' expiries lent to the sort (`leaseMeta_lendE`); the sort keyed
    -- when its premises hold (`promoteSortC`, decided classically), one sorter state either way (`sorter_promote`);
    -- (#90 r17) the sort's start `T0` the first loop's last clock bound
    icases (lease.leaseMeta_lendP (GF := GF) γl
      (fun i e => lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e) ls M Hnd Hpairs) $$ Hmeta
      with ⟨%E, Hex, HmE, %HfE⟩
    -- (#90 r19) **the bridge**: in class (`xClass` over the leases' TTLs and remaining TTLs), under S3 and with
    -- `leasesNoExpiry` false, the keyed sort's premises hold (for the swap's start record, made only in class)
    have _Hbridge : ∀ mt rr : Int, ¬ leasesNoExpiry → xS3 →
        xClass mt rr (sint.Z d) (fun id => some (sint.Z (Tw id))) (fun id => some (sint.Z (Rm id))) →
        lease.promoteSortC ls s0 E (sint.Z mT) := fun _ _ hne hS hC =>
      lease.promote_bridge_class HfE hne hS hC
    ihave #HmT := Hclk
    ihave #Hsorter := lease.sorter_promote hLen hLess hSwap γl sl ls Hb (DFrac.own (1 : Qp).half) E s0
      (sint.Z mT) $$ [$Hpkg $HobjsF $Hs0]
    ihave Hstart := lease.sortStart_promote (GF := GF) ls s0 E mT hlen62 $$ HmT
    wp_apply (hSort (Loc × w64) _ (lease.sorterRE sl ls (DFrac.own (1 : Qp).half) E) ls
        (lease.promoteSortG ls s0 E (sint.Z mT))) $$ [Hsl Htt Hex Hstart] as %ls' ⟨HR, Hout⟩
    · iframe #
      unfold lease.sorterRE
      iframe
      ipureintro
      exact List.Perm.refl ls
    unfold lease.sorterRE
    icases HR with ⟨Hsl, Htt, %Hp, Hex⟩
    -- (#90 r17) the sort's end `T1` and the bound `mS` after it; under the keyed premise, the output near-sorted
    imod (lease.sortOut_promote (GF := GF) ls ls' s0 E (sint.Z mT)) $$ Hout with ⟨%T1, %mS, #HmS, %HT1⟩
    have Hlen' : ls'.length = GMap.size M := by rw [← Hlen]; exact Hp.length_eq
    ihave #Hobjs' : [∗list] x ∈ ls', isLeaseObj (GF := GF) γl x.1 $$ [Hobjs]
    · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (Φ := fun (x : Loc × w64) => isLeaseObj (GF := GF) γl x.1)
        Hp.symm).1
      iexact Hobjs
    have Hpairs' : ∀ (id : w64) (l : Loc), (l, id) ∈ ls' ↔ M.lookup id = some l := fun id l =>
      Hp.mem_iff.trans (Hpairs id l)
    have Hnd' : (ls'.map Prod.snd).Nodup := (Hp.map Prod.snd).nodup_iff.2 Hnd
    -- (#90 r17) the halves stay lent through the second loop: a lease still to come keeps its `leaseMetaE` at `E`
    ihave HmP := lease.pend_init (GF := GF) γl ls' E M
      (fun id l hl => List.mem_map.2 ⟨(l, id), (Hpairs' id l).2 hl, rfl⟩) $$ HmE
    (try wp_auto)
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    rw [List.length_map, Hlen'] at Hsll
    have Hsz1 : 0 < GMap.size M := by
      have h1 : sint.Z (W64 (GMap.size M)) = GMap.size M := by word
      omega
    -- (#90 r18) the epoch's start, recorded by the first loop: at or before the sort's start `mT`
    icases Hst0 with (%h0 | #Hst0)
    · exfalso; omega
    iunfold promoteStarted at Hst0
    icases Hst0 with ⟨%sa, #Hes, #Hsxa, #Hsrt, %Hsa⟩
    obtain ⟨a0, Ha0⟩ : ∃ a0, ls'[0]? = some a0 :=
      ⟨_, List.getElem?_eq_getElem (by omega : 0 < ls'.length)⟩
    have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by word
    simp only [Hb0, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index sl (sint.Z (W64 0)) (ls'.map Prod.fst) (DFrac.own 1) a0.1 (by word))
      $$ [$Hsl] as Hsl
    · ipureintro; rw [List.getElem?_map]; show (ls'[0]?).map _ = _; rw [Ha0]; rfl
    ihave #Ho0 := BigSepL.bigSepL_lookup Ha0 $$ Hobjs'
    -- the first lease's half lent to its `Remaining()`
    icases (BigSepL.bigSepL_lookup_acc (Φ := fun _ (p : Loc × w64) =>
        iprop(lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2)) Ha0).1 $$ Hex with ⟨Hfa, Hex⟩
    ihave Hfa := (lease.expiryFrag_some (GF := GF) a0.1 (DFrac.own (1 : Qp).half) (E a0.2)).2 $$ Hfa
    wp_apply (hRem γl a0.1 (some (DFrac.own (1 : Qp).half, E a0.2)) none mS _ (.inl rfl))
      $$ [$HmS $Hpkg $Ho0 $Htt $Hfa] as %rem0 ⟨Htt, Hfa, %ea0, %Hea0, -, -, #Hat0⟩
    · isplitr
      · ipureintro; exact Hb
      iapply leaseAnchor_none_intro
    ihave Hfa := (lease.expiryFrag_some (GF := GF) a0.1 (DFrac.own (1 : Qp).half) (E a0.2)).1 $$ Hfa
    ihave Hex := Hex $$ Hfa
    rw [list_set_lookup_self ls' 0 a0 Ha0]
    ihave ⟨%mτ0, #Hmτ0, %HmSτ0, %Hrf0⟩ := lease.remainingAt_clk (GF := GF) ea0 mS rem0 s0 $$ [$Hs0 $HmS $Hat0]
    have Hea0' : E a0.2 = ea0 := Hea0 _ rfl
    rw [← Hea0'] at Hrf0
    (try wp_auto)
    ipersist targetExpiresPerSecond
    -- the pass over the sorted leases
    ihave IH : iprop(∃ (n : w64) (bw nw : _root_.Perennial.time.Duration) (ex : w64) (lv : Loc) (mτ : w64),
        "i" ∷ i_ptr ↦ n ∗ "baseWindow" ∷ baseWindow_ptr ↦ bw ∗ "nextWindow" ∷ nextWindow_ptr ↦ nw ∗
        "expires" ∷ expires_ptr ↦ ex ∗ "l" ∷ l_ptr ↦ lv ∗
        "Hh" ∷ (∃ (h' : GoSlice) (hx' : List (Loc × w64)), lF go!"leaseCheckpointHeap" lp ↦ h' ∗
          queueAt h' hx' 1) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n⌝ ∗
        "%Hpi" ∷ ⌜lease.promoteLoopInv ls ls' s0 E (sint.Z mT) T1 rr (sint.nat n) (sint.Z mτ) bw nw ex⌝ ∗
        "#Hclk" ∷ machineClockLb mτ ∗
        "Hex" ∷ ([∗list] p ∈ ls'.drop (sint.nat n), lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
        "HmP" ∷ ([∗map] id ↦ l ∈ M, lease.pendMeta (GF := GF) γl ls' E (sint.nat n) id l))
        $$ [i baseWindow nextWindow expires l Hh Hhq Hex HmP]
    · iexists W64 0, rem0, rem0 + W64 1000000000, W64 0, _, mτ0
      rw [show sint.nat (W64 0) = 0 by decide, List.drop_zero]
      iframe
      isplitl [Hh Hhq]
      · iexists h1, hx1; iframe
      isplitr
      · ipureintro; word
      isplitr
      · ipureintro; exact lease.promoteLoop_init Hp HT1 Ha0 HmSτ0 Hrf0
      iexact Hmτ0
    wp_for IH
    wp_if_destruct
    · -- the lease at `n`
      replace Hif : sint.Z n < sint.Z sl.len := by
        first | exact Hif | exact of_decide_eq_true (GoGlobalContext.intoVal_inj_bool Hif)
      have Hlt : sint.nat n < ls'.length := by word
      obtain ⟨a, Ha⟩ : ∃ a, ls'[sint.nat n]? = some a := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by
        have h : sint.Z (n + W64 1) = sint.Z n + 1 := by word
        show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1
        rw [h]; omega
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index sl (sint.Z n) (ls'.map Prod.fst) (DFrac.own 1) a.1 Hn) $$ [$Hsl] as Hsl
      · ipureintro; rw [List.getElem?_map]; show (ls'[sint.nat n]?).map _ = _; rw [Ha]; rfl
      ihave #Hoa := BigSepL.bigSepL_lookup Ha $$ Hobjs'
      have hM : M.lookup a.2 = some a.1 := (Hpairs' a.2 a.1).1 (List.mem_of_getElem? Ha)
      -- (#90 r17) its half, still at the sort's value, lent to its `Remaining()`
      icases (lease.pend_take (GF := GF) γl ls' E M (sint.nat n) a Ha Hnd' hM) $$ [$Hex $HmP]
        with ⟨Hha, HpE, Hex, Hw⟩
      ihave Hfa := (lease.expiryFrag_some (GF := GF) a.1 (DFrac.own (1 : Qp).half) (E a.2)).2 $$ Hha
      (try wp_auto)
      wp_apply (hRem γl a.1 (some (DFrac.own (1 : Qp).half, E a.2)) none mτ _ (.inl rfl))
        $$ [$Hclk $Hpkg $Hoa $Htt $Hfa] as %rem ⟨Htt, Hfa, %ea, %Hea, -, -, #Hat⟩
      · isplitr
        · ipureintro; exact Hb
        iapply leaseAnchor_none_intro
      ihave Hha := (lease.expiryFrag_some (GF := GF) a.1 (DFrac.own (1 : Qp).half) (E a.2)).1 $$ Hfa
      ihave ⟨%mτ', #Hmτ', %Hττ', %Hrf⟩ := lease.remainingAt_clk (GF := GF) ea mτ rem s0 $$ [$Hs0 $Hclk $Hat]
      have Hea' : E a.2 = ea := Hea _ rfl
      rw [← Hea'] at Hrf
      have hn62 : ((sint.nat n : Nat) : Int) < 2 ^ 62 := by
        have : (sint.nat n : Int) = sint.Z n := by show ((sint.Z n).toNat : Int) = _; omega
        omega
      -- the lease back to `leaseMeta`, at the lent value
      ihave Hml := (lease.leaseMeta_splitE (GF := GF) γl a.2 a.1).2 $$ [Hha HpE]
      · iexists (E a.2); iframe
      (try wp_auto)
      wp_if_destruct
      · -- past the window: a new window from this lease
        ihave HmP := Hw $$ Hml
        wp_for_post
        iframe
        iexists n + W64 1, rem, rem + W64 1000000000, W64 1, a.1, mτ'
        rw [hn1]
        iframe
        isplitr
        · ipureintro; word
        isplitr
        · ipureintro; exact lease.promoteLoop_newwin Hp (fun h => (HT1 h).1) Hpi Ha Hττ' Hrf
        iexact Hmτ'
      have Hw1 : ¬ sint.Z nw < sint.Z rem := Hif
      wp_if_destruct
      · -- within the window's target
        ihave HmP := Hw $$ Hml
        wp_for_post
        iframe
        iexists n + W64 1, bw, nw, ex + W64 1, a.1, mτ'
        rw [hn1]
        iframe
        isplitr
        · ipureintro; word
        isplitr
        · ipureintro; exact lease.promoteLoop_count Hpi Hττ' hn62
        iexact Hmτ'
      (try wp_auto)
      -- piled up: `delay := promoteDelay(expires, target, remaining - baseWindow)` (lease-fix10: in
      -- integers), then the same refresh, by `addDurationSat(delay, extend)`
      have Hw2 : ¬ sint.Z (ex + W64 1) ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) := Hif
      wp_apply hPD as %dl %Hdl
      (try wp_auto)
      wp_apply hADS as %da %Hda
      (try wp_auto)
      iunfold leaseMeta at Hml
      icases Hml with ⟨#HID, ⟨%t, #Httl⟩, #Hrc, Hrem, ⟨%e, %oa0, Hexp, -, Hxe⟩, #HexG⟩
      icases Hh with ⟨%h2, %hx2, Hh, Hhq⟩
      -- (#90 r17) read at or after the window's reading
      imod (preceipt_zero (GF := GF)) with #Hz0
      wp_apply (hRefresh a.1 _ (W64 0) t (DFrac.own 1) DFrac.discard e mτ' (fun _ _ => iprop(True)) 0) $$
        [$Hpkg $Hz0 $Hrem $Httl $Hexp $HexG $Hmτ'] as ⟨-, Hrem, -, %e', %ra, Hexp, #Hra, -, %Hr0a, -, %Hs3a, -⟩
      · iapply Clock.readAU_true
      ihave ⟨#Hmra, -, -⟩ := leaseAnchor_some_elim (GF := GF) ra $$ Hra
      -- (#90 r18) this piled refresh's `.promote` entry meets the floor at the epoch's start, under the keyed premise
      -- and an in-class rate (what its append needs)
      ihave ⟨#Hxa, -⟩ := leaseAnchor_xAnchor (GF := GF) ra $$ Hra
      ihave %Hpair := xAnchor_pairOk (GF := GF) sa (ra.mono, ra.τ) $$ [$Hsxa $Hxa]
      have _Hfloor : xS3 → e'.hasMono = true → lease.promoteSortC ls s0 E (sint.Z mT) → 2 ≤ sint.Z rr →
          sint.Z rr ≤ 1333333333 →
          floorOk (sa.2 : Rat) (sint.Z d) (promoteEntry (ε + 1) (ra.mono, ra.τ) (sint.Z e'.ext' + sint.Z ra.s)
            (sint.Z (if 0 < sint.Z (W64 0) then (W64 0) else t))) := by
        intro hS hmono hC hr1 hr2
        obtain ⟨hm, hns⟩ := Hs3a (hS _) hmono
        rw [Hda, sint_W64_addDurationSatZ] at hm hns
        exact lease.promoteLoop_floor_piled Hp (fun h => ⟨(HT1 h).1, (HT1 h).2.2⟩) Hpi Ha Hττ' Hrf hn62 Hw1 Hw2 Hdl
          (Hsa.2 hS) Hsa.1 Hr0a (Hpair hS) hm hns hC hr1 hr2
      -- (milestone 2d) the lessor's record of the expiry follows it
      imod (lessorTimeMu_update (GF := GF) γl _ _ a.2 (xv e) (xv e')) $$ [$Htm $Hxe] with ⟨Htm, Hxe⟩
      (try wp_auto)
      iStructNamed «$r0»
      ipersist id
      iunfold notifierAt at Hnot
      icases Hnot with ⟨%Mn, Hnot⟩
      wp_apply (hReg np «$r0_ptr» _ (W64 0) Mn 0) $$ [$Hpkg $Hz0 $Hnot id time index] as ⟨-, Hnot⟩
      · ileft; iunfold lwtAt; iframe; iframe #
      (try wp_auto)
      wp_apply (hSched lp a.1 func.nil h2 hx2 a.2 (W64 0) t (DFrac.own 1) (DFrac.own 1) DFrac.discard) $$
        [$Hpkg $Hcfg $Hcp $Hh $Hhq $HID $Hrem $Httl] as ⟨Hcp, Hh, Hrem, -⟩
      (try wp_auto)
      ihave Hml : leaseMeta (GF := GF) γl a.2 a.1 1 $$ [Hrem Hexp Hxe]
      · iunfold leaseMeta
        iframe HID Hrc HexG
        isplitr
        · iexists t; iexact Httl
        isplitl [Hrem]
        · iexact Hrem
        iexists e', (some ra); iframe Hexp Hxe; iexact Hra
      ihave HmP := Hw $$ Hml
      wp_for_post
      iframe
      iexists n + W64 1, bw, _, ex + W64 1, a.1, ra.mono
      rw [hn1]
      iframe
      isplitr
      · ipureintro; word
      isplitr
      · ipureintro
        exact lease.promoteLoop_pile Hp (fun h => ⟨(HT1 h).1, (HT1 h).2.2⟩) Hpi Ha Hττ' Hrf hn62 Hw1 Hw2 Hdl Hr0a
      iexact Hmra
    · -- the pass done: every lease back to `leaseMeta`; unlock (deferred) and return
      replace Hif : ¬ sint.Z n < sint.Z sl.len := by
        first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
      (try rw [if_pos (by simp [decide_eq_false Hif])])
      (try wp_auto)
      icases Hh with ⟨%h2, %hx2, Hh, Hhq⟩
      have hdone : ls'.length ≤ sint.nat n := by word
      ihave Hmeta := lease.pend_done (GF := GF) γl ls' E M (sint.nat n) hdone $$ HmP
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hgv Hhist Htm]
      · iframe #
        inext
        ihave Htm := lessorTimeMu_dc (GF := GF) γl M _ c 1 $$ Htm
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe
        iframe Hsz Hls
        isplitr
        · ipureintro; exact HL
        iunfold lessorExtra
        iexists c, np, h2, hx2, bl
        iframe
        iframe Hstr
        iunfold demoteTie
        iexists γr
        iframe Hpr Hout Hgv
      (try wp_auto)
      iapply HΦ
      iframe Htt Heh

end proof

end EtcdGrove
end Perennial
