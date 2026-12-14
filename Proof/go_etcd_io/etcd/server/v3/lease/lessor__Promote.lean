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

/-- (#90 r42) The `p`-th key is not among the first `p` (the keys are distinct). -/
theorem lease.not_mem_take_self {ks : List w64} {p : Int} {k : w64} (hnd : ks.Nodup)
    (hk : ks[p.toNat]? = some k) : k ∉ ks.take p.toNat := by
  intro hm
  have h1 : k ∈ ks.drop p.toNat := by
    have : (ks.drop p.toNat)[0]? = some k := by rw [List.getElem?_drop]; simpa using hk
    exact List.mem_of_getElem? this
  rw [← List.take_append_drop p.toNat ks] at hnd
  exact (List.nodup_append.1 hnd).2.2 k hm k h1 rfl

/-- (#90 r42) The first `p + 1` keys are the `p`-th and the first `p` (`Promote`'s first loop: the leases done). -/
theorem lease.take_succ_pred {ks : List w64} {p : Int} {k : w64} (hp : 0 ≤ p) (hk : ks[p.toNat]? = some k) :
    (fun id => id = k ∨ id ∈ ks.take p.toNat) = (fun id => id ∈ ks.take (p + 1).toNat) := by
  funext id
  have h1 : (p + 1).toNat = p.toNat + 1 := by omega
  rw [h1, List.take_add_one, hk]
  simp only [List.mem_append, Option.toList_some, List.mem_singleton]
  apply propext
  constructor
  · rintro (h | h)
    · exact .inr h
    · exact .inl h
  · rintro (h | h)
    · exact .inr h
    · exact .inl h

/-- (#90 r42) A fresh channel is not `nil` (as `context.isChan_ne_nil`). -/
theorem lease.isChan_ne_nil' (ch : GoChan) (γ : ChanNames) :
    isChan (GF := GF) ch γ Unit ⊢ ⌜ch ≠ chan.nil⌝ := by
  rw [isChan_unseal]
  iintro H
  iNamed H
  ipureintro; exact Hnotnull

/-- (#90 r42) The TTL a refresh adds at the remaining TTL `0` is the lease's TTL. -/
theorem lease.addedTTL_zero (x : Int) : addedTTL (sint.Z (W64 0)) x = x := if_neg (by decide)

/-- (#90 r42) `Promote`'s target `3·rr/4` over words, of the server's rate, is at least 746. -/
theorem lease.target_word_ge {rr : w64} (h1 : 995 ≤ sint.Z rr) (h2 : sint.Z rr ≤ 1333333333) :
    746 ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) := by
  have hm : sint.Z (W64 3 * rr) = 3 * sint.Z rr := by word
  have h4 : sint.Z (W64 4) = 4 := by decide
  rw [sint_sdiv_nonneg _ _ (by omega) (by omega), hm, h4]
  omega

/-- (#90 r42) The leases' TTLs, kept (persistent) out of the first loop's `leaseMetaF`s. -/
theorem lease.leaseMetaF_ttls (γl : GName) (M : GMap w64 Loc) (Rm Tw : w64 → w64) :
    ([∗map] id ↦ l ∈ M, lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id) (fun _ => True)) ⊢
      ([∗map] id ↦ l ∈ M, lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id) (fun _ => True)) ∗
        [∗map] id ↦ l ∈ M, lsF go!"ttl" l ↦□ Tw id := by
  refine (BigSepM.bigSepM_mono (PROP := IProp GF)
    (Φ := fun id l => lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id) (fun _ => True))
    (Ψ := fun id l => iprop(lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id) (fun _ => True) ∗
      lsF go!"ttl" l ↦□ Tw id))
    (fun {i x} _ => ?_)).trans (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1
  unfold lease.leaseMetaF
  iintro ⟨#H1, #Ht, #H3, Hr, He, #H6⟩
  isplitl [Hr He]
  · iframe H1 Ht H3 Hr He H6
  · iexact Ht

/-- (#90 r42) **`Promote`'s end, the epoch started** (`lessorTimeMuQ_done`, `lessorTimeMuP_finish` at the start
anchor `sa`, the class `xS3 ∧ nx = false` at the lessor's no-expiry bit `nx` (nx, D1: until 2026-12-11
`xS3 ∧ ¬ leasesNoExpiry`), proved under S3 with leases expiring). (S7c, ruling #84 7603320159)
In the class, the start recorded (`epochStart_rec`), at or after a bound `X` of the start's real time. -/
theorem lease.promote_finishQ (γl : GName) (M : GMap w64 Loc) (c : GoChan) (εn : Nat) (D mb : Int)
    (Dn : w64 → Prop) (sa : w64 × Nat) (hall : ∀ id, (M.lookup id).isSome → Dn id) (X : Rat)
    (hX : X ≤ (sa.2 : Rat)) (nx : Bool) :
    lessorRdInv (GF := GF) γl ∗ xAnchor sa ∗
      lessorTimeMuQ γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) D mb Dn ∗
      □ (∀ τs : Rat, ∀ ms : Int, epochRec γl εn τs ms D -∗ ⌜X ≤ τs⌝ -∗ lessorWs γl εn) ∗ lessorNx γl nx ⊢
      |={⊤}=> lessorTimeMuT γl M c 1 ∗ (⌜xS3⌝ -∗ lessorNx γl false -∗
        ∃ (τs : Rat) (ms D' : Int), epochRec γl εn τs ms D' ∗ ⌜X ≤ τs⌝) := by
  iintro ⟨#Hri, #Hxa, Hq, #HWs, #Hnx⟩
  ihave Hp := lessorTimeMuQ_done (GF := GF) γl M c εn _ _ D mb Dn hall $$ Hq
  -- (#90 pg86, W4) the caller's start pin's fact, at the start this records (`X ≤ sa.2`)
  ihave Hw1 : iprop(epochRec (GF := GF) γl εn (sa.2 : Rat) (sint.Z sa.1) D -∗ lessorWs γl εn) $$ []
  · iintro #Hr
    ihave H2 := HWs $$ %(sa.2 : Rat) %(sint.Z sa.1) Hr
    iapply H2
    ipureintro; exact hX
  imod (lessorTimeMuP_finish (GF := GF) γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z sa.1) D sa
    ⟨rfl, rfl⟩ ⊤ (fun _ _ => CoPset.mem_full) nx (fun h1 h2 => ⟨h1, h2⟩)) $$ [$Hri $Hxa $Hp $Hw1 $Hnx] with ⟨Ht, Hc⟩
  imodintro
  iframe Ht
  iintro %hS #Hn0
  ihave %hn := lessorNx_agree γl nx false $$ [$Hnx $Hn0]
  have hC : xS3 ∧ nx = false := ⟨hS, hn⟩
  icases Hc with (⟨-, #Hst⟩ | %hnC)
  · iexists (sa.2 : Rat), sint.Z sa.1, D
    isplitr
    · iapply epochStart_rec; iexact Hst
    · ipureintro; exact hX
  · exact absurd hC hnC

/-- (#90 r42) **`Promote`'s end over an empty map**: the epoch bumped at the new `demotec` (any start), then
`lessorTimeMuQ_finish0`. (S7c) Its start recorded at the caller's `(τs, ms, D)` (`epochRec`). -/
theorem lease.promote_finish0 (γl : GName) (M : GMap w64 Loc) (dc c : GoChan) (ε εn : Nat) (Hεn : ε < εn) (hc : c ≠ chan.nil)
    (hM : ∀ id, M.lookup id = none) (τs : Rat) (ms D : Int) :
    lessorRdInv (GF := GF) γl ∗ xTtlsCapped M ∗ lessorTimeMuT γl M dc 1 ∗ epochHalf γl ε ∗
      □ (∀ τs' : Rat, ∀ ms' : Int, epochRec γl εn τs' ms' D -∗ ⌜τs ≤ τs'⌝ -∗ lessorWs γl εn) ⊢
      |={⊤}=> lessorTimeMuT γl M c 1 ∗ epochHalf γl εn ∗ epochRec γl εn τs ms D := by
  iintro ⟨#Hri, #Hcap, Ht, Heh, #HWs⟩
  imod (lessorTimeMuT_bump (GF := GF) γl M dc c ε εn Hεn False τs D 0 ⊤ (fun _ _ => CoPset.mem_full) hc)
    $$ [$Hri $Ht $Heh $Hcap] with ⟨Hq, Heh, -, -⟩
  -- (#90 pg86, W4) the caller's start pin's fact, at the start this records (`τs` itself)
  ihave Hw1 : iprop(epochRec (GF := GF) γl εn τs ms D -∗ lessorWs γl εn) $$ []
  · iintro #Hr
    ihave H2 := HWs $$ %τs %ms Hr
    iapply H2
    ipureintro; exact Rat.le_refl
  imod (lessorTimeMuQ_finish0 (GF := GF) γl M c εn False τs ms D 0 ⊤ (fun _ _ => CoPset.mem_full) hM)
    $$ [$Hri $Hq $Hw1] with ⟨Ht, Hrec⟩
  imodintro; iframe Ht Heh Hrec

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
  intro lp γl d ε εn qL LL X
  wp_start as ⟨#Hinv, #Hcfg, Htt, Heh, %Hεn, %Hb, %Hrb, %Hd0, %HdM, HLL, #HWps, #HXr, #HWs⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrdi⟩
  -- (nx, D1) the lessor's no-expiry bit: the time share's class is `xS3 ∧ nx = false`
  ihave ⟨%nx, #Hnx⟩ := lessorRdInv_nx γl $$ Hrdi
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I, %rd0, %L, Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx, Hhist⟩
  -- (S5 step 5b, ledger 2026-12-10 pg7) the given share of the live set is the lessor's: `Wp` of every lease in the map
  ihave ⟨HLL, Hg, %HLeq⟩ := leaseLiveList_agree (GF := GF) γl qL _ LL L $$ [$HLL $Hg]
  ihave #HWp : iprop(□ (∀ id : w64, ⌜(M.lookup id).isSome⌝ -∗ lessorWp γl id εn)) $$ [HWps]
  · iintro !> %id %hid
    have hmem : id ∈ LL := by rw [HLeq]; exact (HL id).2 hid
    ihave #Hx := (BigSepL.bigSepL_mem (Φ := fun id => iprop(□ lessorWp (GF := GF) γl id εn)) hmem) $$ HWps
    iexact Hx
  iunfold lessorExtra at Hx
  icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt, #Hstr, Htm⟩
  -- (#90 r42) the time share at the old `demotec`, generalized (the epoch is bumped by the first loop's first
  -- reading, or at the end over an empty map: `lessorTimeMuT_bump`)
  ihave Htm : iprop(∃ dc0 : GoChan, lessorTimeMuT (GF := GF) γl M dc0 1) $$ [Htm]
  · iexists dc; iexact Htm
  -- (#90 r42) the configuration's bounds: `minLeaseTTL` in the cap, the revoke rate in `[995, 1333333333]`; every
  -- live lease's TTL in the cap (`lessorTtls_capped`)
  ihave #Hcfg' := Hcfg
  iunfold lessorCfg at Hcfg'
  icases Hcfg' with ⟨%mt, %cpp, %cl, %ci, %lg, %rr, #Hmt, %Hmtb, -, -, -, -, -, -, #Hrr, %Hrr0, %Hrrb⟩
  icases Hstr with ⟨#Hsr, #Hmtt, #Htts⟩
  ihave #Hcap := lessorTtls_capped (GF := GF) lp M mt (by have := Hmtb.1; omega) Hmtb.2 $$ [$Htts $Hmt]
  ihave #Hcap' := Hcap
  iunfold xTtlsCapped at Hcap'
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
    ihave %Hcnn := lease.isChan_ne_nil' (GF := GF) c γc $$ Hch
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
    ihave ⟨%s0, %mono0, #Hs0, #Hlb0, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
    have Hs0n : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
    icases (lease.leaseMetaF_init (GF := GF) γl M) $$ Hmeta with ⟨%Rm, %Tw, %HRm, Hmeta⟩
    icases (lease.leaseMetaF_ttls (GF := GF) γl M Rm Tw) $$ Hmeta with ⟨Hmeta, #Httls⟩
    -- (#90 pg91, ledger pg90 U1) every lease's TTL record, for its entries (`xhistOk`'s `ttlRec`)
    icases Hhist with ⟨%γrh, %hsh, #Hprh, Hhh, %Hlasth, HLt⟩
    -- (#90 pg104, ledger pg103 T-pg103a) the last snapshot, whose map is `M`: each `.promote` entry's witness
    have ⟨Tl, hTl⟩ := Hlasth
    ihave #HlbM := monoListLbOwn_get γrh.1 _ hsh $$ Hhh
    ihave #HidxM := monoListIdxOwn_get (hsh.length - 1) (M, I, Tl) (lease.getLast?_getElem? hTl).1 $$ HlbM
    ihave #HatM : lessorAt (GF := GF) γl (hsh.length - 1) (M, I, Tl) $$ []
    · iunfold lessorAt; iexists γrh; iframe Hprh HidxM
    imod (lessor_ttlRecs (GF := GF) γl γrh _ hsh M I ⊤ (fun _ _ => CoPset.mem_full) Hlasth)
      $$ [$Hrdi $Hprh $Hhh] with ⟨Hhh, #HtRs⟩
    ihave Hhist : iprop(∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR (GF := GF) γl γr ∗
        monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝ ∗
          lessorLtMu γl 1 hs) $$ [Hhh HLt]
    · iexists γrh, hsh; iframe Hprh Hhh HLt; ipureintro; exact Hlasth
    -- (#90 r24) the persistent receipt counts the first loop's steps, 64 per lease
    imod (preceipt_zero (GF := GF)) with #Hk0
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (K := w64) (V := Loc) (fun (ks : List w64) (p : Int) =>
        iprop(∃ (x : Loc) (mτ : w64), "l" ∷ l_ptr ↦ x ∗
          "Hmeta" ∷ ([∗map] id ↦ l ∈ M, lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id)
            (fun e => id ∈ ks.take p.toNat → lease.firstFact s0 (sint.Z d) (Rm id) (Tw id) (sint.Z mτ) e ∧
              (xS3 → 0 ≤ sint.Z (Tw id) ∧ sint.Z (Tw id) ≤ 946080000))) ∗
          "%Hp0" ∷ ⌜0 ≤ p⌝ ∗
          "Htm" ∷ ((⌜p = 0⌝ ∗ (∃ dc0 : GoChan, lessorTimeMuT (GF := GF) γl M dc0 1) ∗ epochHalf γl ε) ∨
            (∃ sa : w64 × Nat, xAnchor sa ∗ ⌜X ≤ (sa.2 : Rat)⌝ ∗ ⌜sint.Z sa.1 ≤ sint.Z mτ ∧ (xS3 → 1 ≤ sint.Z sa.1)⌝ ∗
              lessorTimeMuQ γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z d) (sint.Z mτ)
                (· ∈ ks.take p.toNat) ∗ epochHalf γl εn)) ∗
          "Hnp" ∷ lF go!"leaseExpiredNotifier" lp ↦ np ∗ "Hnot" ∷ notifierAt np 1 ∗
          "Hcp" ∷ lF go!"cp" lp ↦ func.nil ∗
          "Hh" ∷ (∃ (h' : GoSlice) (hx' : List (Loc × w64)), lF go!"leaseCheckpointHeap" lp ↦ h' ∗
            queueAt h' hx' 1) ∗
          "Hclk" ∷ machineClockLb mτ ∗ "Hk" ∷ ⧖ (64 * p.toNat))) $$ HM
    iintro %keys %Hkeys
    isplitl [l Hmeta Htm Heh Hnp Hnot Hcp Hh Hhq]
    · iexists _, clockMinReading
      iframe l
      isplitl [Hmeta]
      · iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
          (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i) (fun _ => True))
          (fun {i x} _ => lease.leaseMetaF_mono γl i x _ _ (fun _ _ h => by simp at h)))
        iexact Hmeta
      isplitr
      · ipureintro; exact Int.le_refl 0
      -- (#90 r42) not started: the old share and the apply thread's half at `ε`
      isplitl [Htm Heh]
      · ileft; isplitr
        · ipureintro; rfl
        iframe Htm Heh
      iframe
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
          (fun e => i ∈ keys.take p.toNat → lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mτ) e ∧
            (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000))) Ho).1 $$
        Hmeta with ⟨Hml, Hmeta⟩
      iunfold lease.leaseMetaF at Hml
      icases Hml with ⟨#HID, #Httl, #Hrc, Hrem, ⟨%e, %oa0, Hexp, -, Hxe, -⟩, #HexG⟩
      wp_apply +noauto (hRefresh o d (Rm k) (Tw k) (DFrac.own 1) DFrac.discard e mτ
          (fun τ' _ => iprop(⌜X ≤ (τ' : Rat)⌝)) _) $$
        [$Hpkg $Hk $Hrem $Httl $Hexp $HexG $Hmτ]
        as ⟨#Hk1, Hrem, -, %e', %ra, Hexp, #Hra, %HXa, %Hr0a, -, %Hs3a, %Hin, %Hnf, -⟩
      · iapply lease.reachedBy_readAU; iexact HXr
      -- (#90 r19) the bridge's fact of this lease: in class, a monotonic expiry with its key in range
      ihave ⟨#Hxa, #Hsa0⟩ := leaseAnchor_xAnchor (GF := GF) ra $$ Hra
      icombine Hs0 Hsa0 gives %Hs0a
      ihave %Hpos := leaseAnchor_mono_lt (GF := GF) ra $$ Hra
      have Hff : lease.firstFact s0 (sint.Z d) (Rm k) (Tw k) (sint.Z ra.mono) e' :=
        lease.firstFact_refresh (m := ra.mono) Hs0a.symm (Int.le_refl _) (fun hS => (Hpos (hS _)).1)
          (fun hS => Hin (hS _)) (fun hS hm => Hs3a (hS _) hm)
      ihave ⟨#Hmra, -, -⟩ := leaseAnchor_some_elim (GF := GF) ra $$ Hra
      -- (#90 r42) the lease's TTL in the cap (`xTtlsCapped`), the TTL the refresh adds (the remaining TTL is `0`)
      ihave ⟨%tw1, #Htw1, %Htwc⟩ := (BigSepM.bigSepM_lookup (Φ := fun _ l => iprop(∃ tw : w64,
        lsF go!"ttl" l ↦□ tw ∗ ⌜xS3 → 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000⌝)) Ho) $$ Hcap'
      icombine Httl Htw1 gives %Etw
      have hcapk : xS3 → 0 ≤ sint.Z (Tw k) ∧ sint.Z (Tw k) ≤ 946080000 := by rw [Etw]; exact Htwc
      have hRk : (if 0 < sint.Z (Rm k) then Rm k else Tw k) = Tw k := by rw [HRm k]; exact if_neg (by decide)
      rw [hRk] at Hs3a Hin Hnf
      -- (#90 r42) the epoch bumped at the first reading (`lessorTimeMuT_bump`, the new `demotec` `c`), its start the
      -- reading; or started before, at or before this reading
      ihave Hst : |={⊤}=> iprop(∃ sa : w64 × Nat, xAnchor sa ∗ ⌜X ≤ (sa.2 : Rat)⌝ ∗
          ⌜sint.Z sa.1 ≤ sint.Z ra.mono ∧ (xS3 → 1 ≤ sint.Z sa.1)⌝ ∗
          lessorTimeMuQ (GF := GF) γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z d) (sint.Z mτ)
            (· ∈ keys.take p.toNat) ∗ epochHalf γl εn) $$ [Htm]
      · icases Htm with (⟨%hp0, ⟨%dc0, Htm⟩, Heh⟩ | ⟨%sa, #Hsxa, %HXs, %Hsa, Htm, Heh⟩)
        · imod (lessorTimeMuT_bump (GF := GF) γl M dc0 c ε εn Hεn (xS3 ∧ nx = false) ((ra.mono, ra.τ).2 : Rat)
            (sint.Z d) (sint.Z mτ) ⊤ (fun _ _ => CoPset.mem_full) Hcnn) $$ [$Hrdi $Htm $Heh $Hcap]
            with ⟨Htm, Heh, -, -⟩
          have hDn : (fun id => id ∈ keys.take p.toNat) = (fun _ => False) := by
            subst hp0; funext id; simp
          imodintro
          iexists (ra.mono, ra.τ)
          iframe Hxa Heh
          isplitr
          · ipureintro; exact HXa
          isplitr
          · ipureintro; exact ⟨Int.le_refl _, fun hS => (Hpos (hS _)).1⟩
          rw [hDn]; iexact Htm
        · imodintro
          iexists sa
          iframe Hsxa Htm Heh
          isplitr
          · ipureintro; exact HXs
          ipureintro; exact ⟨Int.le_trans Hsa.1 Hr0a, Hsa.2⟩
      iapply fupd_wp
      imod Hst with ⟨%sa, #Hsxa, %HXs, %Hsa, Htm, Heh⟩
      imodintro
      -- (#90 r42) this lease not done yet (the keys are distinct); its record follows the refresh, then its `.promote`
      -- entry (`lessorTimeMuQ_hist`, `lessorTimeMuQ_promote`), whose floor at the start is r18's per-refresh fact
      have hdn : ¬ (k ∈ keys.take p.toNat) := lease.not_mem_take_self Hkeys.2.2 Hkp
      ihave %Hpair := xAnchor_pairOk (GF := GF) sa (ra.mono, ra.τ) $$ [$Hsxa $Hxa]
      have hfl : (xS3 ∧ nx = false) → floorOk (sa.2 : Rat) (sint.Z d) (promoteEntry εn (ra.mono, ra.τ)
          (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62) (sint.Z (Tw k))) := by
        rintro ⟨hS, -⟩
        have hc := hcapk hS
        have hmono : e'.hasMono = true := Hin (hS _) Hd0 HdM hc.1 hc.2
        have hv : xvMono (xv e') := (xvMono_xv e').2 hmono
        obtain ⟨hm, hns⟩ := Hs3a (hS _) hmono
        rw [if_pos hv]
        refine promote_floor_first_at Hd0 (sint_range64 d).2 (Hpair hS) Hsa.1 ?_ hns
        rw [Hs0a]; exact hm
      have hw : xS3 → xv e' ≠ xvForever := fun hS => Hnf (hS _) (hcapk hS).1
      -- (#90 Session 62) under S3 the entry's deadline is past its reading by the TTL (`extend ≥ 0`)
      have hext : xS3 → sint.Z (promoteEntry εn (ra.mono, ra.τ)
          (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62) (sint.Z (Tw k))).a.1 +
          (promoteEntry εn (ra.mono, ra.τ) (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62)
            (sint.Z (Tw k))).t * 1000000000 ≤
          (promoteEntry εn (ra.mono, ra.τ) (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62)
            (sint.Z (Tw k))).m := by
        intro hS
        have hc := hcapk hS
        have hmono : e'.hasMono = true := Hin (hS _) Hd0 HdM hc.1 hc.2
        have hv : xvMono (xv e') := (xvMono_xv e').2 hmono
        obtain ⟨hm, -⟩ := Hs3a (hS _) hmono
        have hm' : sint.Z (xv e').2 + sint.Z s0 =
            sint.Z ra.mono + addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (Tw k))) := by
          rw [Hs0a]; exact hm
        have hge := promote_ext_ge (D := sint.Z d) (t := sint.Z (Tw k)) Hd0 hc.1 hc.2
        show sint.Z ra.mono + sint.Z (Tw k) * 1000000000 ≤
          (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62)
        rw [if_pos hv]; omega
      have hwall : (xS3 ∧ nx = false) → xS3 → xv e' ≠ xvForever → ¬ xvMono (xv e') → xWall (xv e') :=
        fun hC _ _ hnv => absurd ((xvMono_xv e').2 (Hin (hC.1 _) Hd0 HdM (hcapk hC.1).1 (hcapk hC.1).2)) hnv
      ihave #Hwk : lessorWp (GF := GF) γl k εn $$ []
      · iapply HWp; ipureintro; simp [Ho]
      ihave #Hwitk : (∃ (i : Nat) (σ : LSnap), lessorAt (GF := GF) γl i σ ∗ ⌜(σ.1.lookup k).isSome⌝) $$ []
      · iexists hsh.length - 1, (M, I, Tl); iframe HatM; ipureintro; simp [Ho]
      imod (lessorTimeMuQ_update (GF := GF) γl M c εn _ _ _ _ _ k (xv e) (xv e') ⊤ hdn) $$ [$Htm $Hxe]
        with ⟨Htm, Hxe⟩
      imod (lessorTimeMuQ_hist (GF := GF) γl M c εn _ _ _ _ _ k ⊤ (fun _ _ => CoPset.mem_full) hdn)
        $$ [$Hrdi $Htm] with ⟨Htm, %h0, #Hlb0⟩
      ihave #HtRk := HtRs $$ %k %o %(Tw k) %Ho Httl
      imod (lessorTimeMuQ_promote (GF := GF) γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z d)
          (sint.Z mτ) (sint.Z ra.mono) (· ∈ keys.take p.toNat) k o (Tw k) s0 (xv e') (ra.mono, ra.τ)
          (promoteEntry εn (ra.mono, ra.τ) (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62)
            (sint.Z (Tw k)))
          ⊤ (fun _ _ => CoPset.mem_full) hdn Hr0a (Int.le_refl _) Ho Hcnn rfl rfl rfl rfl rfl
          (by by_cases hv : xvMono (xv e') <;> simp [hv]) hfl hw hwall h0 hext
          (fun hS _ => Or.inl ((xvMono_xv e').2 (Hin (hS _) Hd0 HdM (hcapk hS).1 (hcapk hS).2))))
        $$ [$Hrdi $Htm $Hxe $Httl $Hs0 $Hxa $Hwk $Hwitk $Hlb0 $HtRk] with ⟨Htm, Hxe, -⟩
      ihave Htm : iprop((⌜p + 1 = 0⌝ ∗ (∃ dc0 : GoChan, lessorTimeMuT (GF := GF) γl M dc0 1) ∗ epochHalf γl ε) ∨
          (∃ sa : w64 × Nat, xAnchor sa ∗ ⌜X ≤ (sa.2 : Rat)⌝ ∗ ⌜sint.Z sa.1 ≤ sint.Z ra.mono ∧ (xS3 → 1 ≤ sint.Z sa.1)⌝ ∗
            lessorTimeMuQ γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z d) (sint.Z ra.mono)
              (· ∈ keys.take (p + 1).toNat) ∗ epochHalf γl εn)) $$ [Htm Heh]
      · iright; iexists sa; iframe Hsxa Heh
        isplitr
        · ipureintro; exact HXs
        isplitr
        · ipureintro; exact Hsa
        rw [← lease.take_succ_pred Hp0 Hkp]; iexact Htm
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
      · isplitr
        · ipureintro; omega
        iexact Hk3
      iapply (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take (p + 1).toNat → lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z ra.mono) e ∧
          (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000)))
        Ho).2
      isplitl [Hrem Hexp Hxe]
      · iunfold lease.leaseMetaF
        iframe HID Httl Hrc HexG Hrem
        iexists e', (some ra); iframe Hexp Hxe Hra
        ipureintro; intro _; exact ⟨Hff, hcapk⟩
      iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
        (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
          (fun e => i ∈ keys.take p.toNat → lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mτ) e ∧
            (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000)))
        (fun {i x} hi => lease.leaseMetaF_mono γl i x _ _ (fun e h hm =>
          let h' := h (lease.take_step_mem Hkp hm (lease.lookup_delete_ne hi).1)
          ⟨lease.firstFact_le h'.1 Hr0a, h'.2⟩)))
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
          lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e ∧
            (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000)))
      (Ψ := fun i x => iprop(∃ e, ⌜lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e ∧
          (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000)⌝ ∗
        lsF go!"expiry" x ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE (GF := GF) γl i x e))
      (fun {i x} hi => (lease.leaseMetaF_mono γl i x _ _ (fun e h => h (Hmem i x hi))).trans
        (lease.leaseMetaF_E γl i x _ _ _ (HRm i))) $$ Hmeta
    have hall : ∀ id, (M.lookup id).isSome → id ∈ keys.take ((GMap.size M : Nat) : Int).toNat := fun id h =>
      let ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; Hmem id x hx
    icases Hh with ⟨%h1, %hx1, Hh, Hhq⟩
    wp_auto
    wp_apply (wp_map_len_lt lm M (DFrac.own 1)) $$ [$HM] as ⟨HM, %Hmlt⟩
    (try wp_auto)
    -- (#90 r42) `demotec`'s `minLeaseTTL` tie at the new channel (`minLeaseTTL` in the cap)
    ihave #Hstr' : iprop(lessorStopRecv (GF := GF) lp ∗ lessorMtTie lp c ∗ lessorTtls lp M) $$ []
    · iframe Hsr Htts
      iunfold lessorMtTie; iright; iexists mt; iframe Hmt; ipureintro; exact ⟨by have := Hmtb.1; omega, Hmtb.2⟩
    by_cases hlt : sint.Z (W64 (GMap.size M)) < sint.Z rr
    · -- fewer leases than the revoke rate: no pile-up, return
      simp only [hlt, _root_.decide_true]
      (try wp_auto)
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      ihave Hmeta := BigSepM.bigSepM_mono (PROP := IProp GF)
        (Φ := fun i x => iprop(∃ e, ⌜lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e ∧
            (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000)⌝ ∗
          lsF go!"expiry" x ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE (GF := GF) γl i x e))
        (Ψ := fun i x => leaseMeta (GF := GF) γl i x 1)
        (fun {i x} _ => by
          iintro ⟨%e, -, H⟩
          iapply (lease.leaseMeta_splitE (GF := GF) γl i x).2
          iexists e; iexact H) $$ Hmeta
      -- (#90 r42) the time share at the new `demotec`: the epoch started (`promote_finishQ`), or the map empty and
      -- the epoch bumped now (`promote_finish0`)
      ihave Hfin : |={⊤}=> iprop(lessorTimeMuT (GF := GF) γl M c 1 ∗ epochHalf γl εn ∗
          (⌜xS3⌝ -∗ lessorNx γl false -∗ ∃ (τs : Rat) (ms D' : Int), epochRec γl εn τs ms D' ∗ ⌜X ≤ τs⌝)) $$ [Htm]
      · icases Htm with (⟨%h0, ⟨%dc0, Htm⟩, Heh⟩ | ⟨%sa, #Hsxa, %HXs, -, Htm, Heh⟩)
        · have hM : ∀ id, M.lookup id = none := by
            intro id
            cases hl : M.lookup id with
            | none => rfl
            | some x =>
              have h2 := Hmem id x hl
              rw [show ((GMap.size M : Nat) : Int).toNat = 0 by omega] at h2
              simp at h2
          -- (S7c) over an empty map the start recorded at `X` itself
          imod (lease.promote_finish0 (GF := GF) γl M dc0 c ε εn Hεn Hcnn hM X 0 (sint.Z d))
            $$ [$Hrdi $Hcap $Htm $Heh $HWs] with ⟨Htm, Heh, #Hrec⟩
          imodintro
          iframe Htm Heh
          iintro %_hC _Hn
          iexists X, 0, sint.Z d
          iframe Hrec
          ipureintro; exact Rat.le_refl
        · imod (lease.promote_finishQ (GF := GF) γl M c εn (sint.Z d) (sint.Z mT) _ sa hall X HXs nx)
            $$ [$Hrdi $Hsxa $Htm $HWs $Hnx] with ⟨Htm, Hrec⟩
          imodintro; iframe Htm Heh Hrec
      iapply fupd_wp
      imod Hfin with ⟨Htm, Heh, Hrec⟩
      imodintro
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hgv Hhist Htm]
      · iframe #
        inext
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe
        iframe Hsz Hls
        isplitr
        · ipureintro; exact HL
        iunfold lessorExtra
        iexists c, np, h1, hx1, bl
        iframe
        iframe Hstr'
        iunfold demoteTie
        iexists γr
        iframe Hpr Hout Hgv
      (try wp_auto)
      iapply HΦ
      iframe Htt Heh HLL Hrec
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
      (fun i e => lease.firstFact s0 (sint.Z d) (Rm i) (Tw i) (sint.Z mT) e ∧
        (xS3 → 0 ≤ sint.Z (Tw i) ∧ sint.Z (Tw i) ≤ 946080000)) ls M Hnd Hpairs) $$ Hmeta
      with ⟨%E, Hex, HmE, %HfE⟩
    -- (#90 r19, r42) **the bridge**: under S3 (the class `C` of the time share: S3 and `nx` false), the
    -- keyed sort's premises hold (every lease's TTL in the cap, its remaining TTL `0`, the extension in range)
    have Hbridge : xS3 → lease.promoteSortC ls s0 E (sint.Z mT) := fun hS =>
      lease.promote_bridge (fun p hp => (HfE p hp).1) hS Hd0 HdM (fun p hp => by
        have h := (HfE p hp).2 hS
        rw [HRm p.2, lease.addedTTL_zero]
        simp only [maxLeaseTTLZ]
        exact h)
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
    imod (lease.sortOut_promote (GF := GF) ls ls' s0 E (sint.Z mT)) $$ Hout with ⟨%T1, %mS0, #HmS0, %HT10⟩
    -- (#90 r42) the bound after the sort, raised to the first loop's `mT` (the time share's bound)
    have hmS : ∃ mS : w64, sint.Z mS0 ≤ sint.Z mS ∧ sint.Z mT ≤ sint.Z mS ∧ (mS = mS0 ∨ mS = mT) := by
      by_cases h : sint.Z mT ≤ sint.Z mS0
      · exact ⟨mS0, Int.le_refl _, h, .inl rfl⟩
      · exact ⟨mT, by omega, Int.le_refl _, .inr rfl⟩
    obtain ⟨mS, HmS1, HmS2, HmSc⟩ := hmS
    ihave #HmS : machineClockLb mS $$ []
    · rcases HmSc with h | h <;> rw [h]
      · iexact HmS0
      · iexact HmT
    have HT1 : lease.promoteSortC ls s0 E (sint.Z mT) → sint.Z mT ≤ T1 ∧ T1 ≤ sint.Z mS ∧
        sortGap.nearSorted (lease.expiryKey s0 E) (T1 - sint.Z mT) ls' := fun h =>
      ⟨(HT10 h).1, Int.le_trans (HT10 h).2.1 HmS1, (HT10 h).2.2⟩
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
    icases Htm with (⟨%h0, -, -⟩ | ⟨%sa, #Hsxa, %HXs, %Hsa, Htm, Heh⟩)
    · exfalso; omega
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
    wp_apply (hRem false (fun h => absurd h (by decide)) γl a0.1 (some (DFrac.own (1 : Qp).half, E a0.2)) none mS _ (.inl rfl))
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
    ihave Htm := lessorTimeMuQ_mb (GF := GF) γl M c εn _ _ _ (sint.Z mT) (sint.Z mτ0) _ (by omega) $$ Htm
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
        "HmP" ∷ ([∗map] id ↦ l ∈ M, lease.pendMeta (GF := GF) γl ls' E (sint.nat n) id l) ∗
        "Htm" ∷ lessorTimeMuQ (GF := GF) γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z d)
          (sint.Z mτ) (· ∈ keys.take ((GMap.size M : Nat) : Int).toNat))
        $$ [i baseWindow nextWindow expires l Hh Hhq Hex HmP Htm]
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
      wp_apply (hRem false (fun h => absurd h (by decide)) γl a.1 (some (DFrac.own (1 : Qp).half, E a.2)) none mτ _ (.inl rfl))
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
      (try wp_auto)
      wp_if_destruct
      · -- past the window: a new window from this lease (back to `leaseMeta`, at the lent value)
        ihave Hml := (lease.leaseMeta_splitE (GF := GF) γl a.2 a.1).2 $$ [Hha HpE]
        · iexists (E a.2); iframe
        ihave HmP := Hw $$ Hml
        ihave Htm := lessorTimeMuQ_mb (GF := GF) γl M c εn _ _ _ (sint.Z mτ) (sint.Z mτ') _ Hττ' $$ Htm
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
        ihave Hml := (lease.leaseMeta_splitE (GF := GF) γl a.2 a.1).2 $$ [Hha HpE]
        · iexists (E a.2); iframe
        ihave HmP := Hw $$ Hml
        ihave Htm := lessorTimeMuQ_mb (GF := GF) γl M c εn _ _ _ (sint.Z mτ) (sint.Z mτ') _ Hττ' $$ Htm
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
      iunfold lease.leaseMetaE at HpE
      icases HpE with ⟨#HID, ⟨%t, #Httl⟩, #Hrc, Hrem, ⟨%oa0, -, Hxe⟩, #HexG⟩
      icases Hh with ⟨%h2, %hx2, Hh, Hhq⟩
      -- (#90 r17) read at or after the window's reading
      imod (preceipt_zero (GF := GF)) with #Hz0
      wp_apply (hRefresh a.1 _ (W64 0) t (DFrac.own 1) DFrac.discard (E a.2) mτ' (fun _ _ => iprop(True)) 0) $$
        [$Hpkg $Hz0 $Hrem $Httl $Hha $HexG $Hmτ']
        as ⟨-, Hrem, -, %e', %ra, Hexp, #Hra, -, %Hr0a, -, %Hs3a, -, %Hnf, %Hwl⟩
      · iapply Clock.readAU_true
      ihave ⟨#Hmra, -, -⟩ := leaseAnchor_some_elim (GF := GF) ra $$ Hra
      ihave ⟨#Hxa, #Hsa0⟩ := leaseAnchor_xAnchor (GF := GF) ra $$ Hra
      icombine Hs0 Hsa0 gives %Hs0a
      ihave %Hpair := xAnchor_pairOk (GF := GF) sa (ra.mono, ra.τ) $$ [$Hsxa $Hxa]
      ihave %Hm60 := leaseAnchor_mono_lt60 (GF := GF) ra $$ Hra
      -- (#90 r42) the lease's TTL is the first loop's `Tw a.2`, in the cap
      ihave #HtwM := (BigSepM.bigSepM_lookup (Φ := fun id l => iprop(lsF go!"ttl" l ↦□ Tw id)) hM) $$ Httls
      icombine Httl HtwM gives %Etw
      ihave ⟨%tw1, #Htw1, %Htwc⟩ := (BigSepM.bigSepM_lookup (Φ := fun _ l => iprop(∃ tw : w64,
        lsF go!"ttl" l ↦□ tw ∗ ⌜xS3 → 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000⌝)) hM) $$ Hcap'
      icombine Httl Htw1 gives %Etw1
      have hcapt : xS3 → 0 ≤ sint.Z t ∧ sint.Z t ≤ 946080000 := by rw [Etw1]; exact Htwc
      have hR0 : (if 0 < sint.Z (W64 0) then (W64 0) else t) = t := if_neg (by decide)
      have hdaZ : sint.Z da = addDurationSatZ (sint.Z dl) (sint.Z d) := by rw [Hda, sint_W64_addDurationSatZ]
      rw [hR0] at Hnf
      rw [hR0, hdaZ] at Hs3a Hwl
      obtain ⟨S, hSdef⟩ : ∃ S : Int,
          addDurationSatZ (addDurationSatZ (sint.Z dl) (sint.Z d)) (ttlDurationZ (sint.Z t)) = S := ⟨_, rfl⟩
      rw [hSdef] at Hs3a Hwl
      -- (#90 r18, r42) under the class: the sum fits (`promote_sum_piled_lt`, `promote_no_overflow_piled`: fewer than
      -- `2^42` leases, a target of at least 746, the gap from below `promoteLoop_gap`), the entry at the reading plus
      -- the sum meets the floor (`promoteLoop_floor_piled`), and it is at least the first loop's monotonic expiry
      -- (`firstFact`, `promoteLoop_piled_ge_first`)
      have hpile : xS3 → -(2 ^ 60) ≤ addDurationSatZ (sint.Z dl) (sint.Z d) ∧ S < maxI64 ∧ sint.Z ra.mono - sint.Z ra.s + S < 2 ^ 63 ∧
          floorOk (sa.2 : Rat) (sint.Z d) (promoteEntry εn (ra.mono, ra.τ) (sint.Z ra.mono + S) (sint.Z t)) ∧
          xvMono (xv (E a.2)) ∧ sint.Z (xv (E a.2)).2 + sint.Z s0 ≤ sint.Z ra.mono + S := by
        intro hS
        have hCs := Hbridge hS
        have hr1 : 2 ≤ sint.Z rr := by have := Hrrb.1; omega
        have hr2 : sint.Z rr ≤ 1333333333 := Hrrb.2
        have hs1 : 1 ≤ sint.Z sa.1 := Hsa.2 hS
        have hsT : sint.Z sa.1 ≤ sint.Z mT := Hsa.1
        have hT1' : lease.promoteSortC ls s0 E (sint.Z mT) → sint.Z mT ≤ T1 ∧
            sortGap.nearSorted (lease.expiryKey s0 E) (T1 - sint.Z mT) ls' := fun h => ⟨(HT1 h).1, (HT1 h).2.2⟩
        have hinv := Hpi _ hs1 hsT hCs hr1 hr2
        have htg := target_word hr1 hr2
        have htg746 := lease.target_word_ge Hrrb.1 Hrrb.2
        have hx1 := (pileInv_count hinv htg.1 Hττ' hn62).1
        have hex := hinv.2.2
        have hM42 : (GMap.size M : Int) < 2 ^ 42 := by
          have h64 := Hk64; simp only [Int.toNat_natCast] at h64; omega
        have hnl : (sint.nat n : Int) < GMap.size M := by have := Hlt; rw [Hlen'] at this; omega
        have he0 : 0 ≤ sint.Z (ex + W64 1) := by omega
        have he42 : sint.Z (ex + W64 1) < 2 ^ 42 := by omega
        have hdlZ := Hdl he0 ⟨htg.1, by omega⟩
        have hgap := lease.promoteLoop_gap Hp hT1' Hpi Ha Hττ' Hrf hs1 hsT hCs hr1 hr2
        have hm60 : sint.Z ra.mono < 2 ^ 60 := Hm60 (hS _)
        have hg : -sint.Z (rem - bw) < 2 ^ 60 := by omega
        have hc := hcapt hS
        have ht1 : sint.Z t ≤ maxLeaseTTLZ := by simp only [maxLeaseTTLZ]; exact hc.2
        have hns := promote_sum_piled_lt he0 he42 htg746 hg Hd0 HdM hc.1 ht1
        rw [← hdlZ, hSdef] at hns
        have hs0r : 0 ≤ sint.Z ra.s := by rw [← Hs0a]; exact Hs0n
        have hno := promote_no_overflow_piled hm60 hs0r he0 he42 htg746 hg Hd0 HdM hc.1 ht1
        rw [← hdlZ, hSdef] at hno
        have hns' : addDurationSatZ (addDurationSatZ (sint.Z dl) (sint.Z d)) (ttlDurationZ (sint.Z t)) < maxI64 := by
          rw [hSdef]; exact hns
        have hfl := lease.promoteLoop_floor_piled (ε := εn) Hp hT1' Hpi Ha Hττ' Hrf hn62 Hw1 Hw2 Hdl hs1 hsT Hr0a
          (Hpair hS) rfl hns' hCs hr1 hr2
        rw [hSdef] at hfl
        have hmemls : a ∈ ls := Hp.mem_iff.1 (List.mem_of_getElem? Ha)
        have hTw : 0 ≤ addedTTL (sint.Z (Rm a.2)) (sint.Z (Tw a.2)) ∧
            addedTTL (sint.Z (Rm a.2)) (sint.Z (Tw a.2)) ≤ maxLeaseTTLZ := by
          rw [HRm a.2, lease.addedTTL_zero, ← Etw]; exact ⟨hc.1, ht1⟩
        obtain ⟨hmono0, -, -, a1, ha1, hsum1, hns1⟩ := (HfE a hmemls).1 hS Hd0 HdM hTw.1 hTw.2
        rw [HRm a.2, lease.addedTTL_zero, ← Etw] at hsum1 hns1
        have hge := lease.promoteLoop_piled_ge_first (ra := (ra.mono, ra.τ)) Hp hT1' Hpi Ha Hττ' Hrf hn62 Hw1 Hw2
          Hdl (Int.le_trans hs1 hsT) ha1 Hr0a Hd0 rfl hns1 rfl hns' hCs hr1 hr2
        rw [hSdef] at hge
        have hdel := lease.promoteLoop_delay_piled (sa := sa) (ra := (ra.mono, ra.τ)) Hp hT1' Hpi Ha Hττ' Hrf hn62 Hw1
          Hw2 Hdl hs1 hsT Hr0a hCs hr1 hr2
        simp only at hdel
        have hlo := promote_ext_piled_ge (dl := sint.Z dl) (by omega) Hd0
        refine ⟨hlo, hns, hno, hfl, (xvMono_xv _).2 hmono0, ?_⟩
        show sint.Z (E a.2).ext' + sint.Z s0 ≤ _
        rw [hsum1]; exact hge
      -- (#90 r42) the entry's value: the expiry's monotonic value, or, without one, past `2^62` and the sum
      obtain ⟨xm, hxmdef⟩ : ∃ xm : Int, (if xvMono (xv e') then sint.Z (xv e').2 + sint.Z s0
          else max (2 ^ 62) (sint.Z ra.mono + S)) = xm := ⟨_, rfl⟩
      have hmS : xS3 → xvMono (xv e') → sint.Z (xv e').2 + sint.Z s0 = sint.Z ra.mono + S := fun hS hv => by
        rw [Hs0a]; exact (Hs3a (hS _) ((xvMono_xv e').1 hv)).1
      have hxge : xS3 → sint.Z ra.mono + S ≤ xm := fun hS => by
        rw [← hxmdef]
        by_cases hv : xvMono (xv e')
        · rw [if_pos hv, hmS hS hv]; exact Int.le_refl _
        · rw [if_neg hv]; omega
      have hfl : (xS3 ∧ nx = false) → floorOk (sa.2 : Rat) (sint.Z d)
          (promoteEntry εn (ra.mono, ra.τ) xm (sint.Z t)) := fun hC =>
        floorOk_promoteEntry_mono (hpile hC.1).2.2.2.1 (hxge hC.1)
      have hv0 : xS3 → xvMono (xv (E a.2)) ∧
          sint.Z (xv (E a.2)).2 + sint.Z s0 ≤ (promoteEntry εn (ra.mono, ra.τ) xm (sint.Z t)).m := fun hS =>
        ⟨(hpile hS).2.2.2.2.1, Int.le_trans (hpile hS).2.2.2.2.2 (hxge hS)⟩
      have hxm : if xvMono (xv e') then (promoteEntry εn (ra.mono, ra.τ) xm (sint.Z t)).m =
          sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62 ≤ (promoteEntry εn (ra.mono, ra.τ) xm (sint.Z t)).m := by
        show if xvMono (xv e') then xm = sint.Z (xv e').2 + sint.Z s0 else 2 ^ 62 ≤ xm
        rw [← hxmdef]
        by_cases hv : xvMono (xv e')
        · rw [if_pos hv, if_pos hv]
        · rw [if_neg hv, if_neg hv]; omega
      -- (#90 r42, r43) the record not `forever` (the refresh's post, for every extension); without a monotonic reading
      -- its wall past Go's window: (#90 r57) the refresh's post takes an extension of at least `−2^60` (S3's 1970 floor),
      -- which `addDurationSat(delay, extend)` is (a delay below `−extend` happens when the loop has run longer than the
      -- extension, but by less than `2^60`)
      have hw : xS3 → xv e' ≠ xvForever := fun hS => Hnf (hS _) (hcapt hS).1
      have hwall0 : xS3 → xv e' ≠ xvForever → ¬ xvMono (xv e') → xWall (xv e') := by
        intro hS _ hnv
        have hnm : e'.hasMono = false := by
          cases h : e'.hasMono
          · rfl
          · exact absurd ((xvMono_xv e').2 h) hnv
        -- (#90 r57) the extension `addDurationSat(delay, extend)` is at least `−2^60` (`promote_ext_piled_ge`), which
        -- the refresh's wall post takes under S3's 1970 floor
        exact Hwl (hS _) (hpile hS).1 (hcapt hS).1 hnm (hpile hS).2.2.1
      have hwall : (xS3 ∧ nx = false) → xS3 → xv e' ≠ xvForever → ¬ xvMono (xv e') → xWall (xv e') :=
        fun _ => hwall0
      -- (#90 P3a2e) `xMonoCap`'s clause at the piled record: its reading, or (Go's strip) its wall past the window
      have hvm : xS3 → xv e' ≠ xvForever → xvMono (xv e') ∨ xWall (xv e') := fun hS hf =>
        (Classical.em (xvMono (xv e'))).imp id (hwall0 hS hf)
      -- (#90 r42) the piled lease's `.promote` entry, appended after its first (`lessorTimeMuQ_repromote`)
      ihave #Hwk : lessorWp (GF := GF) γl a.2 εn $$ []
      · iapply HWp; ipureintro; simp [hM]
      ihave #Hwitk : (∃ (i : Nat) (σ : LSnap), lessorAt (GF := GF) γl i σ ∗ ⌜(σ.1.lookup a.2).isSome⌝) $$ []
      · iexists hsh.length - 1, (M, I, Tl); iframe HatM; ipureintro; simp [hM]
      ihave #HtRk := HtRs $$ %a.2 %a.1 %t %hM Httl
      imod (lessorTimeMuQ_repromote (GF := GF) γl M c εn (xS3 ∧ nx = false) (sa.2 : Rat) (sint.Z d)
          (sint.Z mτ) (sint.Z ra.mono) (· ∈ keys.take ((GMap.size M : Nat) : Int).toNat) a.2 a.1 t s0 (xv (E a.2))
          (xv e') (ra.mono, ra.τ) (promoteEntry εn (ra.mono, ra.τ) xm (sint.Z t)) ⊤ (fun _ _ => CoPset.mem_full)
          (Hmem a.2 a.1 hM) (Int.le_trans Hττ' Hr0a) (Int.le_refl _) (Int.le_trans Hττ' Hr0a) hM Hcnn rfl rfl rfl rfl
          rfl hxm hfl hw hwall (fun h => h.1) hv0 hvm)
        $$ [$Hrdi $Htm $Hxe $Httl $Hs0 $Hxa $Hwk $Hwitk $HtRk] with ⟨Htm, Hxe, -⟩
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
      -- (#90 r42) the epoch's start recorded (`promote_finishQ`): the time share at the new `demotec`
      iapply fupd_wp
      imod (lease.promote_finishQ (GF := GF) γl M c εn (sint.Z d) (sint.Z mτ) _ sa hall X HXs nx)
        $$ [$Hrdi $Hsxa $Htm $HWs $Hnx]
        with ⟨Htm, Hrec⟩
      imodintro
      imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hgv Hhist Htm]
      · iframe #
        inext
        iunfold lessorMu
        iexists lm, im, M, I, rd0, L
        iframe
        iframe Hsz Hls
        isplitr
        · ipureintro; exact HL
        iunfold lessorExtra
        iexists c, np, h2, hx2, bl
        iframe
        iframe Hstr'
        iunfold demoteTie
        iexists γr
        iframe Hpr Hout Hgv
      (try wp_auto)
      iapply HΦ
      iframe Htt Heh HLL Hrec

end proof

end EtcdGrove
end Perennial
