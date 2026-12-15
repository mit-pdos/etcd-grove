/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Grant.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Grant
public import Spec.go_etcd_io.etcd.server.v3.lease.NewLease
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__isPrimary
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__refresh
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__forever
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__persistTo
public import Spec.go_etcd_io.etcd.server.v3.lease.LeaseExpiredNotifier__RegisterOrUpdate
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__scheduleCheckpointIfNeeded
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.ReceiptTactics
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

/-- The grant consumes its persistence callback only on success. Rejection
returns the original apply resources and lease bucket without taking the batch lock. -/
abbrev lease.lessor.Grant.specWithPersist (D : Option (IProp GF) := none) : Prop :=
  ∀ (lp : Loc) (γl : GName) (id ttl : w64) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (b : GoInterface) (Ln R : IProp GF) (Rb : backend.Data → IProp GF)
    (rb : backend.Data) (Pre Post : IProp GF) (U : List w64) (w : Option lease.LWin) (ε : Nat) (τ0 : Rat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lease.lessorInv lp γl ∗
      lease.lessorCfg lp ∗ □ (Ln -∗ ∃ dq : DFrac, lF go!"b" lp ↦{dq} b ∗ (lF go!"b" lp ↦{dq} b -∗ Ln)) ∗ lease.leaseOwnW γl L I w ∗
      lease.domainIn D γl L (L ++ [id]) (id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L) ∗ Pre ∗ Ln ∗ R ∗ Rb rb ∗
      lease.leaseGranted γl id ∗ lease.leaseEver γl U ∗ (lease.lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗
      lease.epochHalf γl ε ∗ (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
      (lease.epochEnded γl ε ∨ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ lease.lessorWg γl id ε τ0)) ∗
      □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        lease.ttlRec γl id (sint.Z (lease.grantTTL mt ttl))) ∗
      (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        ∀ (l : Loc) (Ψ : val → IProp GF),
          (Pre ∗ R ∗ Rb rb ∗ lsF go!"ID" l ↦□ id ∗ lsF go!"ttl" l ↦□ grantTTL mt ttl ∗
              lsF go!"remainingTTL" l ↦ (W64 0)) -∗
          ▷ (Post ∗ R ∗ Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse
              (leaseEnc id (grantTTL mt ttl) (W64 0))) ∗ lsF go!"remainingTTL" l ↦ (W64 0) -∗ Ψ #()) -∗
          WP (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"persistTo")) (Val #b)) {{ Ψ }}) }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
      @!! go!"Grant")) (Val #id)) (Val #ttl))
  {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); R ∗ Ln ∗ lease.epochHalf γl ε ∗
      ((⌜err ≠ GoInterface.nil ∧ (id = W64 0 ∨ 946080000 < sint.Z ttl ∨ id ∈ L)⌝ ∗
        lease.lessorErrIs err ∗ lease.leaseOwnW γl L I w ∗ lease.domainOut D γl L ∗ Pre ∗ Rb rb ∗
        lease.leaseEver γl U) ∨
      (⌜err = GoInterface.nil ∧ l ≠ null ∧ id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ ∗
        lease.leaseOwnW γl (L ++ [id]) I w ∗ lease.domainOut D γl (L ++ [id]) ∗ Post ∗
        lease.lsF go!"ID" l ↦□ id ∗ lease.leaseLiveFrom γl 0 id l ∗
        ∃ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lsF go!"ttl" l ↦□ lease.grantTTL mt ttl ∗
        Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse
          (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) ∗
        lease.leaseEver γl (U ++ [id]) ∗ lease.leaseReqIs γl id ttl)) }}

theorem lease.lessor.Grant.wp_proofWithPersist
    (hNew : lease.NewLease.spec (GF := GF) (hG := hG))
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refresh.spec (GF := GF) (hG := hG))
    (hForever : lease.Lease.forever.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG))
    (hSched : lease.lessor.scheduleCheckpointIfNeeded.spec (GF := GF) (hG := hG))
    (D : Option (IProp GF) := none) :
    lease.lessor.Grant.specWithPersist (GF := GF) (hG := hG) D := by
  intro lp γl id ttl L I0 b Ln R Rb rb Pre Post U w ε τ0
  wp_start as ⟨#Hinv, #Hcfg, #Hlens, Hown, Hrvk, HPre, Hln, Hrtk, HRb, #Hgr, HUo, Hfr, Heh, #Hrb, Hwgd, #HttlW, Hpersist⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave Hli : (leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, #Hex, #Htl, -, ⟨%cg, #Hcg, #Hcgs⟩, -, ⟨%ht, #Hht, #Hhts⟩, -⟩
  ihave #Hnf' := Hnf
  iunfold leaseErrVar at Hnf'
  icases Hnf' with ⟨%enf, #Henf, -⟩
  ihave #Hex' := Hex
  iunfold leaseErrVar at Hex'
  icases Hex' with ⟨%eex, #Heex, -⟩
  ihave #Htl' := Htl
  iunfold leaseErrVar at Htl'
  icases Htl' with ⟨%etl, #Hetl, -⟩
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrd⟩
  ihave #Hcfg' := Hcfg
  iunfold lessorCfg at Hcfg'
  icases Hcfg' with ⟨%mt, %cpp, %cl, %ci, %lg, %rr, #Hmt, -, #Hcpp, #Hcl, #Hclok, #Hci, #Hlg, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_if_destruct
  · -- `id == NoLease`
    (try wp_auto)
    iapply HΦ
    iframe Hrtk Hln Heh
    ileft
    have hbad : ¬(W64 0 ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ W64 0 ∉ L) := fun h => h.1 rfl
    ihave Hrvk := domainIn_err D γl L (L ++ [W64 0]) hbad $$ Hrvk
    iframe Hown Hrvk HPre HRb HUo
    isplitr
    · ipureintro; exact ⟨fun h => (by cases h), Or.inl trivial⟩
    iunfold lessorErrIs
    iexists ErrLeaseNotFound, enf
    iframe Henf
    ipureintro; exact ⟨Or.inl rfl, rfl⟩
  (try wp_auto)
  wp_if_destruct
  · -- `ttl > MaxLeaseTTL`
    (try wp_auto)
    iapply HΦ
    iframe Hrtk Hln Heh
    ileft
    have hbad : ¬(id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L) := by
      intro h
      have h9 : sint.Z (W64 946080000) = 946080000 := by decide
      rw [h9] at Hif
      exact (Int.not_lt_of_ge h.2.1) Hif
    ihave Hrvk := domainIn_err D γl L (L ++ [id]) hbad $$ Hrvk
    iframe Hown Hrvk HPre HRb HUo
    isplitr
    · ipureintro
      refine ⟨fun h => (by cases h), Or.inr (Or.inl ?_)⟩
      have h9 : sint.Z (W64 946080000) = 946080000 := by decide
      rw [h9] at Hif; exact Hif
    iunfold lessorErrIs
    iexists ErrLeaseTTLTooLarge, etl
    iframe Hetl
    ipureintro; exact ⟨Or.inr (Or.inr rfl), rfl⟩
  (try wp_auto)
  have httl : sint.Z ttl ≤ 946080000 := by
    have h9 : sint.Z (W64 946080000) = 946080000 := by decide
    have := Hif; rw [h9] at this; omega
  have hid0 : id ≠ W64 0 := by assumption
  wp_apply hNew as %l ⟨%Hlnn, HID, Httl, Hrem, HexMu, Hexp, Hmu0, ⟨%sm, HiS, Hsm⟩, ⟨%rc, Hrc, Hrcl⟩⟩
  ipersist Hrc
  icases revokeCloser_recv rc $$ Hrcl with ⟨Hrcl, #Hrr⟩
  -- the new lease's locks
  icases ptsto_halves_split _ _ $$ Hexp with ⟨Hexp, HexpG⟩
  imod (sync.init_RWMutex (leaseExpiry l) (E := ⊤) (lsF go!"expiryMu" l)) $$ [HexpG] HexMu
    with HexRs
  · inext; iunfold leaseExpiry; iexists _; iexact HexpG
  have hmax : sync.rwmutex.actualMaxReaders.toNat = (sync.rwmutex.actualMaxReaders.toNat - 1) + 1 := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  rw [hmax, List.replicate_succ]
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HexRs with ⟨HexR, HexRest⟩
  icases sync.ownRWMutex_guard _ _ $$ HexR with ⟨-, #HexG⟩
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I, %rd0, %L', Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx, Hhist⟩
  iunfold leaseOwnW at Hown
  icases Hown with ⟨Hown, Hcls⟩
  ihave %Hag := leaseFrag_agree γl _ _ _ _ $$ [$Hown $Hg]
  subst Hag
  iunfold lessorExtra at Hx
  icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt, #Hstr, Htm⟩
  imod (notif_wopen lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot] with ⟨Hnp, Hnot, Hntk⟩
  (try wp_auto)
  wp_apply (wp_map_lookup2 LeaseID.ty (go.GoType.PointerType Lease.ty) lm M id) $$ HM as HM
  cases hM : M !! id with
  | some l0 =>
    simp only [Option.isSome_some, _root_.decide_true]
    (try wp_auto)
    imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
    ihave Hx : lessorExtra lp γl M 1 $$ [Hdc Hnp Hnot Hh Hhq Hcp Hmeta Hbl Hdt Htm]
    · iunfold lessorExtra; iexists dc, np, h, hx, bl; iframe; iframe Hstr
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhist]
    · iframe #
      inext
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      ipureintro; exact HL
    iapply HΦ
    iframe Hrtk Hln Heh
    ileft
    iunfold leaseOwnW
    have hbad : ¬(id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L) := by
      exact fun h => h.2.2 ((HL id).2 (by rw [hM]; rfl))
    ihave Hrvk := domainIn_err D γl L (L ++ [id]) hbad $$ Hrvk
    iframe Hown Hcls Hrvk HPre HRb HUo
    isplitr
    · ipureintro; exact ⟨fun h => (by cases h), Or.inr (Or.inr ((HL id).2 (by rw [hM]; rfl)))⟩
    iunfold lessorErrIs
    iexists ErrLeaseExists, eex
    iframe Heex
    ipureintro; exact ⟨Or.inr (Or.inl rfl), rfl⟩
  | none =>
    simp only [Option.isSome_none]
    (try wp_auto)
    have hnot : id ∉ L := by
      intro h; have := (HL id).1 h; rw [hM] at this; cases this
    -- `if l.ttl < le.minLeaseTTL { l.ttl = le.minLeaseTTL }`
    wp_join iprop(le_ptr ↦ lp ∗ l_ptr ↦ l ∗ lsF go!"ttl" l ↦ grantTTL mt ttl) with [le l Httl]
      as ⟨le, l, Httl⟩
    · (try wp_auto)
      unfold grantTTL; rw [ite_eq_left (by assumption)]
      iframe le l
      iexact Httl
    · unfold grantTTL; rw [ite_eq_right (by assumption)]
      iframe le l
      iexact Httl
    ipersist Httl
    wp_apply (hPrim lp dc (DFrac.own 1)) $$ [$Hdc] as Hdc
    wp_join iprop(l_ptr ↦ l ∗ lsF go!"remainingTTL" l ↦ (W64 0) ∗
        ∃ (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor),
          lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗ leaseAnchor oa ∗
          ⌜(dc = chan.nil ∧ oa = none ∧ e = zero_val _root_.Perennial.time.Time) ∨
            (dc ≠ chan.nil ∧ ∃ a : Clock.ClockAnchor, oa = some a ∧ τ0 ≤ (a.τ : Rat) ∧
              (xS3 → 0 ≤ sint.Z (grantTTL mt ttl) → xv e ≠ xvForever) ∧
              (xS3 → 0 ≤ sint.Z (grantTTL mt ttl) → ¬ xvMono (xv e) →
                sint.Z a.mono - sint.Z a.s + addDurationSatZ 0 (ttlDurationZ (sint.Z (grantTTL mt ttl))) <
                  2 ^ 63 → xWall (xv e)) ∧
              (xS3 → 0 ≤ sint.Z (grantTTL mt ttl) → sint.Z (grantTTL mt ttl) ≤ 946080000 → xvMono (xv e) ∧
                sint.Z (xv e).2 + sint.Z a.s = sint.Z a.mono + sint.Z (grantTTL mt ttl) * 1000000000))⌝)
      with [l Hrem Hexp] as ⟨l, Hrem, %e, %oa, Hexp, #Hanc, %Hjf⟩
    · (try wp_auto)
      wp_apply (hForever l _) $$ [$Hpkg $Hexp $HexG] as Hexp
      wp_join_done
      iframe l Hrem
      iexists _, none
      iframe Hexp
      isplitr
      · iapply leaseAnchor_none_intro
      ipureintro; exact Or.inl ⟨by trivial, rfl, rfl⟩
    · (try wp_auto)
      have hdcP : dc ≠ chan.nil := by simpa using Hif
      imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
      imod (preceipt_zero (GF := GF)) with #Hz0
      wp_apply (hRefresh l (W64 0) (W64 0) (grantTTL mt ttl) (DFrac.own 1) DFrac.discard _ clockMinReading
        (fun τ' _ => iprop(⌜τ0 ≤ (τ' : Rat)⌝)) 0) $$
        [$Hpkg $Hz0 $Hrem $Httl $Hexp $HexG $Hmin0]
        as ⟨-, Hrem, -, %e', %ra, Hexp, #Hra, %HXa, -, -, %p2, %p3, %p5, %p6⟩
      · iapply reachedBy_readAU; iexact Hrb
      wp_join_done
      iframe l Hrem
      iexists e', some ra
      iframe Hexp Hra
      ipureintro
      refine Or.inr ⟨hdcP, ra, rfl, HXa, fun hS ht => ?_, fun hS ht hn hsum => ?_, fun hS ht0 ht1 => ?_⟩
      · exact p5 (hS _) (by simpa using ht)
      · have hm : e'.hasMono = false := by
          cases hb : e'.hasMono
          · rfl
          · exact absurd ((xvMono_xv e').2 hb) hn
        exact p6 (hS _) (by simp) (by simpa using ht) hm (by simpa using hsum)
      · -- (#90 pg91, U1) under S3 the refresh's expiry is its reading plus the TTL (`Grant`'s `hnw`)
        have hr : (if 0 < sint.Z (W64 0 : w64) then (W64 0 : w64) else grantTTL mt ttl) = grantTTL mt ttl := by
          have h0 : sint.Z (W64 0 : w64) = 0 := by decide
          simp
        rw [hr] at p2 p3
        have hz : sint.Z (W64 0 : w64) = 0 := by decide
        have hm : e'.hasMono = true := p3 (hS _) (by rw [hz]; exact Int.le_refl 0) (by rw [hz]; unfold promoteDMax; omega) ht0 ht1
        have hT : ttlDurationZ (sint.Z (grantTTL mt ttl)) = sint.Z (grantTTL mt ttl) * 1000000000 := by
          simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
        have hA : addDurationSatZ (sint.Z (W64 0 : w64)) (sint.Z (grantTTL mt ttl) * 1000000000) =
            sint.Z (grantTTL mt ttl) * 1000000000 := by
          have h0 : sint.Z (W64 0 : w64) = 0 := by decide
          have h1 := addDurationSatZ_cases 0 (sint.Z (grantTTL mt ttl) * 1000000000)
          rw [h0]; simp only [maxI64, minI64] at *; omega
        have he := (p2 (hS _) hm).1
        rw [hT, hA] at he
        exact ⟨(xvMono_xv e').2 hm, he⟩
    wp_apply (wp_mapInsert LeaseID.ty lm M id l) $$ HM as HM
    -- the live set grows; the lessor's state and its history with the new lease
    iapply fupd_wp
    -- (#90 pg53 (B)) the new lease's TTL record, from `Grant.spec`'s TTL wand
    have hokR : id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L := ⟨hid0, httl, hnot⟩
    ihave #HttlR := HttlW $$ %hokR Hmt
    -- (#90 pg95, ledger pg93 (c′)) before the reader append: no snapshot has `id`, so its time history has no
    -- `.grant` entry yet (`lessorTimeMuNG`, kept to the time append)
    icases Hhist with ⟨%γrh, %hsh, #Hprh, Hlh, %Hlasth⟩
    obtain ⟨Th, Hlasth⟩ := Hlasth
    imod (lessor_fresh_absent γl γrh hsh M I Th id U ⊤ (fun _ _ => CoPset.mem_full) Hlasth hM)
      $$ [$Hrd $Hprh $Hlh $Hfr $HUo] with ⟨Hlh, Hfr, HUo, %Hev⟩
    imod (lessorTimeMuT_noGrant γl M dc id γrh (1 : Qp).half.half hsh ⊤ (fun _ _ => CoPset.mem_full) Hev)
      $$ [$Hrd $Htm $Hprh $Hlh] with ⟨Htm, Hlh⟩
    ihave Hhist : (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR (GF := GF) γl γr ∗
        monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝) $$ [Hlh]
    · iexists γrh, hsh
      iframe Hprh Hlh
      ipureintro; exact ⟨Th, Hlasth⟩
    ihave ⟨Hrvk, HstepD⟩ := domainIn_ok D γl L (L ++ [id]) hokR $$ Hrvk
    imod closers_grant γl lp L M id l rc I I0 sm (grantTTL mt ttl) ⊤ (fun _ _ => CoPset.mem_full)
      Hlnn hM HL U ttl (grantTTL_ge mt ttl) w (domainPost D γl)
      $$ [$HstepD $Hrd $Hfr $HUo $Ha $Hcls $Hrvk $Hhist $Httl $HttlR $Hrc $Hrcl $HiS $Hsm $Hmu0 $HID $HexG $HexRest]
      with ⟨Ha, Hcls, Hrvk, HdoneD, Hhist, #Hlo, #HID, #Hlive, HUo, #Hreq⟩
    imod lessor_live_grant γl lp L (M.insert id l) id $$ [$Ha $Hg $Hown $Hgr] with ⟨Ha, Hg, Hown⟩
    imodintro
    -- (S7c) `le.b`, read with the write token's fraction
    ihave ⟨%dqb, Hb, Hln⟩ := Hlens $$ Hln
    icombine Hb Hbl gives %Hbb
    subst Hbb
    (try wp_auto)
    ihave Hln := Hln $$ Hb
    ihave Hpersist := Hpersist $$ %hokR Hmt
    wp_bind (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"persistTo")) (Val #b))
    iapply Hpersist $$ %l [$HPre $Hrtk $HRb $HID $Httl $Hrem] [-]
    inext
    iintro ⟨HPost, Hrtk, HRb, Hrem⟩
    (try wp_auto)
    iunfold go_etcd_io.etcd.server.v3.storage.backend.histSpec at Hhts
    icases Hhts with #Hhts
    wp_apply +noauto Hhts
    -- the map's receipt, raised for the lease it now holds (at `leaseGranted.Inc`'s resolution)
    wp_raise_receipt Hsz
    (try wp_auto)
    iunfold counterSpec at Hcgs
    icases Hcgs with #Hcgs
    wp_apply Hcgs
    (try wp_auto)
    wp_apply (hPrim lp dc (DFrac.own 1)) $$ [$Hdc] as Hdc
    wp_join iprop(le_ptr ↦ lp ∗ l_ptr ↦ l ∗ lsF go!"remainingTTL" l ↦ (W64 0) ∗
        lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗
        lF go!"leaseExpiredNotifier" lp ↦ np ∗ notifierAt np 1 ∗ lF go!"cp" lp ↦ func.nil ∗
        ∃ (h' : GoSlice) (hx' : List (Loc × w64)), lF go!"leaseCheckpointHeap" lp ↦ h' ∗
          queueAt h' hx' 1)
      with [le l Hrem Hexp Hnp Hnot Hcp Hh Hhq]
      as ⟨le, l, Hrem, Hexp, Hnp, Hnot, Hcp, %h', %hx', Hh, Hhq⟩
    · (try wp_auto)
      iStructNamed «$r0»
      ipersist id
      iunfold notifierAt at Hnot
      icases Hnot with ⟨%Mn, Hnot⟩
      imod (preceipt_zero (GF := GF)) with #Hz1
      wp_apply (hReg np «$r0_ptr» id (W64 0) Mn 0) $$ [$Hpkg $Hz1 $Hnot id time index] as ⟨-, Hnot⟩
      · ileft; iunfold lwtAt; iframe; iframe #
      (try wp_auto)
      wp_apply (hSched lp l func.nil h hx id (W64 0) (grantTTL mt ttl) (DFrac.own 1) (DFrac.own 1) DFrac.discard)
        $$ [$Hpkg $Hcfg $Hcp $Hh $Hhq $HID $Hrem $Httl] as ⟨Hcp, ⟨%h', %hx', Hh, Hhq⟩, Hrem, -⟩
      wp_join_done
    (try wp_auto)
    -- (the swap, #90 r32) the new lease's record: `forever` when not primary (`lessorTimeMuT_insert_forever`), the
    -- refresh's when primary (`lessorTimeMuT_grant`, the payload `Wg`: the epoch did not end, `lessorTimeMuT_ended`;
    -- the TTL in the cap, `lessorMtTie`)
    ihave Hupd : |={⊤}=> (lessorTimeMuT (GF := GF) γl (M.insert id l) dc 1 ∗ xexpFrag γl id 1 (xv e) ∗
        epochHalf γl ε) $$ [Htm Heh Hwgd]
    · rcases Hjf with ⟨hdcN, -, he⟩ | ⟨hdcP, a, hoa, hτa, hw5, hw6, hw7⟩
      · ihave Htm := lessorTimeMuNG_weak (GF := GF) γl M dc id $$ Htm
        have L := lessorTimeMuT_insert_forever (GF := GF) γl M dc id l (grantTTL mt ttl) hM hdcN
        rw [show (xvForever : w64 × w64) = xv e from by rw [he]; rfl] at L
        imod L $$ [$Htm $Httl] with ⟨Htm, Hxe⟩
        imodintro; iframe
      · subst hoa
        icases Hwgd with (#Hend | #Hwgw)
        · ihave Htm := lessorTimeMuNG_weak (GF := GF) γl M dc id $$ Htm
          ihave %hnil := lessorTimeMuT_ended (GF := GF) γl M dc ε $$ [$Htm $Heh $Hend]
          exact absurd hnil hdcP
        have hok : id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L := ⟨hid0, httl, hnot⟩
        ihave #Hwg := Hwgw $$ %hok
        ihave #HttlG0 := HttlW $$ %hok Hmt
        ihave #Hwit : (∃ (i : Nat) (σ : LSnap), lessorAt (GF := GF) γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) $$ []
        · ihave #Hlv := Hlive
          iunfold leaseLiveFrom at Hlv
          icases Hlv with ⟨%iw, %σw, %hσw, #Hat⟩
          iexists iw, σw
          iframe Hat
          ipureintro; rw [hσw.2]; rfl
        ihave #HttlG : ▷ ttlRec (GF := GF) γl id (sint.Z (grantTTL mt ttl)) $$ []
        · inext; iexact HttlG0
        ihave #Hst2 := Hstr
        icases Hst2 with ⟨-, #Hmtt, -⟩
        iunfold lessorMtTie at Hmtt
        icases Hmtt with (%hn | ⟨%mt', #Hmt', %hmr⟩)
        · exact absurd hn hdcP
        icombine Hmt Hmt' gives %Emt
        subst Emt
        obtain ⟨hmr0, hmr1⟩ := hmr
        ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
        · iPkgInit
        ihave ⟨%s0, %mono0, #Hs0, -, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
        have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
        ihave #Hanc2 := Hanc
        icases (leaseAnchor_xAnchor (GF := GF) a) $$ Hanc2 with ⟨-, #Hsa⟩
        icombine Hs0 Hsa gives %Es
        subst Es
        have ht0 : 0 ≤ sint.Z (grantTTL mt ttl) := by unfold grantTTL; split <;> omega
        have ht1 : sint.Z (grantTTL mt ttl) ≤ 946080000 := by unfold grantTTL; split <;> omega
        imod (lessorTimeMuT_grant (GF := GF) γl M dc id l (grantTTL mt ttl) ε (xv e) a
            (if xvMono (xv e) then sint.Z (xv e).2 + sint.Z a.s else 2 ^ 62) ⊤ (fun _ _ => CoPset.mem_full)
            hM hdcP (fun hS => hw5 hS ht0) (by by_cases hv : xvMono (xv e) <;> simp [hv])
            (sint.Z (grantTTL mt ttl)) ht0 ht1 hs0 (fun hS hn hsum => hw6 hS ht0 hn hsum)
            (fun _ => ⟨ht0, ht1⟩) τ0 hτa
            (fun hS => by obtain ⟨hm7, he7⟩ := hw7 hS ht0 ht1; rw [ite_eq_left hm7]; omega))
          $$ [$Hrd $Htm $Heh $Hwg $Httl $Hanc $HttlG $Hwit] with ⟨Htm, Hxe, Heh, -⟩
        imodintro; iframe
    iapply fupd_wp
    imod Hupd with ⟨Htm, Hxe, Heh⟩
    imodintro
    ihave Hml : leaseMeta γl id l 1 $$ [Hrem Hexp Hxe]
    · iunfold leaseMeta
      iframe HID HexG
      isplitr
      · iexists (grantTTL mt ttl); iexact Httl
      isplitr
      · iexists rc; iframe Hrc Hrr
      isplitl [Hrem]
      · iexact Hrem
      iexists _, oa; iframe Hexp Hanc Hxe
    ihave Hmeta := (BigSepM.bigSepM_insert (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM).2
      $$ [$Hml $Hmeta]
    ihave #Hls' := (BigSepM.bigSepM_insert (Φ := fun _ x => isLeaseObj (GF := GF) γl x) hM).2
      $$ [$Hlo $Hls]
    imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
    -- (#90 r38) the new lease's TTL in `ttlInv` (the cap check and the raise to `minLeaseTTL`)
    icases Hstr with ⟨#Hsr, #Hmtt, #Htts⟩
    ihave #Htts' := lessorTtls_insert lp M id l (grantTTL mt ttl) mt hM (ttlInv_raise mt ttl httl)
      $$ [$Htts $Httl $Hmt]
    ihave Hx : lessorExtra lp γl (<[id := l]> M) 1 $$ [Hdc Hnp Hnot Hh Hhq Hcp Hmeta Hbl Hdt Htm]
    · iunfold lessorExtra; iexists dc, np, h', hx', b; iframe; iframe Hsr Hmtt Htts'
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhist]
    · iframe #
      inext
      iunfold lessorMu
      iexists lm, im, (<[id := l]> M), I, rd0, (L ++ [id])
      rw [GMap.map_size_insert_None M id l hM]
      iframe
      iframe Hsz Hls'
      ipureintro
      intro x
      rw [GMap.lookup_insert_is_Some, List.mem_append, List.mem_singleton, HL x]
      constructor
      · rintro (h | rfl)
        · by_cases hx : id = x
          · left; exact hx
          · right; exact ⟨hx, h⟩
        · left; rfl
      · rintro (rfl | ⟨_, h⟩)
        · right; rfl
        · left; exact h
    iapply HΦ
    iframe Hrtk Hln Heh
    iright
    iunfold leaseOwnW
    iunfold domainOut
    iframe HdoneD Hown Hcls Hrvk HPost HID Hlive
    isplitr
    · ipureintro; exact ⟨rfl, Hlnn, hid0, httl, hnot⟩
    iexists mt; iframe Hmt Httl HRb HUo Hreq

/-- Recover the existing grant contract for clients that have a separate
critical-section close and put right. -/
theorem lease.lessor.Grant.wp_proof
    (hNew : lease.NewLease.spec (GF := GF) (hG := hG))
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refresh.spec (GF := GF) (hG := hG))
    (hForever : lease.Lease.forever.spec (GF := GF) (hG := hG))
    (hPersist : lease.Lease.persistTo.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG))
    (hSched : lease.lessor.scheduleCheckpointIfNeeded.spec (GF := GF) (hG := hG)) :
    lease.lessor.Grant.spec (GF := GF) (hG := hG) := by
  intro lp γl id ttl L I0 P f T Ln R Rb RbP rb Pre Q Post U w ε τ0 BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hcfg, #Hbe, Hown, Hrvk, Hcs, Hwt, Hln, Hrt, Hrb, #Hgr, HUo,
    Hfr, Heh, #Hreached, Hwgd, #HttlW, HRbP⟩ HΦ
  iunfold lessorBackend at Hbe
  icases Hbe with ⟨%b, #Hbk, #Hlens⟩
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hpre, Hrun, Hclose⟩
  have hgrant := (lease.lessor.Grant.wp_proofWithPersist hNew hPrim hRefresh hForever hReg hSched none
      lp γl id ttl L I0 b Ln R Rb rb Pre Post U w ε τ0)
  simp only [domainIn_none, domainOut_none] at hgrant
  iapply hgrant $$ %Φ [Hown Hrvk Hpre Hln Hrt Hrb HUo Hfr Heh Hwgd HRbP Hrun Hclose Hwt] HΦ
  iframe Hpkg Hinv Hcfg Hlens Hown Hrvk Hpre Hln Hrt Hrb Hgr HUo Hfr Heh Hreached Hwgd HttlW
  iintro %hok %mt #Hmt %l %Ψ ⟨Hpre, Hrt, Hrb, #HID, #Httl, Hrem⟩ HΨ
  ihave HRbP := HRbP $$ %hok Hmt
  iapply (hPersist l b P f T R Rb RbP rb Pre Q Post id (grantTTL mt ttl) (W64 0) DFrac.discard
      DFrac.discard (DFrac.own 1) BL)
    $$ %Ψ [Hpre Hrun Hclose Hwt Hrt Hrb HRbP Hrem] [-]
  · iframe Hpkg Hbk Hwt Hrt Hrb HRbP HID Httl Hrem
    iunfold srvApi.csContractA
    iframe Hpre Hrun Hclose
  inext
  iintro ⟨Hpost, Hrt, Hrb, -, -, Hrem⟩
  iapply HΨ
  iframe Hpost Hrt Hrb Hrem

end proof

end EtcdGrove
end Perennial
