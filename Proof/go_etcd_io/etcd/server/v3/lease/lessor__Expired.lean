/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Expired.lean` (lease-fix5, #90, 2026-12-08).
Lean-first (no Rocq counterpart).

`Lookup`'s steps (the read lock, the map's lookup, `lessorMu` back) with `l.expired()` inside the lock:
the lock's share of the lease's `leaseMeta` (out of `lessorExtra`) lent to `Lease.expired.spec`, which
borrows the lease's expiry slot with the caller's loan of the lessor's reader pool (`leaseSlotRight`'s
second case; lease-timing 2026-12-08, `notes/lease-fix5-race.md`, "Levels"). (#90 r44) When `expired()` is true,
the seal, minted before the unlock with the lock's share of the time ghost (`lessor.Expired.seal`, over
`lessorTimeMuT_sealP`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Expired
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__expired
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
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

/-- (#90 r44) **`Expired`'s seal** (the spec's last conjunct), from `Lease.expired`'s post at the result `ex`, the
lock's share `q` of the time ghost and of the lease's record `xv e`, the caller's `epochLb γl c` and credit: a
false result needs nothing; a true one under S3 with a monotonic record mints (`lessorTimeMuT_sealP`), the clock
past the record by the reading `expired()` made (`xClockPast`). -/
theorem lessor.Expired.seal (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) (id : w64) (c : Nat)
    (ex : Bool) (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor) (r : w64)
    (nx : Bool) (hex : ex = true → nx = false) :
    lessorRdInv (GF := GF) γl ∗ £ 1 ∗ lessorTimeMuT γl M dc q ∗ xexpFrag γl id q (xv e) ∗ epochLb γl c ∗
      lessorNx γl nx ∗ ((⌜ex = false⌝ ∗ notExpiredLb nx e r) ∨ ∃ τn : Nat, realTimeLb τn ∗
        ⌜ClockStepSat Clock.ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝ ∗
        ∃ s mono : w64, globalAddr _root_.Perennial.time.startNano ↦□ s ∗ machineClockLb mono ∗
          ⌜xS3 → e.hasMono = true → sint.Z e.ext' + sint.Z s ≤ sint.Z mono ∧ sint.Z mono < 2 ^ 62⌝ ∗
          ⌜xS3 → e.hasMono = false → ¬ xWallT e ∧ ¬ (e.wall' = W64 0 ∧ e.ext' = W64 0)⌝ ∗
          (⌜e.hasMono = false⌝ ∨ ∃ τm : Nat, realTimeLb τm ∗ Clock.bootReading (GF := GF) (mono, τm))) ⊢
      |={⊤}=> lessorTimeMuT γl M dc q ∗ xexpFrag γl id q (xv e) ∗
        (⌜ex = false⌝ ∨ ∃ τn : Nat, realTimeLb τn ∗
          ⌜ClockStepSat Clock.ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝ ∗
          (⌜¬ xS3⌝ ∨
            ∃ (ε : Nat) (x : XEntry) (h : List XEntry), ⌜c ≤ ε⌝ ∗ sealed γl id ε (segIdx h ε) x ∗
              xhistLb γl id h ∗ ⌜lastInEpoch h ε = some x⌝ ∗ ⌜x.E ≤ (τn : Rat)⌝ ∗ ttlRec γl id x.t ∗
              (∃ s0 : w64, globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗
                ⌜x.m = sint.Z e.ext' + sint.Z s0⌝) ∗
              ∃ x0 : XEntry, ⌜segFirst h ε = some x0⌝ ∗
                ((∃ (τs : Rat) (ms D : Int),
                    ⌜x0.kind = .promote ∧ firstInEpoch h ε = some x0 ∧ floorOk τs D x⌝ ∗
                    □ lessorWp γl id ε ∗ epochStart γl ε τs ms D) ∨
                  (∃ τ0 : Rat, ⌜x0.kind = .grant ∧ τ0 ≤ (x0.a.2 : Rat) ∧
                      (xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗
                    □ lessorWg γl id ε τ0 ∗ ttlRec γl id x0.t)))) := by
  iintro ⟨#Hri, Hlc, Hmu, Hx, #Hc, #Hnx, Hreal⟩
  icases Hreal with (⟨%Hf, -⟩ | ⟨%τn, #Hτ, %Hτn, %s, %mono, #Hs, #Hm, %Hmn, %Hnw, Hrd⟩)
  · imodintro; iframe Hmu Hx; ileft; ipureintro; exact Hf
  cases ex
  · imodintro; iframe Hmu Hx; ileft; ipureintro; rfl
  have hnx := hex rfl
  subst hnx
  by_cases hS0 : ¬ xS3
  · imodintro; iframe Hmu Hx; iright; iexists τn; iframe Hτ
    isplitr
    · ipureintro; exact Hτn
    ileft; ipureintro; exact hS0
  have hS : xS3 := Classical.not_not.mp hS0
  -- (#90 r53) a record without a monotonic reading found expired: before 2125 and not `forever` (`Lease.expired`), but
  -- the tie keeps its wall past Go's window while leases expire (`lessorTimeMuT_wallAny`), so at or past 2125: refuted
  by_cases hm0 : e.hasMono = false
  · icases (lessorTimeMuT_wallAny (GF := GF) γl M dc q q id (xv e)) $$ [$Hmu $Hx $Hnx] with ⟨Hmu, Hx, %Hwl⟩
    obtain ⟨hnT, hnz⟩ := Hnw hS hm0
    have hvF : xv e ≠ xvForever := fun hF => hnz ⟨congrArg Prod.fst hF, congrArg Prod.snd hF⟩
    have hvm : ¬ xvMono (xv e) := fun hv => by rw [xvMono_xv, hm0] at hv; cases hv
    exact (hnT (xWallT_of_xWall e hm0 (Hwl hS hvF hvm))).elim
  have hm : e.hasMono = true := by simpa using hm0
  obtain ⟨h1, h2⟩ := Hmn hS hm
  icases Hrd with (%hnm | ⟨%τm, #Hτm, #Hbm⟩)
  · rw [hnm] at hm; cases hm
  ihave #Hcp : xClockPast (GF := GF) (sint.Z (xv e).2 + sint.Z s) $$ []
  · iunfold xClockPast; iexists ‹ExtSemantics clockExt›, ‹ClockSemOk›, ‹HasExt clockExt›, mono; iframe Hm; ipureintro; exact h1
  imod (lessorTimeMuT_sealP γl M dc q q id (xv e) s c ⊤ (fun _ _ => CoPset.mem_full) hS ((xvMono_xv e).2 hm)
      (show sint.Z e.ext' + sint.Z s < 2 ^ 62 by omega)) $$ [$Hri $Hlc $Hmu $Hx $Hc $Hs $Hcp $Hnx] with
    ⟨Hmu, Hx, %ε, %x, %h, %hcε, #Hsl, #Hlb, %hl, %hxE, #Hxa, #Htx, %τs, %ms, %D, %x0, -, %hf, Harm⟩
  -- (#90 r45, H1) the entry's bound: its anchor and `expired()`'s reading, two readings of this boot within the
  -- drift bound of each other under S3, the reading past the entry's deadline (`entry_reach_le`)
  ihave #Hba := xAnchor_reading (GF := GF) x.a $$ Hxa
  ihave #Hτa := xAnchor_realTime (GF := GF) x.a $$ Hxa
  ihave %Hpair := Clock.readingDrift x.a (mono, τm) $$ [Hba Hbm]
  · isplitl [Hba]
    · iexact Hba
    · iexact Hbm
  have hl2 : x.m = sint.Z e.ext' + sint.Z s := hl.2
  have hxm : x.m ≤ sint.Z (mono, τm).1 := by simp only; omega
  have hxE' := entry_reach_le hxE (Hpair (hS _)) hxm
  have hmax : max τn (max x.a.2 τm) = τn ∨ max τn (max x.a.2 τm) = x.a.2 ∨ max τn (max x.a.2 τm) = τm := by
    omega
  ihave #Hτ' : realTimeLb (G := hG.goose_globalGS) (max τn (max x.a.2 τm)) $$ []
  · rcases hmax with e1 | e1 | e1 <;> rw [e1]
    · iexact Hτ
    · iexact Hτa
    · iexact Hτm
  have hle1 : (τn : Rat) ≤ ((max τn (max x.a.2 τm) : Nat) : Rat) := by exact_mod_cast Nat.le_max_left _ _
  have hle2 : ((max x.a.2 τm : Nat) : Rat) ≤ ((max τn (max x.a.2 τm) : Nat) : Rat) := by
    exact_mod_cast Nat.le_max_right _ _
  imodintro
  iframe Hmu Hx
  iright; iexists (max τn (max x.a.2 τm)); iframe Hτ'
  isplitr
  · ipureintro; intro hS' E hE; exact Rat.le_trans (Hτn hS' E hE) hle1
  iright
  iexists ε, x, h
  iframe Hsl Hlb
  isplitr
  · ipureintro; exact hcε
  isplitr
  · ipureintro; exact hl.1
  isplitr
  · ipureintro; exact Rat.le_trans hxE' hle2
  isplitr
  · iexact Htx
  isplitr
  · iexists s; iframe Hs; ipureintro; exact hl.2
  iexists x0
  isplitr
  · ipureintro; exact hf
  icases Harm with (⟨%hk, #Hw, #Hst⟩ | ⟨%τ0, %hk, #Hw, #Ht0⟩)
  · ileft; iexists τs, ms, D
    isplitr
    · ipureintro; exact hk
    isplitr
    · imodintro; iexact Hw
    iexact Hst
  · iright
    iexists τ0
    isplitr
    · ipureintro; exact hk
    isplitr
    · imodintro; iexact Hw
    iexact Ht0

theorem lease.lessor.Expired.wp_proof
    (hExp : lease.Lease.expired.spec (GF := GF) (hG := hG)) :
    lease.lessor.Expired.spec (GF := GF) (hG := hG) := by
  intro nx hnx lp γl id m c
  wp_start as ⟨#Hinv, Hrd, #Hlb, Hloan, %Hbound, #Hc, Hlc, #Hnx⟩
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
    %γr, %hs, #Hpr, Hhl, %Hlast, HLt⟩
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
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhl HLt] as Hrd
      · inext
        iunfold lessorMu
        iexists lm, im, M, I', rd0, L'
        iframe
        iframe Hsz Hls
        isplitr
        · ipureintro; exact HL
        iframe Hpr; (try iframe HLt); ipureintro; exact ⟨Tq, Hlast⟩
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
    icases Hx with ⟨%dc, %np, %h, %hx, %b, Hdc, Hnp, Hns, Hh, Hq, Hcp, Hmetas, Hb, Hdt, Hstr, Htm⟩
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
      -- (#90 D1a P3a1) the bit on only under `leasesNoExpiry`: the condition's left disjunct (`cap = false`)
      wp_apply (hExp 0 false nx (fun h => lease.noExpiryCond_left (hnx h)) γl l id _ e oa clockMinReading
          (lessorLoan γl) (.inr rfl)) $$ [$Hmin0 $Hpkg $Hlo $Hml $Hloan]
        as %ex ⟨Hml, Hloan, %Hex, Hreal⟩
      · isplitr
        · ipureintro; exact Hbound
        iapply (lease.remCondTie_simple (GF := GF) false nx _ hnx)
      -- (#90 r44) the seal, under the lock
      iapply fupd_wp
      imod (lessor.Expired.seal γl M dc _ id c ex e oa clockMinReading nx Hex) $$ [$Hrdi $Hlc $Htm $Hxe $Hc $Hnx $Hreal]
        with ⟨Htm, Hxe, Hres⟩
      imodintro
      (try wp_auto)
      ihave Hml := (leaseMeta_at γl id l _).2 $$ [Hml Hxe]
      · iexists e, oa; iframe Hml Hxe
      ihave Hmetas := Hmetas $$ Hml
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hns Hh Hq Hcp Hmetas Hb
          Hdt Hstr Htm Hhl HLt] as Hrd
      · inext
        iunfold lessorMu
        iexists lm, im, M, I', rd0, L'
        iframe Hlm HM Him HI Hrdf Ha Hg
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        isplitl [Hdc Hnp Hns Hh Hq Hcp Hmetas Hb Hdt Hstr Htm]
        · iunfold lessorExtra; iexists dc, np, h, hx, b; iframe
        iexists γr, hs; iframe Hpr Hhl; (try iframe HLt); ipureintro; exact ⟨Tq, Hlast⟩
      iapply HΦ
      iunfold lessorRd
      iframe Hrd Hloan
      isplitr
      · ipureintro; exact Hex
      icases Hres with (%Hf | ⟨%τn, #Hτ, %Hτn, Hseal⟩)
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
      isplitr
      · ipureintro; exact Hτn
      iexact Hseal
    all_goals
      ihave Hml := (leaseMeta_at γl id l _).2 $$ [Hml Hxe]
      · iexists e, oa; iframe Hml Hxe
      ihave Hmetas := Hmetas $$ Hml
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hns Hh Hq Hcp Hmetas Hb
          Hdt Hstr Htm Hhl HLt] as Hrd
      · inext
        iunfold lessorMu
        iexists lm, im, M, I', rd0, L'
        iframe Hlm HM Him HI Hrdf Ha Hg
        isplitr
        · ipureintro; exact HL
        iframe Hsz Hls
        isplitl [Hdc Hnp Hns Hh Hq Hcp Hmetas Hb Hdt Hstr Htm]
        · iunfold lessorExtra; iexists dc, np, h, hx, b; iframe
        iexists γr, hs; iframe Hpr Hhl; (try iframe HLt); ipureintro; exact ⟨Tq, Hlast⟩
      iapply HΦ
      iunfold lessorRd
      iframe Hrd Hloan
      isplitr
      · ipureintro; intro h; cases h
      ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
