/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Demote.lean` (prove-ps2-lease, 2026-11-21;
an axiom until then, for want of `demotec`'s close right). Under the write lock: every lease's
expiry set to `forever` (the lessor's half of it, `leaseMeta`), a fresh checkpoint heap and expiry
notifier, and, if `demotec` is set, its close (`demote_close`, `DemoteClose.lean`: the token of the current channel
out of the lessor's `demotec` invariant, `demoteOuter`, through the ghost variable the lock holds
the other half of, `demoteTie`) and `demotec = nil`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Demote
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__forever
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__clearScheduledLeasesCheckpoints
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__clearLeaseExpiredNotifier
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.NotifCell
public import Proof.go_etcd_io.etcd.server.v3.lease.DemoteClose
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie
public import Proof.go_etcd_io.etcd.server.v3.lease.SortByExpiry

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

/-- (#90 r32) **`Demote`'s loop, one lease done**: a lease's state whose expiry is `forever` (`P` forces it) splits into
its record share at `forever` and the rest (`lessorTimeMuX_demote` takes the shares and gives them back). -/
theorem leaseMetaF_forever (γl : GName) (id : w64) (l : Loc) (r t : w64) (P : _root_.Perennial.time.Time → Prop)
    (hr : r = W64 0) (hP : ∀ e, P e → e = zero_val _root_.Perennial.time.Time) :
    lease.leaseMetaF (GF := GF) γl id l r t P ⊢
      xexpFrag γl id 1 (xv (zero_val _root_.Perennial.time.Time)) ∗
        (xexpFrag γl id 1 (xv (zero_val _root_.Perennial.time.Time)) -∗ leaseMeta γl id l 1) := by
  subst hr
  unfold lease.leaseMetaF
  iintro ⟨#H1, #Ht, #H3, Hr, ⟨%e, %oa, He, #Ha, Hx, %Hp⟩, #H6⟩
  have he := hP e Hp
  subst he
  isplitl [Hx]
  · iexact Hx
  iintro Hx
  iunfold leaseMeta
  iframe H1 H3 H6
  isplitr
  · iexists t; iexact Ht
  isplitl [Hr]
  · iexact Hr
  iexists _, oa
  iframe He Ha Hx

/-- A key visited before the step `p` or the step's own key `k`. -/
theorem demote_take_step {keys : List w64} {p : Int} {k i : w64} (hk : keys[p.toNat]? = some k) (hi : i ≠ k)
    (h : i ∈ keys.take (p + 1).toNat) : i ∈ keys.take p.toNat := by
  rw [List.mem_take_iff_getElem] at h ⊢
  obtain ⟨j, hj, hji⟩ := h
  have hp : (p + 1).toNat ≤ p.toNat + 1 := by omega
  by_cases hjp : j < p.toNat
  · exact ⟨j, by omega, hji⟩
  · have hjeq : j = p.toNat := by omega
    subst hjeq
    rw [List.getElem?_eq_getElem (by omega)] at hk
    exact absurd (hji.symm.trans (Option.some.inj hk)) hi

theorem lease.lessor.Demote.wp_proof
    (hForever : lease.Lease.forever.spec (GF := GF) (hG := hG))
    (hClrCk : lease.lessor.clearScheduledLeasesCheckpoints.spec (GF := GF) (hG := hG))
    (hClrN : lease.lessor.clearLeaseExpiredNotifier.spec (GF := GF) (hG := hG)) :
    lease.lessor.Demote.spec (GF := GF) (hG := hG) := by
  intro lp γl oε
  wp_start as ⟨#Hinv, Hho⟩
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
  imod (notif_wopen lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot] with ⟨Hnp, Hnot, Hntk⟩
  (try wp_auto)
  -- every lease's expiry to `forever`: (the swap) the loop tracks the leases done (`leaseMetaF`'s fact), every lease
  -- exempt from the primacy conjunct (`lessorTimeMuX … (fun _ => True)`)
  icases (lease.leaseMetaF_init (GF := GF) γl M) $$ Hmeta with ⟨%Rm, %Tw, %HRm, Hmeta⟩
  ihave Htm := lessorTimeMuT_loose (GF := GF) γl M dc 1 (fun _ => True) $$ Htm
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (p : Int) =>
      iprop(∃ x : Loc, "l" ∷ l_ptr ↦ x ∗
        "Hmeta" ∷ ([∗map] id ↦ l ∈ M, lease.leaseMetaF (GF := GF) γl id l (Rm id) (Tw id)
          (fun e => id ∈ keys.take p.toNat → e = zero_val _root_.Perennial.time.Time)) ∗
        "Htm" ∷ lessorTimeMuX (GF := GF) γl M dc 1 (fun _ => True))) $$ HM
  iintro %keys %Hkeys
  isplitl [l Hmeta Htm]
  · iexists _
    iframe l Htm
    iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
      (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i) (fun _ => True))
      (Ψ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take (0 : Int).toNat → e = zero_val _root_.Perennial.time.Time))
      (fun {i x} _ => lease.leaseMetaF_mono γl i x _ _ (fun e _ h => by simp at h)))
    iexact Hmeta
  isplitr
  · imodintro
    iintro %p %k %o ⟨%Hk, %Ho⟩ HP
    iNamed HP
    wp_auto
    icases (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take p.toNat → e = zero_val _root_.Perennial.time.Time)) Ho).1 $$ Hmeta
      with ⟨Hml, Hmeta⟩
    iunfold lease.leaseMetaF at Hml
    icases Hml with ⟨#HID, #Httl, #Hrc, Hrem, ⟨%e, %oa0, Hexp, -, Hxe, -⟩, #HexG⟩
    -- (the swap) the lessor's record of the expiry follows it, to `forever`
    have Lf := lessorTimeMuX_forever (GF := GF) γl M dc (fun _ => True) k (xv e)
    rw [show (xvForever : w64 × w64) = xv (zero_val _root_.Perennial.time.Time) from rfl] at Lf
    imod Lf $$ [$Htm $Hxe] with ⟨Htm, Hxe⟩
    ihave Htm := lessorTimeMuX_widen (GF := GF) γl M dc 1 _ (fun _ => True) (fun _ _ => trivial) $$ Htm
    wp_apply (hForever o e) $$ [$Hexp $HexG] as Hexp
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists o
    iframe l Htm
    iapply (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take (p + 1).toNat → e = zero_val _root_.Perennial.time.Time)) Ho).2
    isplitl [Hrem Hexp Hxe]
    · iunfold lease.leaseMetaF
      iframe HID Httl Hrc Hrem HexG
      iexists _, none
      iframe Hexp Hxe
      isplitr
      · iapply leaseAnchor_none_intro
      ipureintro; intro _; rfl
    iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
      (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take p.toNat → e = zero_val _root_.Perennial.time.Time))
      (Ψ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take (p + 1).toNat → e = zero_val _root_.Perennial.time.Time))
      (fun {i x} hi => lease.leaseMetaF_mono γl i x _ _ (fun e he hin => he (demote_take_step Hk (by
        intro hik; rw [hik] at hi
        have hk' : (M.delete k).lookup k = some x := hi
        simp at hk') hin))))
    iexact Hmeta
  iintro HP HM
  iNamed HP
  wp_auto
  -- (the swap) every lease done: the records all `forever`, the lessor leaves the primary state
  ihave Hmeta := (BigSepM.bigSepM_mono (PROP := IProp GF)
      (Φ := fun i x => lease.leaseMetaF (GF := GF) γl i x (Rm i) (Tw i)
        (fun e => i ∈ keys.take (↑(GMap.size M) : Int).toNat → e = zero_val _root_.Perennial.time.Time))
      (Ψ := fun i x => iprop(xexpFrag (GF := GF) γl i 1 (xv (zero_val _root_.Perennial.time.Time)) ∗
        (xexpFrag γl i 1 (xv (zero_val _root_.Perennial.time.Time)) -∗ leaseMeta γl i x 1)))
      (fun {i x} hi => leaseMetaF_forever γl i x _ _ _ (HRm i) (fun e he => he (by
        rw [Int.toNat_natCast, ← Hkeys.2.1, List.take_length]
        exact (Hkeys.1 i).2 (Option.isSome_iff_exists.2 ⟨x, hi⟩))))) $$ Hmeta
  icases (BiEntails.of_eq (BigSepM.bigSepM_sep_eq (PROP := IProp GF))).1 $$ Hmeta with ⟨Hfr, Hmw⟩
  have Ld := lessorTimeMuX_demote (GF := GF) γl M dc (fun _ => True)
  rw [show (xvForever : w64 × w64) = xv (zero_val _root_.Perennial.time.Time) from rfl] at Ld
  imod Ld $$ [$Htm $Hfr] with ⟨Htm, Hfr⟩
  ihave Hmeta := (BigSepM.bigSepM_wand (PROP := IProp GF)
    (Φ := fun i _ => xexpFrag (GF := GF) γl i 1 (xv (zero_val _root_.Perennial.time.Time)))
    (Ψ := fun i x => leaseMeta (GF := GF) γl i x 1)) $$ Hfr Hmw
  -- the caller's epoch ended
  ihave ⟨Htm, Hho, Hend⟩ : lessorTimeMuT (GF := GF) γl M chan.nil 1 ∗ epochHalfO γl oε ∗
      (∀ ε : Nat, ⌜oε = some ε⌝ -∗ epochEnded γl ε) $$ [Htm Hho]
  · cases oε with
    | none =>
      iframe Htm
      isplitl [Hho]
      · iexact Hho
      iintro %ε %h; cases h
    | some ε =>
      ihave Hho := epochHalfO_some (GF := GF) γl ε $$ Hho
      ihave ⟨Htm, Hh, #He⟩ := lessorTimeMuT_nil_ended (GF := GF) γl M ε $$ [$Htm $Hho]
      iframe Htm
      isplitl [Hh]
      · iapply epochHalfO_some_intro; iexact Hh
      iintro %ε' %h; cases h; iexact He
  ihave #Hst2 := Hstr
  icases Hst2 with ⟨#Hsr, -, #Htts⟩
  ihave #Hmn := lessorMtTie_nil (GF := GF) lp
  wp_apply (hClrCk lp h) $$ [$Hh] as ⟨%h', Hh, Hhq⟩
  (try wp_auto)
  wp_apply (hClrN lp np) $$ [$Hnp] as ⟨%np', Hnp, Hnot⟩
  (try wp_auto)
  iunfold demoteTie at Hdt
  icases Hdt with ⟨%γr, #Hpr, Hgv, #Hout⟩
  by_cases hdc : dc = chan.nil
  · subst hdc
    simp only [_root_.decide_true, Bool.not_true]
    (try wp_auto)
    imod (notif_wclose lp γl np' ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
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
      iexists chan.nil, np', h', [], bl
      iframe
      iframe Hsr Hmn Htts
      iunfold demoteTie
      iexists γr
      iframe Hpr Hout Hgv
    iapply HΦ
    iframe Hho Hend
  · simp only [hdc, decide_false, Bool.not_false]
    wp_auto_lc 1
    wp_apply (demote_close dc γr.2.2.2.2.2.2.1 hdc) $$ [$Hlc1 $Hgv $Hout] as Hgv
    (try wp_auto)
    imod (notif_wclose lp γl np' ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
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
      iexists chan.nil, np', h', [], bl
      iframe
      iframe Hsr Hmn Htts
      iunfold demoteTie
      iexists γr
      iframe Hpr Hout Hgv
    iapply HΦ
    iframe Hho Hend

end proof

end EtcdGrove
end Perennial
