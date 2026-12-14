/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__findExpiredLeases.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__findExpiredLeases
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__expireExists
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__expired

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

theorem lease.lessor.findExpiredLeases.wp_proof
    (hEE : lease.lessor.expireExists.spec (GF := GF) (hG := hG))
    (hExp : lease.Lease.expired.spec (GF := GF) (hG := hG)) :
    lease.lessor.findExpiredLeases.spec (GF := GF) (hG := hG) := by
  intro start cap lp lm np γl dm dn q M dc ri limit
  wp_start as ⟨Hlm, HM, Hnp, Hn, #Hri, #Hlos, Hmeta, Htt, %Htb, Hsrc, %Hdc, Htm⟩
  iunfold lease.runTieSrc at Hsrc
  icases Hsrc with #Hsrc
  -- (#90 D1a P3a1) the bit: the shared no-expiry condition, decided classically
  obtain ⟨nxb, hnxb⟩ : ∃ b : Bool, (b = true ↔ lease.noExpiryCond start cap) :=
    ⟨@decide _ (Classical.propDecidable _), @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  wp_auto
  wp_apply (wp_slice_make3 (V := Loc) (W64 0) (W64 16) (by word)) as %s0 ⟨Hs0, Hc0, -⟩
  (try wp_auto)
  ihave IH : iprop(∃ (s : GoSlice) (ps : List Loc),
      "Hls" ∷ leases_ptr ↦ s ∗ "Hs" ∷ s ↦* ps ∗ "Hc" ∷ ownSliceCap Loc s (DFrac.own 1) ∗
      "Hlm" ∷ lF go!"leaseMap" lp ↦{dm} lm ∗ "HM" ∷ lm ↦${dm} M ∗
      "Hnp" ∷ lF go!"leaseExpiredNotifier" lp ↦{dn} np ∗ "Hn" ∷ notifierAt np 1 ∗
      "Hmeta" ∷ ([∗map] id ↦ l ∈ M, leaseMeta γl id l q) ∗ "Htt" ∷ levelTok leaseLvl ∗
      "Htm" ∷ lessorTimeMuT γl M dc q ∗ "%Hps" ∷ ⌜(ps ≠ [] → ¬ lease.noExpiryCond start cap) ∧ ∀ p ∈ ps, ∃ id, M.lookup id = some p⌝)
    $$ [leases Hs0 Hc0 Hlm HM Hnp Hn Hmeta Htt Htm]
  · iexists s0, (List.replicate (sint.nat (W64 0)) (zero_val Loc))
    iframe
    ipureintro; simp
  wp_for IH
  (try wp_auto)
  wp_apply (hEE lp lm np dm dn M ri) $$ [$Hpkg $Hlm $HM $Hnp $Hn $Hri] as %l %next ⟨Hlm, HM, Hnp, Hn, Hl⟩
  (try wp_auto)
  by_cases hln : l = null
  · subst hln
    simp only [decide_true]
    cases next
    · -- `l == nil && !next`: done
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe
      (try iexists ps)
      (try iframe)
      ipureintro; exact Hps
    · -- `next`: again
      (try wp_auto)
      wp_for_post
      iframe
      (try iexists s, ps)
      (try iframe)
      ipureintro; exact Hps
  icases Hl with (%Hl | %Hl)
  · exact absurd Hl hln
  obtain ⟨id, hid⟩ := Hl
  simp only [decide_false, hln]
  cases next
  rotate_left
  · (try wp_auto)
    wp_for_post
    iframe
    (try iexists s, ps)
    (try iframe)
    ipureintro; exact Hps
  wp_auto_lc 2
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x q) hid).1 $$ Hmeta
    with ⟨Hml, Hmeta⟩
  ihave #Hlo := BigSepM.bigSepM_lookup (Φ := fun _ x => isLeaseObj (GF := GF) γl x) hid $$ Hlos
  icases (leaseMeta_at γl id l q).1 $$ Hml with ⟨%e, %oa, Hml, Hxe⟩
  imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
  -- (nx, D1; #90 D1a P3a1) `expired()` at the condition's bit: its true answer refutes the condition. The tie, by
  -- the disjunct that holds: `leasesNoExpiry` (the single-member examples), the run bound (`runTieSrc`), or neither
  -- (the bit off)
  ihave Htie : iprop(|={⊤}=> lease.remCondTie (GF := GF) cap nxb (some (DFrac.own q.half, e)) ∗
      lessorTimeMuT γl M dc q ∗ xexpFrag γl id q (xv e)) $$ [Hlc1 Hlc2 Htm Hxe]
  · by_cases hL : leasesNoExpiry
    · imodintro
      iframe Htm Hxe
      iapply (lease.remCondTie_simple (GF := GF) cap nxb _ (fun _ => hL))
    by_cases hR : ClockStepSat (etcdLeaseRS start) ∧ cap = true
    · have h1 : nxb = true := hnxb.2 (Or.inr hR)
      subst h1
      imod Hsrc $$ %hR %hL %M %dc %id %e %Hdc Htm Hxe with Hres
      imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hres with Hres
      imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 Hres with ⟨Htm, Hxe, Hrt⟩
      imodintro
      iframe Htm Hxe
      iunfold lease.remCondTie; iright; iexact Hrt
    · have h0 : nxb = false := by
        cases nxb
        · rfl
        · exact absurd (hnxb.1 rfl) (by unfold lease.noExpiryCond; exact fun h => h.elim hL hR)
      subst h0
      imodintro
      iframe Htm Hxe
      iapply (lease.remCondTie_simple (GF := GF) cap false _ (fun h => nomatch h))
  imod Htie with ⟨Htie, Htm, Hxe⟩
  wp_apply (hExp start cap nxb hnxb.1 γl l id q e oa clockMinReading _ (.inl rfl))
      $$ [$Hmin0 $Hpkg $Hlo $Hml $Htt $Htie] as %b ⟨Hml, Htt, %Hb, -⟩
  · ipureintro; exact Htb
  ihave Hml : leaseMeta (GF := GF) γl id l q $$ [Hml Hxe]
  · iapply (leaseMeta_at γl id l q).2; iexists e, oa; iframe Hml Hxe
  ihave Hmeta := Hmeta $$ Hml
  cases b
  · (try wp_auto)
    wp_for_post
    iframe
    (try iexists s, ps)
    (try iframe)
    ipureintro; exact Hps
  have hNE : ¬ lease.noExpiryCond start cap := fun h => nomatch ((hnxb.2 h).symm.trans (Hb rfl))
  have Hps' : ((ps ++ [l]) ≠ [] → ¬ lease.noExpiryCond start cap) ∧ ∀ p ∈ ps ++ [l], ∃ id, M.lookup id = some p := by
    refine ⟨fun _ => hNE, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact Hps.2 p hp
    · simp at hp; subst hp; exact ⟨id, hid⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := Loc) [l]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply wp_slice_append s ps _ [l] (DFrac.own 1) $$ [$Hs $Hc $Hsl] as %s' ⟨Hs', Hc', -⟩
  (try wp_auto)
  wp_if_destruct
  · wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe
    (try iexists ps ++ [l])
    (try iframe)
    ipureintro; exact Hps'
  · wp_for_post
    iframe
    (try iexists s', ps ++ [l])
    (try iframe)
    ipureintro; exact Hps'

end proof

end EtcdGrove
end Perennial
