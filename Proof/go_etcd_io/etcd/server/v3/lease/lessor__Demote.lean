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

theorem lease.lessor.Demote.wp_proof
    (hForever : lease.Lease.forever.spec (GF := GF) (hG := hG))
    (hClrCk : lease.lessor.clearScheduledLeasesCheckpoints.spec (GF := GF) (hG := hG))
    (hClrN : lease.lessor.clearLeaseExpiredNotifier.spec (GF := GF) (hG := hG)) :
    lease.lessor.Demote.spec (GF := GF) (hG := hG) := by
  intro lp γl
  wp_start as #Hinv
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
  -- every lease's expiry to `forever`
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (_keys : List w64) (_p : Int) =>
      iprop(∃ x : Loc, "l" ∷ l_ptr ↦ x ∗
        "Hmeta" ∷ ([∗map] id ↦ l ∈ M, leaseMeta (GF := GF) γl id l 1) ∗
        "Htm" ∷ lessorTimeMu (GF := GF) γl M dc 1)) $$ HM
  iintro %keys -
  isplitl [l Hmeta Htm]
  · iexists _; iframe
  isplitr
  · imodintro
    iintro %p %k %o ⟨-, %Ho⟩ HP
    iNamed HP
    wp_auto
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) Ho).1 $$ Hmeta
      with ⟨Hml, Hmeta⟩
    iunfold leaseMeta at Hml
    icases Hml with ⟨#HID, #Httl, #Hrc, Hrem, ⟨%e, %oa0, Hexp, -, Hxe⟩, #HexG⟩
    -- (milestone 2d) the lessor's record of the expiry follows it (to `forever`'s zero)
    imod (lessorTimeMu_update (GF := GF) γl M dc k (xv e) (xv (zero_val _root_.Perennial.time.Time)))
      $$ [$Htm $Hxe] with ⟨Htm, Hxe⟩
    wp_apply (hForever o e) $$ [$Hexp $HexG] as Hexp
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists o
    iframe
    iapply Hmeta
    iunfold leaseMeta
    iframe HID Httl Hrc Hrem HexG
    iexists _, none
    isplitl [Hexp]
    · iexact Hexp
    iframe Hxe
    iapply leaseAnchor_none_intro
  iintro HP HM
  iNamed HP
  wp_auto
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
      ihave Htm := lessorTimeMu_dc (GF := GF) γl M _ chan.nil 1 $$ Htm
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      isplitr
      · ipureintro; exact HL
      iunfold lessorExtra
      iexists chan.nil, np', h', [], bl
      iframe
      iframe Hstr
      iunfold demoteTie
      iexists γr
      iframe Hpr Hout Hgv
    iapply HΦ
    itrivial
  · simp only [hdc, decide_false, Bool.not_false]
    wp_auto_lc 1
    wp_apply (demote_close dc γr.2.2.2.2.2.2.1 hdc) $$ [$Hlc1 $Hgv $Hout] as Hgv
    (try wp_auto)
    imod (notif_wclose lp γl np' ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
        Hmeta Hbl Hgv Hhist Htm]
    · iframe #
      inext
      ihave Htm := lessorTimeMu_dc (GF := GF) γl M _ chan.nil 1 $$ Htm
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      isplitr
      · ipureintro; exact HL
      iunfold lessorExtra
      iexists chan.nil, np', h', [], bl
      iframe
      iframe Hstr
      iunfold demoteTie
      iexists γr
      iframe Hpr Hout Hgv
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
