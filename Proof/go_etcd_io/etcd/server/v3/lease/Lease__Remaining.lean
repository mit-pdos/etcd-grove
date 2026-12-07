/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__Remaining.lean`. Lean-first (no Rocq
counterpart); the lease-read plan (2026-10-31); the clock (S5 stage A, 2026-12-06): `time.Until` as a
clock read (`time.Until.atomicSpec`), and the premise `leasesNoExpiry` at it (`leasesNoExpiryUntil`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.time.Time__IsZero
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Spec.time.UntilAtomic
public import Spec.go_etcd_io.etcd.server.v3.lease.LeasesNoExpiryUntil

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.Lease.Remaining.wp_proof
    (hIZ : time.Time.IsZero.spec (GF := GF) (hG := hG))
    (hUntil : time.Until.atomicSpec (GF := GF) (hG := hG))
    (hNoExp : lease.leasesNoExpiryUntil.spec (GF := GF) (hG := hG))
    (hDrift : Clock.readingDrift.law (GF := GF) (hG := hG)) :
    lease.Lease.Remaining.spec (GF := GF) (hG := hG) := by
  intro γl l oe oa
  wp_start as ⟨#Hlo, Htt, %Hb, Hfrag, #Hanc⟩
  iunfold isLeaseObj at Hlo
  icases Hlo with ⟨%Hnn, -, -, #HexG, -, #Hpe⟩
  icases Hpe $$ %Hb with ⟨%γe, #Hpe⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  iapply fupd_wp
  imod threadPool.borrowL leaseExpPoolN leaseLvl γe (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l)) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hpe Htt] with ⟨Hslot, Hloan⟩
  · iframe #; iframe
  imodintro
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (sync.RWMutex.wp_RLock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hslot] as ⟨Hlk, HR⟩
  iunfold leaseExpiry at HR
  icases HR with ⟨%e, He⟩
  -- the caller's share of `l.expiry`, if lent, is at the value read
  icases expiryFrag_agree l oe _ e $$ [$Hfrag $He] with ⟨%Htie, Hfrag, He⟩
  wp_apply hIZ $$ [$He] as %b ⟨%Hbz, He⟩
  subst Hbz
  wp_if_destruct
  · -- the expiry unset: `MaxInt64`
    iapply wp_fupd
    wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
    · inext; iunfold leaseExpiry; iexists e; iexact He
    imod threadPool.giveBackL leaseExpPoolN leaseLvl γe (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l))
      ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpe Hloan Hslot] with Htt
    · iframe #; iframe
    imodintro
    (try wp_auto)
    iapply HΦ
    iframe Htt Hfrag
    iexists e
    isplitr
    · ipureintro; exact Htie
    iunfold remainingOf; ileft; ipureintro; decide
  · -- the expiry set: the time until it, a clock read
    by_cases hNE : leasesNoExpiry
    · -- under the premise: positive
      wp_apply (hNoExp hNE l _ e) $$ [$Htime $He] as %d ⟨He, %Hd⟩
      · ipureintro; exact Hif
      iapply wp_fupd
      wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
      · inext; iunfold leaseExpiry; iexists e; iexact He
      imod threadPool.giveBackL leaseExpPoolN leaseLvl γe (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l))
        ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpe Hloan Hslot] with Htt
      · iframe #; iframe
      imodintro
      (try wp_auto)
      iapply HΦ
      iframe Htt Hfrag
      iexists e
      isplitr
      · ipureintro; exact Htie
      iunfold remainingOf; ileft; ipureintro; exact Hd
    · -- otherwise: the read, within the drift bound of the anchor
      imod leaseAnchor_bound oa $$ Hanc with #Hlb
      wp_apply (hUntil (anchorBound oa) e (fun τ' _ => iprop(realTimeLb τ')))
          $$ [$Htime $Hlb] as %d ⟨%mono, %s, %τ', #Hτ, #Hlbm, %Hr, #Hs, %Hd⟩
      · iunfold Clock.readAU
        iintro %mono %τ' %prev %Hr %Hprev %HR Ho
        ihave #Hτ := ownRealTime_lb τ' $$ Ho
        imodintro
        dsimp only
        iframe Ho Hτ
      -- the read, within the drift bound of the anchor (the interim drift law)
      ihave %Hp : ⌜∀ a, oa = some a → Clock.clockPairOk (a.mono, a.τ) (mono, τ')⌝ $$ []
      · rcases oa with _ | a
        · ipureintro; intro a h; cases h
        · icases leaseAnchor_some_elim a $$ Hanc with ⟨#Ham, #Hat, -⟩
          ihave %Hd := hDrift (a.mono, a.τ) (mono, τ') $$ [Ham Hat Hlbm Hτ]
          · iunfold Clock.bootReading
            isplitl [Ham Hat]
            · isplitl [Ham]
              · iexact Ham
              · iexact Hat
            · isplitl [Hlbm]
              · iexact Hlbm
              · iexact Hτ
          ipureintro; intro a' h; cases h; exact Hd
      -- the anchor's `startNano` is the one `Until` read
      ihave %Hsa : ⌜∀ a, oa = some a → s = a.s⌝ $$ []
      · rcases oa with _ | a
        · ipureintro; intro a h; cases h
        · icases leaseAnchor_some_elim a $$ Hanc with ⟨-, -, #Ha⟩
          icombine Hs Ha gives %Heq
          ipureintro; intro a' h; cases h; exact Heq
      iapply wp_fupd
      wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
      · inext; iunfold leaseExpiry; iexists e; iexact He
      imod threadPool.giveBackL leaseExpPoolN leaseLvl γe (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l))
        ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpe Hloan Hslot] with Htt
      · iframe #; iframe
      imodintro
      (try wp_auto)
      iapply HΦ
      iframe Htt Hfrag
      iexists e
      isplitr
      · ipureintro; exact Htie
      iunfold remainingOf
      by_cases hpos : 0 < sint.Z d
      · ileft; ipureintro; exact hpos
      · iright
        isplitr
        · ipureintro; exact hNE
        iexists τ'
        iframe Hτ
        ipureintro
        exact realExpiry_le (fun a h => ⟨Hp a h, by subst h; exact Hr, Hsa a h⟩) Hd (by omega)

end proof

end EtcdGrove
end Perennial
