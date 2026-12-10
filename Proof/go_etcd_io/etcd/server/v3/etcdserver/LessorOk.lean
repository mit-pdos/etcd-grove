/-
The server's lessor contract (`lessorOk`: `Promote`, `Demote`, `ExpiredLeasesC`) of the real
lessor (2026-10-13, unit 9 of the backend). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`.

`lessorOk_of_lessorInv`: the lessor at `lp` (`lease.lessorInv`, its configuration and its
`expiredC` at the server's grant guard, `lease.lessorExpiredC`, D19n, the lease-grant plan's D1)
meets `lessorOk` at that guard,
from the specs of `Promote` and
`Demote` (both proved: `Demote` since prove-ps2-lease, `Promote` since prove-ps2-promote, 2026-11-21)
and the proof of `ExpiredLeasesC`. (prove-ps2-promote) `Promote` takes the level-0 token, which
the contract's caller pays from its thread token, and the bounds `threadBound GF ≤ 2^30 - 1`,
`receiptBound GF ≤ 2^62`, which the server's construction gives (`2^28`, `2^48`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Promote
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Demote
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__ExpiredLeasesC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

section bag
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
  [IntoValTyped (GF := GF) V t]

/-- (review M1, 2026-11-02; a local workaround: a fact of Perennial's `isChanBag`, which has no
such law yet, `notes/perennial-changes.md`) The bag invariant is monotone in its payload. -/
theorem chanBagInv_mono (γ : ChanNames) (P Q : V → IProp GF) (h : ∀ v, P v ⊢ Q v) :
    chanBagInv γ P ⊢ chanBagInv γ Q := by
  unfold chanBagInv
  refine exists_mono fun s => sep_mono_right ?_
  cases s <;> first
    | exact .rfl
    | exact h _
    | exact BigSepL.bigSepL_mono_of_forall (fun {_ _} => h _)

/-- (review M1; local, as `chanBagInv_mono`) **A bag's payload may be replaced by an equivalent
one**. -/
theorem isChanBag_iff (γ : ChanNames) (ch : Loc) (P Q : V → IProp GF) (h1 : ∀ v, P v ⊢ Q v)
    (h2 : ∀ v, Q v ⊢ P v) : isChanBag γ ch P ⊢ isChanBag γ ch Q := by
  rw [isChanBag_unseal]; unfold isChanBagDef
  iintro ⟨#Hch, #Hinv⟩
  isplitr
  · iexact Hch
  iapply inv_iff $$ Hinv
  inext; imodintro
  isplit
  · iintro H; iapply (chanBagInv_mono γ P Q h1) $$ H
  · iintro H; iapply (chanBagInv_mono γ Q P h2) $$ H

end bag

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (Lease stage B step 4, #90 r7 (P1)) At the server's pins, `Wp` holds of every id at every epoch (as
`srvWPins_wg`): `Promote`'s payload. -/
theorem srvWPins_wp (γk : KVNames) (γl : GName) (ε : Nat) : srvWPins (GF := GF) γk γl ⊢ □ (∀ id : w64, lease.lessorWp γl id ε) := by
  unfold srvWPins lease.lessorTimePins lease.lessorWp lease.lessorWv
  iintro #Hp
  icases Hp with ⟨%γt, #Hpin, #Hsv⟩
  imodintro
  iintro %id
  iexists γt, (lease.wvPred (GF := GF) (fun _ _ _ => iprop(True)) (fun _ _ _ => iprop(True))
    (fun _ _ _ => iprop(True)))
  iframe Hpin Hsv
  isplitr
  · ipureintro; intro _ _ _ _ _; exact .rfl
  rw [show lease.wvPred (GF := GF) (fun _ _ _ => iprop(True)) (fun _ _ _ => iprop(True))
    (fun _ _ _ => iprop(True)) (1, γl, [id], ε) = iprop(True) from rfl]
  imodintro; ipureintro; trivial

/-- (S5 step 5b) At the server's pins, `Wp` of each id of a list: `Promote`'s payload over the live list. -/
theorem srvWPins_wpL (γk : KVNames) (γl : GName) (ε : Nat) (L : List w64) :
    srvWPins (GF := GF) γk γl ⊢ [∗list] id ∈ L, □ lease.lessorWp γl id ε :=
  (srvWPins_wp γk γl ε).trans (BigSepL.bigSepL_intro fun _ _ _ => by
    iintro #H
    imodintro
    iapply H)

/-- **The server's lessor contract, of the real lessor** at `lp`, (its grant guard the server's,
`srvGrantGuard lg on`: the lease-grant plan's D1; until then `False`, D45): `expiredC`'s payload is
`lessorOk`'s (the lease-expiry plan's X4, 2026-11-04: until then the guard refuted it and the bag was
of `False`, `isChanBag_iff`, review M1). -/
theorem lessorOk_of_lessorInv
    (hPromote : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (hDemote : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (hExp : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (hb : threadBound GF ≤ 2 ^ 30 - 1) (hr : receiptBound GF ≤ 2 ^ 48)
    (lp : Loc) (γl : GName) (γk : KVNames) (lg on : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp γl ∗ lease.lessorCfg lp ∗ lease.lessorExpiredC lp (srvGrantGuard lg on) ∗
      lease.lessorRdPool γl ⊢
      lessorOk γk lg on (lease.lessorIface lp) := by
  iintro ⟨#Hpkg, #Hinv, #Hcfg, #Hexp, #Hpool⟩
  iunfold lessorOk
  iexists (interface.mk (go.GoType.PointerType lease.lessor.ty) #lp)
  isplitr
  · ipureintro; rfl
  isplitr
  · -- (ruling 1) the apply thread's epoch half names its own lessor name `γe`: `Promote` at it
    iintro !> %d %γe %ε %n %q %L %Φ !> ⟨Htt, Hep, %Hεn, %Hd0, HLL⟩ HΦ
    iunfold lessorEpoch at Hep
    icases Hep with ⟨%lp', %Hl', #Hinv', Heh, #Hpins⟩
    have hlp : lp' = lp := by
      simp only [lease.lessorIface, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at Hl'
      exact (go.intoVal_inj Hl'.2).symm
    subst hlp
    icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨H0, Htt⟩
    ihave #HWp := srvWPins_wpL γk γe n L $$ Hpins
    iapply (hPromote lp' γe d ε n q L) $$ [H0 Heh HLL]
    · iframe #; iframe H0 Heh HLL; ipureintro; exact ⟨Hεn, hb, hr, Hd0.1, Hd0.2⟩
    inext
    iintro ⟨H0, Heh, HLL⟩
    iapply HΦ
    iframe HLL
    isplitl [H0 Htt]
    · iapply (threadTok_level0 (GF := GF)).2
      iframe
    iunfold lessorEpoch
    iexists lp'
    iframe Hinv' Heh Hpins
    ipureintro; rfl
  isplitr
  · -- (#90 r36) with the apply thread's epoch half (`some`): `Demote` at its name, the epoch ended
    iintro !> %oγ %Φ !> Hep HΦ
    cases oγ with
    | none =>
      wp_apply (hDemote lp γl none) as -
      · iframe #; simp only [lease.epochHalfO]; itrivial
      iapply HΦ
      isplitr
      · simp only [lessorEpochO]; itrivial
      iintro %γl' %ε' %Hn
      cases Hn
    | some p =>
      obtain ⟨γe, ε⟩ := p
      simp only [lessorEpochO]
      iunfold lessorEpoch at Hep
      icases Hep with ⟨%lp', %Hl', #Hinv', Heh, #Hpins⟩
      have hlp : lp' = lp := by
        simp only [lease.lessorIface, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at Hl'
        exact (go.intoVal_inj Hl'.2).symm
      subst hlp
      wp_apply (hDemote lp' γe (some ε)) $$ [Heh] as ⟨Heh, Hend⟩
      · iframe #; simp only [lease.epochHalfO]; iexact Heh
      simp only [lease.epochHalfO]
      iapply HΦ
      isplitl [Heh]
      · iunfold lessorEpoch
        iexists lp'
        iframe Hinv' Heh Hpins
        ipureintro; rfl
      iintro %γl' %ε' %Hs
      simp only [Option.some.injEq, Prod.mk.injEq] at Hs
      obtain ⟨rfl, rfl⟩ := Hs
      iapply Hend
      ipureintro; rfl
  isplitr
  · iintro !> %Φ !> - HΦ
    iapply (hExp lp (srvGrantGuard lg on)) $$ []
    · iframe #
    iintro %c !> ⟨%γc, #Hb⟩
    iapply HΦ
    iexists γc
    iexact Hb
  · iexists lp, γl
    iframe Hinv Hpool
    ipureintro; exact ⟨rfl, hb⟩

end proof

end EtcdGrove
end Perennial
