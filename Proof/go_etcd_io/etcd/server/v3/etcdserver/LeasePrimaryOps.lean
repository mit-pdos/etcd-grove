/-
**The lease-primary fields' atomic operations** (lease timing S5 stage B, #90, 2026-12-06; the first
slice): `Load`/`Store` of `leaseClaimLatest` and `leaseClaimMine` in the claim fields' invariant
(`srvLeaseClaimInv`), `Load`/`Swap` of `leaseConf` in the confirmation invariant (`srvLeaseConfInv`),
any value (this slice ties them to nothing). Lemmas for the fix's functions' proofs. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedPrefix

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {γkc : KVNames} {γl0 : GName}

/-- **`Load` of `leaseClaimLatest`**: a pointer at the claim the ghost holds (`claimPtrAt`); (the claim tie's
ghost, ledger 2026-12-07) with the caller's optional half of it (`claimHalfOpt`), that claim the half's. -/
theorem srvClaimLatest_wp_load (s : Loc) (γcl : GName) (h : Option w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv (GF := GF) s γcl γkc γl0 ∗
        claimHalfOpt γcl h }}
      (App (Val ((srvClaimLatestAddr s) @!! go.GoType.PointerType
          (_root_.Perennial.sync.atomic.Pointer.ty leaseClaim.ty) @!! go!"Load")) (Val #()))
    {{ (pl : Loc), RET #pl; ∃ c : w64, claimPtrAt pl c ∗ ⌜∀ cl, h = some cl → c = cl⌝ ∗ claimHalfOpt γcl h }} := by
  iintro %Φ ⟨#Hpkg, #Hci, Hh⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseClaimInv at Hci
  icases Hci with ⟨#Hinv, -, -⟩
  wp_apply_core (sync.atomic.Pointer.wp_Load (T' := leaseClaim) leaseClaim.ty (srvClaimLatestAddr s) (DFrac.own 1)) $$ [] [HΦ Hh]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pl, %m, %c, Hp, #Hpo, Hg, Hm, #Ht⟩
  ihave %Hag : ⌜∀ cl, h = some cl → c = cl⌝ $$ [Hg Hh]
  · cases h with
    | none => ipureintro; intro cl hc; cases hc
    | some cl =>
      iunfold claimHalfOpt at Hh
      ihave %Hc := dghostVar_agree _ _ _ _ _ $$ Hg Hh
      ipureintro; intro cl' hc; cases hc; exact Hc
  iexists pl
  iframe Hp
  iintro Hp
  imod Hmask with -
  imod Hclose $$ [Hp Hm Hg] with -
  · inext; iexists pl, m, c; iframe Hp Hm Hg Hpo Ht
  imodintro
  (try wp_auto)
  iapply HΦ
  iexists c
  iframe Hpo Hh
  ipureintro; exact Hag

/-- **`Load` of `leaseClaimLatest` under T3′'s floor** (#90 S7b, pg36; ledger "2026-12-11 pg31", T3′):
`srvClaimLatest_wp_load` with the applied index's invariant over `E` (`srvAppliedInvM`, opened at the same `Load`:
`srvN` and `srvLeasePrimaryN` are disjoint): the floor's `¼` of `γcl` agrees with the claim loaded, and its
`claimFloor` at the authority's index bounds every applied prefix the caller lists (`claimFloor_applieds`). -/
theorem srvClaimLatest_wp_loadF (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Ps : List (List EntryModel))
    (h : Option w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv (GF := GF) s E.γcl γkc γl0 ∗
        srvAppliedInvM s E γr ∗ ([∗list] P ∈ Ps, appliedPrefixLb γr P) ∗ claimHalfOpt E.γcl h }}
      (App (Val ((srvClaimLatestAddr s) @!! go.GoType.PointerType
          (_root_.Perennial.sync.atomic.Pointer.ty leaseClaim.ty) @!! go!"Load")) (Val #()))
    {{ (pl : Loc), RET #pl; ∃ c : w64, claimPtrAt pl c ∗ ⌜∀ cl, h = some cl → c = cl⌝ ∗
        ⌜∀ P ∈ Ps, uint.Z (kvClaim γr.kv P) ≤ uint.Z c⌝ ∗ claimHalfOpt E.γcl h }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hainv, #HPs, Hh⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseClaimInv at Hci
  icases Hci with ⟨#Hinv, -, -⟩
  iunfold srvAppliedInvM at Hainv
  have hN : (↑srvN : CoPset) ⊆ ⊤ \ ↑srvLeasePrimaryN := fun q hq => by
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨by first | exact CoPset.mem_full | exact Iris.CoPset.mem_full | exact Iris.Std.CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide) q ⟨hq, h'⟩⟩
  wp_apply_core (sync.atomic.Pointer.wp_Load (T' := leaseClaim) leaseClaim.ty (srvClaimLatestAddr s) (DFrac.own 1)) $$ [] [HΦ Hh]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iinv Hainv with Ha Hclose2
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pl, %m, %c, Hp, #Hpo, Hg, Hm, #Ht⟩
  ihave %Hag : ⌜∀ cl, h = some cl → c = cl⌝ $$ [Hg Hh]
  · cases h with
    | none => ipureintro; intro cl hc; cases hc
    | some cl =>
      iunfold claimHalfOpt at Hh
      ihave %Hc := dghostVar_agree _ _ _ _ _ $$ Hg Hh
      ipureintro; intro cl' hc; cases hc; exact Hc
  iunfold srvAppliedBodyM at Ha
  icases Ha with ⟨%vat, %v0, %L0, %M, %pp, Hv, Hauth, HM, Hpp, %HMk, #HL0, #Hc0, #Hkl, Hfl⟩
  iunfold appliedFloor at Hfl
  icases Hfl with ⟨%af, %cf, Hgf, #Hcf, %Haf, %am, #Hlm, %ham⟩
  ihave %Hcc := dghostVar_agree _ _ _ _ _ $$ Hg Hgf
  ihave #Hcf' := claimFloor_mono γr af v0 cf Haf.1 $$ Hcf
  icases claimFloor_applieds γr (1 : Qp).half v0 cf Ps $$ [Hauth] with ⟨Hauth, %HPc⟩
  · iframe Hauth Hcf' HPs
  iexists pl
  iframe Hp
  iintro Hp
  imod Hmask with -
  imod Hclose2 $$ [Hv Hauth HM Hpp Hgf] with -
  · inext; iunfold srvAppliedBodyM; iexists vat, v0, L0, M, pp; iframe Hv Hauth HM Hpp HL0 Hc0 Hkl
    isplitr
    · ipureintro; exact HMk
    iunfold appliedFloor; iexists af, cf; iframe Hgf Hcf
    isplitr
    · ipureintro; exact Haf
    iexists am; iframe Hlm; ipureintro; exact ham
  imod Hclose $$ [Hp Hm Hg] with -
  · inext; iexists pl, m, c; iframe Hp Hm Hg Hpo Ht
  imodintro
  (try wp_auto)
  iapply HΦ
  iexists c
  iframe Hpo Hh
  ipureintro
  refine ⟨Hag, ?_⟩
  subst Hcc
  exact HPc

/-- **`Store` into `leaseClaimMine`** of a value tied to the lessor's epoch (`claimMineTie`: #90 r46). -/
theorem srvClaimMine_wp_store (s : Loc) (γcl : GName) (v : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv (GF := GF) s γcl γkc γl0 ∗
        claimMineTie γkc s v γl0 }}
      (App (Val ((srvClaimMineAddr s) @!! go.GoType.PointerType
          _root_.Perennial.sync.atomic.Uint64.ty @!! go!"Store")) (Val #v))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Ht⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseClaimInv at Hci
  icases Hci with ⟨#Hinv, -, -⟩
  wp_apply_core (sync.atomic.Uint64.wp_Store (srvClaimMineAddr s) v) $$ [] [HΦ]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pl, %m, %c, Hp, #Hpo, Hg, Hm, -⟩
  iexists m
  iframe Hm
  iintro Hm
  imod Hmask with -
  imod Hclose $$ [Hp Hm Hg] with -
  · inext; iexists pl, v, c; iframe Hp Hm Hg Hpo Ht
  imodintro
  (try wp_auto)
  iapply HΦ; itrivial

/-- **`Store` into `leaseClaimLatest`** of a pointer at the claim `c'` (`claimPtrAt`), (the claim tie's ghost,
ledger 2026-12-07) with the apply thread's half of the claim: both halves move to `c'`. -/
theorem srvClaimLatest_wp_store (s : Loc) (γcl : GName) (p : Loc) (c c' : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv (GF := GF) s γcl γkc γl0 ∗
        claimPtrAt p c' ∗ dghostVar γcl (DFrac.own (1 : Qp).half) c }}
      (App (Val ((srvClaimLatestAddr s) @!! go.GoType.PointerType
          (_root_.Perennial.sync.atomic.Pointer.ty leaseClaim.ty) @!! go!"Store")) (Val #p))
    {{ RET #(); dghostVar γcl (DFrac.own (1 : Qp).half) c' }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hp, Hh⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseClaimInv at Hci
  icases Hci with ⟨#Hinv, -, -⟩
  wp_apply_core (sync.atomic.Pointer.wp_Store (T' := leaseClaim) leaseClaim.ty (srvClaimLatestAddr s) p) $$ [] [HΦ Hh]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pl, %m, %c0, Hpl, -, Hg, Hm, #Ht⟩
  iexists pl
  iframe Hpl
  iintro Hpl
  imod Hmask with -
  imod dghostVar_update_halves c' _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
  imod Hclose $$ [Hpl Hm Hg] with -
  · inext; iexists p, m, c'; iframe Hpl Hm Hg Hp Ht
  imodintro
  (try wp_auto)
  iapply HΦ $$ Hh

/-- **`Store` into `leaseClaimLatest` under T3′'s floor** (#90 S7b, pg34): `srvClaimLatest_wp_store` with the apply
thread's `¼` of `E.γcl`, the floor's `¼` in an applied index's invariant over `E` (`appliedFloor`) moving with the
claim invariant's `½` to a claim `c'` at least `c` (`appliedFloor_raise`). -/
theorem srvClaimLatest_wp_storeF (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (p : Loc) (c c' : w64)
    (hc : uint.Z c ≤ uint.Z c') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv (GF := GF) s E.γcl γkc γl0 ∗
        srvAppliedInvM s E γr ∗ claimPtrAt p c' ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c }}
      (App (Val ((srvClaimLatestAddr s) @!! go.GoType.PointerType
          (_root_.Perennial.sync.atomic.Pointer.ty leaseClaim.ty) @!! go!"Store")) (Val #p))
    {{ RET #(); dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c' }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hainv, #Hp, Hh⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseClaimInv at Hci
  icases Hci with ⟨#Hinv, -, -⟩
  iunfold srvAppliedInvM at Hainv
  have hN : (↑srvN : CoPset) ⊆ ⊤ \ ↑srvLeasePrimaryN := fun q hq => by
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨by first | exact CoPset.mem_full | exact Iris.CoPset.mem_full | exact Iris.Std.CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide) q ⟨hq, h'⟩⟩
  wp_apply_core (sync.atomic.Pointer.wp_Store (T' := leaseClaim) leaseClaim.ty (srvClaimLatestAddr s) p) $$ [] [HΦ Hh]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iinv Hainv with Ha Hclose2
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pl, %m, %c0, Hpl, -, Hg, Hm, #Ht⟩
  iunfold srvAppliedBodyM at Ha
  icases Ha with ⟨%vat, %v0, %L0, %M, %pp, Hv, Hauth, HM, Hpp, %HMk, #HL0, #Hc0, #Hkl, Hfl⟩
  iexists pl
  iframe Hpl
  iintro Hpl
  imod Hmask with -
  imod appliedFloor_raise E γr v0 pp c0 c c' hc $$ Hfl Hh Hg with ⟨Hfl, Hh, Hg⟩
  imod Hclose2 $$ [Hv Hauth HM Hpp Hfl] with -
  · inext; iunfold srvAppliedBodyM; iexists vat, v0, L0, M, pp; iframe Hv Hauth HM Hpp HL0 Hc0 Hkl Hfl
    ipureintro; exact HMk
  imod Hclose $$ [Hpl Hm Hg] with -
  · inext; iexists p, m, c'; iframe Hpl Hm Hg Hp Ht
  imodintro
  (try wp_auto)
  iapply HΦ $$ Hh

/-- **`Load` of `leaseClaimMine`**: some value, tied to the lessor's epoch (`claimMineTie`: #90 r46). -/
theorem srvClaimMine_wp_load (s : Loc) (γcl : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv (GF := GF) s γcl γkc γl0 }}
      (App (Val ((srvClaimMineAddr s) @!! go.GoType.PointerType
          _root_.Perennial.sync.atomic.Uint64.ty @!! go!"Load")) (Val #()))
    {{ (m : w64), RET #m; claimMineTie γkc s m γl0 }} := by
  iintro %Φ ⟨#Hpkg, #Hci⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseClaimInv at Hci
  icases Hci with ⟨#Hinv, -, -⟩
  wp_apply_core (sync.atomic.Uint64.wp_Load (srvClaimMineAddr s) (DFrac.own 1)) $$ [] [HΦ]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pl, %m, %c, Hp, #Hpo, Hg, Hm, #Ht⟩
  iexists m
  iframe Hm
  iintro Hm
  imod Hmask with -
  imod Hclose $$ [Hp Hm Hg] with -
  · inext; iexists pl, m, c; iframe Hp Hm Hg Hpo Ht
  imodintro
  (try wp_auto)
  iapply HΦ; iexact Ht

/-- (#90 S8b, pg51) **`confPtrOk`'s guarded conjunct, kept**: two copies of it (its stamp and anchor are
persistent; the guards are pure). -/
theorem confStampGuard_dup (γk : KVNames) (c : leaseConfirmation) :
    iprop(⌜γk.lm = .revocable⌝ -∗ (⌜c.claim' ≠ W64 0⌝ → ∃ τc : Rat, stampOkK (GF := GF) γk c.claim' τc ∗
      lease.xAnchorAt c.at' τc)) ⊢
    iprop((⌜γk.lm = .revocable⌝ -∗ (⌜c.claim' ≠ W64 0⌝ → ∃ τc : Rat, stampOkK (GF := GF) γk c.claim' τc ∗
      lease.xAnchorAt c.at' τc)) ∗
    (⌜γk.lm = .revocable⌝ -∗ (⌜c.claim' ≠ W64 0⌝ → ∃ τc : Rat, stampOkK (GF := GF) γk c.claim' τc ∗
      lease.xAnchorAt c.at' τc))) := by
  iintro H
  by_cases hl : γk.lm = .revocable
  · by_cases hc : c.claim' ≠ W64 0
    · ihave H := H $$ %hl
      ihave #Hs : iprop(∃ τc : Rat, stampOkK (GF := GF) γk c.claim' τc ∗ lease.xAnchorAt c.at' τc) $$ [H]
      · iapply H; ipureintro; exact hc
      isplitl []
      · iintro %_ %_; iexact Hs
      · iintro %_ %_; iexact Hs
    · isplitl [H]
      · iexact H
      · iintro %_ %hc'; iexfalso; ipureintro; exact hc hc'
  · isplitl [H]
    · iexact H
    · iintro %hl'; iexfalso; ipureintro; exact hl hl'

/-- **`Load` of `leaseConf`**: nil, or a read-only confirmation whose `done` is a close-once channel
(its token stays in the invariant). (#90 S8b, pg51) With `confPtrOk`'s guarded conjunct (a copy; the
invariant keeps the other, `confStampGuard_dup`): in a revocable deployment, a confirmation of a claim other
than `0` carries its claim's stamp and its `at`'s anchor. -/
theorem srvLeaseConf_wp_load (γk : KVNames) (s : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseConfInv (GF := GF) γk s }}
      (App (Val ((srvLeaseConfAddr s) @!! go.GoType.PointerType
          (_root_.Perennial.sync.atomic.Pointer.ty leaseConfirmation.ty) @!! go!"Load")) (Val #()))
    {{ (pc : Loc), RET #pc; ⌜pc = null⌝ ∨ ∃ (c : leaseConfirmation) (γt : GName),
          pc ↦□ c ∗ lease.onceRecv c.done' γt ∗
          (⌜γk.lm = .revocable⌝ -∗ (⌜c.claim' ≠ W64 0⌝ → ∃ τc : Rat, stampOkK γk c.claim' τc ∗
            lease.xAnchorAt c.at' τc)) }} := by
  iintro %Φ ⟨#Hpkg, #Hcf⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseConfInv at Hcf
  icases Hcf with ⟨#Hinv, -⟩
  wp_apply_core (sync.atomic.Pointer.wp_Load (T' := leaseConfirmation) leaseConfirmation.ty (srvLeaseConfAddr s)
    (DFrac.own 1)) $$ [] [HΦ]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%pc, Hp, Hpo⟩
  iexists pc
  iframe Hp
  iintro Hp
  iunfold confPtrOk at Hpo
  icases Hpo with (%Hnil | ⟨%c, %γt, #Hc, #Hr, Ht, Hst⟩)
  · imod Hmask with -
    imod Hclose $$ [Hp] with -
    · inext; iexists pc; iframe Hp; iunfold confPtrOk; ileft; ipureintro; exact Hnil
    imodintro
    iapply HΦ
    ileft; ipureintro; exact Hnil
  · ihave ⟨Hst, Hst'⟩ := confStampGuard_dup γk c $$ Hst
    imod Hmask with -
    imod Hclose $$ [Hp Ht Hst] with -
    · inext; iexists pc; iframe Hp; iunfold confPtrOk; iright; iexists c, γt; iframe Hc Hr Ht Hst
    imodintro
    iapply HΦ
    iright; iexists c, γt; iframe Hc Hr Hst'

/-- **`Swap` of `leaseConf`** to a fresh confirmation with its close token: the old one, nil or with
its close token (which the caller spends on `close(old.done)`). -/
theorem srvLeaseConf_wp_swap (γk : KVNames) (s : Loc) (p : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseConfInv (GF := GF) γk s ∗ £ 1 ∗ £ 1 ∗ confPtrOk γk p }}
      (App (Val ((srvLeaseConfAddr s) @!! go.GoType.PointerType
          (_root_.Perennial.sync.atomic.Pointer.ty leaseConfirmation.ty) @!! go!"Swap")) (Val #p))
    {{ (pc : Loc), RET #pc; confPtrOk γk pc }} := by
  iintro %Φ ⟨#Hpkg, #Hcf, Hlc, Hlc2, Hp⟩ HΦ
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold srvLeaseConfInv at Hcf
  icases Hcf with ⟨#Hinv, -⟩
  wp_apply_core (sync.atomic.Pointer.wp_Swap (T' := leaseConfirmation) leaseConfirmation.ty (srvLeaseConfAddr s) p) $$ [] [HΦ Hlc Hlc2 Hp]
  · iexact Hatomic
  iinv Hinv with Hi Hclose
  -- the invariant's content is under a later (`Swap`'s update has no step): the credit strips it
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvLeasePrimaryN) $$ Hlc Hi with Hi
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvLeasePrimaryN) $$ Hlc2 HΦ with HΦ
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  icases Hi with ⟨%pc, Hpc, Hpo⟩
  iexists pc
  iframe Hpc
  iintro Hpc
  imod Hmask with -
  imod Hclose $$ [Hpc Hp] with -
  · inext; iexists p; iframe Hpc Hp
  imodintro
  (try wp_auto)
  iapply HΦ
  iexact Hpo

/-- **A receive on the wake-up channel** (`leasePrimaryLoop`'s `select`): it never sees the channel
closed (`kickStateOk`), so it commits only with a sent value. -/
theorem kick_recv_au (γk : ChanNames) (Φ : Unit → Bool → IProp GF) :
    ⊢ inv srvLeasePrimaryN iprop(∃ st : ChanState Unit, ownChan γk Unit st ∗ ⌜kickStateOk st⌝) -∗
      Φ () true -∗ recvAu γk Unit Φ := by
  iintro #Hinv HΦ
  unfold recvAu
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  icases Hi with ⟨%st, Hoc, %Hst⟩
  iexists st
  iframe Hoc
  cases st with
  | SndPending v =>
    dsimp only
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; iframe Hoc; ipureintro; trivial
    imodintro
    iexact HΦ
  | Idle =>
    dsimp only
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvPending; iframe Hoc; ipureintro; trivial
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    icases Hi with ⟨%st, Hoc, %Hst⟩
    iexists st
    iframe Hoc
    cases st with
    | SndCommit v =>
      dsimp only
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc] with -
      · inext; iexists .Idle; iframe Hoc; ipureintro; trivial
      imodintro
      iexact HΦ
    | Closed d => simp only [kickStateOk] at Hst
    | _ => dsimp only; itrivial
  | Buffered b =>
    cases b with
    | nil => dsimp only; itrivial
    | cons v rest =>
      dsimp only
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc] with -
      · inext; iexists .Buffered rest; iframe Hoc; ipureintro; trivial
      imodintro
      iexact HΦ
  | Closed d => simp only [kickStateOk] at Hst
  | _ => dsimp only; itrivial

/-- **The apply thread's view of the lease-primary fields** (`isServer`'s fields, `srvFieldsAt`): the claim
fields, the lessor and its contract, the member id and the leadership. -/
theorem isServer_leasePrimary (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServer (GF := GF) s γ ci TM E ρ γr ⊢ ∃ (l : GoInterface) (id : w64),
      srvLeaseClaimInv s E.γcl ρ.kv (mvcc.api.mvccLeases E.γ) ∗ srvLessorAddr s ↦□ l ∗ lessorOk ρ.kv E.lg ρ.kv.au l ∗
      srvMemberIDAddr s ↦□ id ∗ srvLeadInv s := by
  iintro #H
  iunfold isServer at H
  icases H with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAt at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, #Hlf, #Hlok, -, -, -, -, -, -, #Hmid, #Hlead, -, -, -, -, -, #Hc⟩
  iexists v.lessor, v.memberID
  iframe Hc Hlf Hlok Hmid Hlead

/-- The configuration's tick fields, from the proposer's view (`srvReqFieldsAtM`'s tenth and eleventh
conjuncts). -/
theorem isServerReqM_cfgTicks (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) on s E ρ ⊢ ∃ et tm : w64,
      srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm := by
  cases on
  · unfold isServerReqM
    iintro ⟨⟨%v, #Hf⟩, -⟩
    unfold srvReqFieldsAtM
    icases Hf with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -⟩
    iexists v.electionTicks, v.tickMs
    iframe Het Htm
  · unfold isServerReqM
    iintro ⟨⟨%v, #Hf⟩, -, -⟩
    unfold srvReqFieldsAtM
    icases Hf with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -⟩
    iexists v.electionTicks, v.tickMs
    iframe Het Htm

/-- The member id, from the proposer's view (`srvReqFieldsAtM`'s sixteenth conjunct). -/
theorem isServerReqM_memberID (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) on s E ρ ⊢ ∃ id : w64, srvMemberIDAddr s ↦□ id := by
  cases on
  · unfold isServerReqM
    iintro ⟨⟨%v, #Hf⟩, -⟩
    unfold srvReqFieldsAtM
    icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hid, -⟩
    iexists v.memberID
    iexact Hid
  · unfold isServerReqM
    iintro ⟨⟨%v, #Hf⟩, -, -⟩
    unfold srvReqFieldsAtM
    icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hid, -⟩
    iexists v.memberID
    iexact Hid

end proof

end EtcdGrove
end Perennial
