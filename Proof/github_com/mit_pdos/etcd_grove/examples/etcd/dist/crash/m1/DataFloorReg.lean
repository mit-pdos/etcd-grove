/- Lean-first (no Rocq counterpart).

**The member's floor registry** (I-S; WAL lead 43, 2026-12-13; codex-1 #92 7677913210, option (A) of 7677898735).
Each open allocates a fresh floor `γf`, and a WAL record's certificate names the floor of the generation that wrote
it, through an existential `γf` (`walPreCertsAt`). After two crashes (one before Start) the torn record still names
`γf1` while the open sees only the last retired floor. The registry ties every floor the member ever opened to the
current one, at the data store owner:

* `floorConv γs γo γc`: a certificate at floor `γo` is one at floor `γc` (persistent).
* `floorMem γr γf`: `γf` is a floor of the member whose registry is `γr` (persistent; minted at the open that
  allocates `γf`, beside the WAL's conversions, so a record's existential floor cannot name another member's or a
  future floor).
* `floorReg γr γs γc`: the owner's registry, current floor `γc`: its authority, with each registered floor's
  membership and conversion to `γc`. One assertion in every phase: a crash keeps it unchanged (it holds no physical
  state), an open moves it to the new floor (`floorReg_open`, composing the conversions).
* `memberQF γr γs γf x`: the member's `QF` instance (the WAL's cross-generation certificate form): the old-floor
  arm with its membership, or the bare saved arm (the directory tie only).
* `floorReg_use`, `memberQF_use`: the consumer, at the actual current floor.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorRetire
public import Perennial.GooseLang.NotCrashed

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (I-S) **The member's `QF`**: the old-floor arm, a certificate at a floor of this member, or the bare saved arm. -/
def memberQF (γr γs γf : GName) (x : w64) : IProp GF :=
  iprop((bkImage.srvSnapSd γs γf x ∗ floorMem γr γf) ∨ snapSaved γs x)

instance memberQF_persistent (γr γs γf : GName) (x : w64) : Persistent (memberQF (GF := GF) γr γs γf x) := by
  unfold memberQF bkImage.srvSnapSd bkImage.snapRecF; infer_instance

theorem floorConv_refl (γs γc : GName) : ⊢ floorConv (GF := GF) γs γc γc := by
  iunfold floorConv
  isplitr
  · iintro !> %j - #Hlb
    imodintro; iexact Hlb
  imodintro
  iintro %x Hx
  imodintro
  iunfold Perennial.EtcdGrove.Robust.SDK
  iright
  iexists x
  isplitr
  · ipureintro; rfl
  iunfold bkImage.srvSnapSd at Hx
  icases Hx with (⟨#Ha, #Hb⟩ | #Hl)
  · imodintro
    iunfold bkImage.srvSnapSd
    ileft
    iframe Ha Hb
  · imodintro
    iunfold bkImage.srvSnapSd
    iright
    iexact Hl

theorem floorConv_trans (γs γa γb γc : GName) :
    floorConv (GF := GF) γs γa γb ∗ floorConv γs γb γc ⊢ floorConv γs γa γc := by
  iintro ⟨#Hab, #Hbc⟩
  iunfold floorConv at Hab Hbc
  icases Hab with ⟨#HabL, #Hab⟩
  icases Hbc with ⟨#HbcL, #Hbc⟩
  iunfold floorConv
  isplitr
  · iintro !> %j %hj #Ha
    imod HabL $$ %j %hj Ha with #Hb
    iapply HbcL $$ %j %hj Hb
  imodintro
  iintro %x Hx
  imod Hab $$ %x Hx with Hs
  iunfold Perennial.EtcdGrove.Robust.SDK at Hs
  icases Hs with (%h0 | ⟨%y, %hy, #Hy⟩)
  · imodintro
    iunfold Perennial.EtcdGrove.Robust.SDK
    ileft; ipureintro; exact h0
  · imod Hbc $$ %y Hy with Hc
    imodintro
    rw [← hy]
    iexact Hc

/-- (I-S) **The open's conversion from the retired floor** (`floorRet_convert`): the open re-certifies `0` and the held
images at the new floor `γn`, and, beside the positive-WAL evidence `pw` (WAL lead 55), starts `γn` at or above the
opened backend's stored index (agy-1's floor at `metaIdx D`), so the retired floor's certificates all convert. -/
theorem floorConv_ret (γs γp γn : GName) (d : DA) (pw : Prop) :
    floorRet (GF := GF) γp d pw ∗
      □ (∀ j, ⌜j = 0 ∨ d.snaps !! j ≠ none⌝ → Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γn) j) ∗
      □ (∀ D, ⌜pw⌝ → ⌜d.db = some D⌝ → monoNatLbOwn γn (uint.nat (metaIdx D))) ⊢
      floorConv γs γp γn := by
  iintro ⟨#Hr, #Hn, #Hlb⟩
  iunfold floorConv
  isplitr
  · iintro !> %j %hj #HL
    imod floorRet_db ↑floorRetN (fun _ h => h) γp d pw j $$ [$Hr $HL] with %h
    obtain ⟨D, hD, hle⟩ := h.1.resolve_left (Nat.ne_of_gt hj)
    ihave #Hl := Hlb $$ %D %(h.2 hj) %hD
    imodintro; iapply monoNatLbOwn_le j hle $$ Hl
  imodintro
  iintro %x Hx
  imod floorRet_convert ↑floorRetN (fun _ h => h) γs γp γn d pw x $$ [Hx] with (#Hs | %hD)
  · iframe Hr Hx Hn
  · imodintro; iexact Hs
  obtain ⟨hp, D, hD, hx⟩ := hD
  ihave #Hl := Hlb $$ %D %hp %hD
  ihave #Hl' := monoNatLbOwn_le (uint.nat x) hx $$ Hl
  imodintro
  iunfold Perennial.EtcdGrove.Robust.SDK
  iright
  iexists x
  isplitr
  · ipureintro; rfl
  imodintro
  iunfold bkImage.srvSnapSd
  iright
  iexact Hl'

/-- (I-S; WAL lead 55) **`floorConv_ret`'s backend premise at the open**: the open's floor `γn` starts at `f0`, the held
backend's stored index beside a WAL with a record (`dataOpenB_pin`'s `hf0`); a synced record is a record
(`not_walSyncedIn_of_nil`), so beside `pw := walSyncedIn (walOf w)` the new floor covers the backend's index. -/
theorem floorConv_lbOpen (γn : GName) (d : DA) (w : Perennial.EtcdGrove.Robust.WalAbs) (f0 : Nat)
    (hf0 : ∀ D, d.db = some D → ¬ noRecord w → f0 = uint.nat (metaIdx D)) :
    monoNatLbOwn (GF := GF) γn f0 ⊢
      □ (∀ D, ⌜walSyncedIn (walOf w)⌝ → ⌜d.db = some D⌝ → monoNatLbOwn γn (uint.nat (metaIdx D))) := by
  iintro #Hlb !> %D %hp %hD
  rw [← hf0 D hD (fun h0 => not_walSyncedIn_of_nil h0 hp)]
  iexact Hlb

/-- (I-S) **The registry at the first open**: a fresh registry with the first floor. -/
theorem floorReg_alloc (E : CoPset) (γs γc : GName) :
    ⊢ |={E}=> ∃ γr, floorReg (GF := GF) γr γs γc ∗ floorMem γr γc := by
  imod ghost_map_alloc_empty (GF := GF) (K := GName) (V := Unit) with ⟨%γr, Ha⟩
  imod ghost_map_insert_persist (GF := GF) γc () (by simp) $$ Ha with ⟨Ha, #Hm⟩
  imodintro
  iexists γr
  isplitl [Ha]
  · iunfold floorReg
    iexists _
    iframe Ha
    isplitr
    · ipureintro; exact GMap.lookup_insert _ _ _
    imodintro
    iintro %γo %hγo
    have : γo = γc := by
      by_cases hne : γo = γc
      · exact hne
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hne)] at hγo
        simp at hγo
    subst this
    isplitr
    · iunfold floorMem; iexact Hm
    iapply floorConv_refl
  · iunfold floorMem; iexact Hm

/-- (I-S) **The registry at an open**: from the retired current floor `γp` to the new floor `γn`, given the open's
conversion between them; every registered floor's conversion is composed with it, and `γn` is registered. -/
theorem floorReg_open (E : CoPset) (γr γs γp γn : GName) :
    floorReg (GF := GF) γr γs γp ∗ floorConv γs γp γn ⊢ |={E}=> floorReg γr γs γn ∗ floorMem γr γn := by
  iintro ⟨Hg, #Hpn⟩
  iunfold floorReg at Hg
  icases Hg with ⟨%S, Ha, %hp, #Hs⟩
  cases hn : S !! γn with
  | some u =>
    ihave ⟨#Hmn, -⟩ := Hs $$ %γn %(by cases u; exact hn)
    imodintro
    isplitl [Ha]
    · iunfold floorReg
      iexists S
      iframe Ha
      isplitr
      · ipureintro; cases u; exact hn
      imodintro
      iintro %γo %ho
      ihave ⟨#Hmo, #Hco⟩ := Hs $$ %γo %ho
      iframe Hmo
      iapply floorConv_trans γs γo γp γn
      iframe Hco Hpn
    · iexact Hmn
  | none =>
    imod ghost_map_insert_persist (GF := GF) γn () hn $$ Ha with ⟨Ha, #Hm⟩
    imodintro
    isplitl [Ha]
    · iunfold floorReg
      iexists _
      iframe Ha
      isplitr
      · ipureintro; exact GMap.lookup_insert _ _ _
      imodintro
      iintro %γo %ho
      by_cases he : γo = γn
      · subst he
        isplitr
        · iunfold floorMem; iexact Hm
        iapply floorConv_refl
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm he)] at ho
        ihave ⟨#Hmo, #Hco⟩ := Hs $$ %γo %ho
        iframe Hmo
        iapply floorConv_trans γs γo γp γn
        iframe Hco Hpn
    · iunfold floorMem; iexact Hm

/-- A bound earned by any generation of the member applies to the database
at rest, even after crashes during a subsequent restart. -/
theorem floorReg_db (E : CoPset) (hE : ↑floorRetN ⊆ E) (γr γs γc γo : GName) (d : DA) (pw : Prop) (j : Nat) :
    floorReg (GF := GF) γr γs γc ∗ floorRet γc d pw ∗ floorMem γr γo ∗ monoNatLbOwn γo j ⊢
      |={E}=> floorReg γr γs γc ∗ ⌜floorDB d j⌝ := by
  iintro ⟨Hg, #Hr, #Hm, #HL⟩
  by_cases hz : j = 0
  · imodintro; iframe Hg; ipureintro; exact .inl hz
  iunfold floorReg at Hg
  icases Hg with ⟨%S, Ha, %hc, #Hs⟩
  iunfold floorMem at Hm
  ihave %ho := ghost_map_lookup $$ Ha Hm
  ihave ⟨-, #Hco⟩ := Hs $$ %γo %ho
  iunfold floorConv at Hco
  icases Hco with ⟨#Hconv, -⟩
  imod fupd_mask_mono hE $$ (Hconv $$ %j %(Nat.pos_of_ne_zero hz) HL) with #Hc
  imod floorRet_db E hE γc d pw j $$ [$Hr $Hc] with %h
  imodintro; isplitl
  · iunfold floorReg; iexists S; iframe Ha Hs; ipureintro; exact hc
  · ipureintro; exact h.1

/-- (I-S) **Consumer**: a certificate at a registered floor is one at the registry's current floor. -/
theorem floorReg_use (E : CoPset) (hE : ↑floorRetN ⊆ E) (γr γs γc γo : GName) (x : w64) :
    floorReg (GF := GF) γr γs γc ∗ floorMem γr γo ∗ bkImage.srvSnapSd γs γo x ⊢
      |={E}=> floorReg γr γs γc ∗ Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γc) (uint.nat x) := by
  iintro ⟨Hg, #Hm, Hx⟩
  iunfold floorReg at Hg
  icases Hg with ⟨%S, Ha, %hc, #Hs⟩
  iunfold floorMem at Hm
  ihave %ho := ghost_map_lookup $$ Ha Hm
  ihave ⟨-, #Hco⟩ := Hs $$ %γo %ho
  iunfold floorConv at Hco
  icases Hco with ⟨-, #Hco⟩
  imod fupd_mask_mono hE $$ (Hco $$ %x Hx) with #Hc
  imodintro
  iframe Hc
  iunfold floorReg
  iexists S
  iframe Ha Hs
  ipureintro; exact hc

/-- (I-S) **Consumer of the member's `QF`** at the registry's current floor. -/
theorem memberQF_use (E : CoPset) (hE : ↑floorRetN ⊆ E) (γr γs γc γf : GName) (x : w64) :
    floorReg (GF := GF) γr γs γc ∗ memberQF γr γs γf x ⊢
      |={E}=> floorReg γr γs γc ∗
        (Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γc) (uint.nat x) ∨ snapSaved γs x) := by
  iintro ⟨Hg, Hq⟩
  iunfold memberQF at Hq
  icases Hq with (⟨Hx, #Hm⟩ | Hsv)
  · imod floorReg_use E hE γr γs γc γf x $$ [Hg Hx] with ⟨Hg, Hc⟩
    · iframe Hg Hm Hx
    imodintro
    iframe Hg
    ileft; iexact Hc
  · imodintro
    iframe Hg
    iright; iexact Hsv

/-- (I-S; codex-1 #92 7678098866) **The scan continuation at D1**: run at the actual current store, holding its
registry `Own` at the current floor `γc`, it turns the pinned scan's certificate `□ memberQF γr γs γf x` (any floor
the record names) into the three arms at `γc`, the store's resource returned. It is what a scan's `WPre` carries when the
store stays outside the WP, and `WPost` gives `Own` back. -/
def floorScanK (E : CoPset) (Own : IProp GF) (γr γs γc : GName) (m : w64) : IProp GF :=
  iprop(□ ∀ (γf : GName) (x : w64), □ memberQF γr γs γf x -∗ Own -∗
    |={E}=> Own ∗ (Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γc) (uint.nat x) ∨ snapSaved γs x ∨
      ⌜uint.nat x ≤ uint.nat m⌝))

/-- (I-S) **The scan continuation of the registry itself**, at any `m`; the third arm is not needed for a registered
floor (`SDK`'s own `0` arm covers the zero index), and is kept for the scan's torn form. -/
theorem floorReg_scanK (E : CoPset) (hE : ↑floorRetN ⊆ E) (γr γs γc : GName) (m : w64) :
    ⊢ floorScanK (GF := GF) E (floorReg γr γs γc) γr γs γc m := by
  iunfold floorScanK
  imodintro
  iintro %γf %x #Hq Hg
  imod memberQF_use E hE γr γs γc γf x $$ [Hg] with ⟨Hg, Ho⟩
  · iframe Hg Hq
  imodintro
  iframe Hg
  icases Ho with (Hs | Hv)
  · ileft; iexact Hs
  · iright; ileft; iexact Hv

/-- (I-S) **The continuation at a store holding the registry among other resources** (`Own ⊣⊢ floorReg ∗ Rest`, the
actual store's rows at D1). -/
theorem floorScanK_frame (E : CoPset) (hE : ↑floorRetN ⊆ E) (Own Rest : IProp GF) (γr γs γc : GName) (m : w64)
    (hOwn : Own ⊣⊢ floorReg γr γs γc ∗ Rest) :
    ⊢ floorScanK (GF := GF) E Own γr γs γc m := by
  iunfold floorScanK
  imodintro
  iintro %γf %x #Hq Ho
  ihave ⟨Hg, Hr⟩ := hOwn.1 $$ Ho
  imod memberQF_use E hE γr γs γc γf x $$ [Hg] with ⟨Hg, Hc⟩
  · iframe Hg Hq
  imodintro
  isplitl [Hg Hr]
  · iapply hOwn.2; iframe Hg Hr
  icases Hc with (Hs | Hv)
  · ileft; iexact Hs
  · iright; ileft; iexact Hv

/-- (I-S) **The two-crash check** (codex-1 #92 7677838146, 7677913210): open 1 registers `γ1` (a record certified
at `γ1` carries `floorMem γr γ1`); crash 1 retires `γ1` (the registry unchanged); open 2 registers `γ2`; crash 2,
before Start, retires `γ2` (unchanged again); open 3 registers `γ3`. The record's certificate at `γ1` is one at
`γ3`. -/
theorem floorReg_twoCrash (γr γs γ1 γ2 γ3 : GName) (x : w64) :
    floorReg (GF := GF) γr γs γ1 ∗ floorMem γr γ1 ∗ bkImage.srvSnapSd γs γ1 x ∗
      floorConv γs γ1 γ2 ∗ floorConv γs γ2 γ3 ⊢
      |={↑floorRetN}=> floorReg γr γs γ3 ∗
        Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γ3) (uint.nat x) := by
  iintro ⟨Hg, #Hm, Hx, #H12, #H23⟩
  imod floorReg_open ↑floorRetN γr γs γ1 γ2 $$ [Hg] with ⟨Hg, -⟩
  · iframe Hg H12
  imod floorReg_open ↑floorRetN γr γs γ2 γ3 $$ [Hg] with ⟨Hg, -⟩
  · iframe Hg H23
  iapply floorReg_use ↑floorRetN (fun _ h => h) γr γs γ3 γ1 x
  iframe Hg Hm Hx

/-! ### The registry's owner: the open store's invariant (WAL lead 48)

The registry's authority stays in one place from the open that moves it to its floor `γf` until the crash that
retires `γf`: the invariant `floorInvB`, beside the born store's (`dataStoreB`), in Perennial's form for state shared
with later generations (`inv N (P ∨ crashed ∗ Q)`, `Perennial/GooseLang/NotCrashed.lean`). A thread of the open's
generation reads it with the crash token (`inv_nc_acc`: the D1 scan, `floorInvB_scanK`); the crash takes it out
(`floorInvB_take`), leaving the crash side with a half of the store's abstract state `dataAbsU γd`, which the crash
law holds twice over (its own share and the store's representation's half), so only one crash law takes it. -/

/-- (I-S) **At the open**: the registry, moved to the open's floor, goes into the store's invariant. -/
theorem floorInvB_alloc (E : CoPset) (γr γs γd γf : GName) :
    floorReg (GF := GF) γr γs γf ⊢ |={E}=> floorInvB γr γs γd γf := by
  iintro Hg
  iunfold floorReg at Hg
  icases Hg with ⟨%S, Ha, %hc, #Hs⟩
  imod inv_alloc floorRegN E
    iprop(ghostMapAuth (GF := GF) γr 1 S ∨ (crashed ∗ ∃ d : DA, dataAbsU γd (1 : Qp).half d)) $$ [Ha] with #Hi
  · inext; ileft; iexact Ha
  imodintro
  iunfold floorInvB
  iexists S
  iframe Hi Hs
  ipureintro; exact hc

/-- Two halves of the store's abstract state and any more of it cannot coexist. -/
theorem dataAbsU_halves_excl (γd : GName) (q : Qp) (d0 d1 d : DA) :
    dataAbsU (GF := GF) γd (1 : Qp).half d0 ∗ dataAbsU γd (1 : Qp).half d1 ∗ dataAbsU γd q d ⊢ False := by
  iintro ⟨H0, H1, H2⟩
  iunfold dataAbsU at H0 H1 H2
  icombine H0 H1 gives %h01
  obtain ⟨-, he⟩ := h01
  subst he
  ihave H01 := (ghostVar_split_half γd 1 d0).2 $$ [H0 H1]
  · iframe H0 H1
  icombine H01 H2 gives %h
  exact absurd h.1 (by rw [Qp.le_iff, Qp.val_add, Qp.val_one]; have := q.2; grind)

/-- (I-S) **At the crash**: the crash law, holding its share `q` of the store's abstract state and the store's
representation's half (`dataRepB`'s), takes the registry out; the crash side keeps the representation's half. -/
theorem floorInvB_take (E : CoPset) (hE : ↑floorRegN ⊆ E) (γr γs γd γf : GName) (q : Qp) (d0 d : DA) :
    floorInvB (GF := GF) γr γs γd γf ∗ crashed ∗ dataAbsU γd (1 : Qp).half d0 ∗ dataAbsU γd q d ⊢
      |={E}=> floorReg γr γs γf ∗ dataAbsU γd q d := by
  iintro ⟨#Hinv, #Hcr, Hw, Hda⟩
  iunfold floorInvB at Hinv
  icases Hinv with ⟨%S, #Hi, %hc, #Hs⟩
  imod inv_acc hE $$ Hi with ⟨Hb, Hclose⟩
  icases Hb with (>Ha | Hb)
  · imod Hclose $$ [Hw] with -
    · inext; iright; iframe Hcr; iexists d0; iexact Hw
    imodintro
    iframe Hda
    iunfold floorReg
    iexists S
    iframe Ha Hs
    ipureintro; exact hc
  · icases later_sep.1 $$ Hb with ⟨-, Hb⟩
    icases Hb with ⟨%d1, >Hw1⟩
    iexfalso
    iapply dataAbsU_halves_excl γd q d0 d1 d
    iframe Hw Hw1 Hda

/-- (I-S; codex-1 #92 7678098866, the D1 conversion) **The scan's continuation at the open store**, with the crash
token: a record's certificate at any floor of the member is one at the store's current floor `γc`, or saved. -/
theorem floorInvB_scanK (E : CoPset) (hE : ↑floorRegN ⊆ E) (hE' : ↑floorRetN ⊆ E)
    (γr γs γd γc γf : GName) (x : w64) :
    floorInvB (GF := GF) γr γs γd γc ∗ □ memberQF γr γs γf x ⊢
      |NC={E}=> (Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γc) (uint.nat x) ∨ snapSaved γs x) := by
  iintro ⟨#Hinv, #Hq⟩
  iunfold memberQF at Hq
  icases Hq with (⟨#Hx, #Hm⟩ | #Hsv)
  · iunfold floorInvB at Hinv
    icases Hinv with ⟨%S, #Hi, %hc, #Hs⟩
    iapply ncfupd_bind
    isplitl []
    · iapply inv_nc_acc hE $$ Hi
    iintro ⟨>Ha, Hclose⟩
    iunfold floorMem at Hm
    ihave %ho := ghost_map_lookup $$ Ha Hm
    iapply ncfupd_of_fupd
    imod Hclose $$ [Ha] with -
    · inext; iexact Ha
    ihave ⟨-, #Hco⟩ := Hs $$ %γf %ho
    iunfold floorConv at Hco
    icases Hco with ⟨-, #Hco⟩
    imod fupd_mask_mono hE' $$ (Hco $$ %x Hx) with #Hc
    imodintro
    ileft; iexact Hc
  · iapply ncfupd_ret
    iright; iexact Hsv

end reg
end Skel
end etcd_dist
end EtcdGrove
end Perennial
