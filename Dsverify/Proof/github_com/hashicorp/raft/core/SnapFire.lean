/-
(hraft_robust, sw) **A crash in a snapshot `Close`'s window**: the snapshot store's crash lemma (`snapsCrash`)
gives back the close obligation `snapWin γ rc i m b` and an image whose latest is `newerSnap X.lat m b`.
`dead_snapfire` turns the dead crash state `X` and that obligation into the crash state at the new latest:
* the new latest's index is at least the old one's (both are committed snapshots, `latestOk`'s `CIdx`, and
  committed terms grow with the index: `newerSnap`'s order by term then index never lowers it);
* the snapshot goroutine's Close (`snapOwnW`): as its commit (`snapProof.own_commit`), its snapshot replaces the
  latest only with no install pending (`applLb x` against the pending install's `lastApplied` half), and, with
  a discard pending, at the discard's own index and term;
* an install's Close (`snapInstW`): the window's quarter of the main goroutine's view pins the dead state's
  (no term step, no discard pending), its `pend` half the pending-install record (none), its compaction quarter
  the frontier (`X.c ≤ a < x`); the install becomes the latest with its discard `dp` recorded (as
  `snapProof.install_commit`), the pending-install record left none (the next generation drops it anyway).
`raft_crash_snap` is `raft_crash` with the authorities `dead_snapfire` (and a surviving compaction,
`dead_compact`) need: the compaction frontier's half, the latest index's, the pending-install record's half.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.InstallBase

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft

open proto gprot

section snapfire
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

variable (γ : GNames) (rc : RCtx GF) (i : SID)

instance snapFire_dpRes_persistent (s : SState) (dp : Option DiscPend) :
    Persistent (dpRes (GF := GF) γ i s dp) := by
  unfold dpRes; rcases dp with _ | _ <;> infer_instance

/-- **The crash with the snapshot window's authorities** (see the file header). -/
theorem raft_crash_snap {E : CoPset} (hE : ↑durN ⊆ E) :
    crashed -∗ srvCrashTok rc -∗ srvDurInvRaw γ rc i -∗ £ 1 ={E}=∗
      ∃ X : SrvDur, srvDead γ rc i X ∗ rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat ∗
        monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗ monoNatAuthOwn rc.dur.lat 1 (latIdxD X.lat) ∗
        ghostVar rc.dur.pend (1 : Qp).half X.pend := by
  iintro #Hcr Htok #Hd Hlc
  unfold srvDurInvRaw
  imod (inv_acc hE) $$ Hd with ⟨Hb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with (⟨%X, Hb⟩ | ⟨-, Htok'⟩)
  · imod Hclose $$ [Htok] with -
    · inext; iright; iframe Htok; iexact Hcr
    imodintro
    iexists X
    iunfold durBody at Hb
    icases Hb with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, HL, HS, HSS, %Hp, %Hq, -, Hcomp, %Hr, %Hs5,
      Hlaa, Hlat, Hpend, Htp, Hdp, Him⟩
    iunfold imgDur at Him
    icases Him with ⟨%mi, Him, -⟩
    iunfold latLoAuth at Hlaa
    icases Hlaa with ⟨Hlaa, Hloa⟩
    unfold srvDead deadCore
    iframe
    ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2, Hq, Hr, Hs5⟩
  · unfold srvCrashTok
    icombine Htok Htok' gives %H
    exact absurd H.1 (Qp_one_add_not_le _)

/-- A latest's committed entry (persistent), keeping the latest's facts. -/
theorem latestOk_CIdx (m : SnapshotMeta) (b : List w8) :
    latestOk γ rc (some (m, b)) ⊢ latestOk γ rc (some (m, b)) ∗ ∃ e : Entry, CIdx γ (uint.nat m.Index') e ∗
      ⌜e.term = uint.nat m.Term' ∧ 1 ≤ uint.nat m.Index'⌝ := by
  simp only [latestOk]
  iintro ⟨⟨%e, #HC, %He⟩, HP, Hcf, %Hpp⟩
  isplitl [HP Hcf]
  · isplitl []; · iexists e; iframe HC; ipureintro; exact He
    isplitl [HP]; · iexact HP
    isplitl [Hcf]; · iexact Hcf
    ipureintro; exact Hpp
  iexists e; iframe HC; ipureintro; exact He

/-- How a closed snapshot `(m, b)` compares with a latest `lat`, from their committed entries' terms. -/
def snapMono (lat : SnapLatest) (m : SnapshotMeta) : Prop :=
  ∀ m0 b0, lat = some (m0, b0) →
    (uint.nat m.Index' ≤ uint.nat m0.Index' → uint.nat m.Term' ≤ uint.nat m0.Term') ∧
    (uint.nat m0.Index' ≤ uint.nat m.Index' → uint.nat m0.Term' ≤ uint.nat m.Term')

/-- Two committed snapshots (`latestOk`) compare by index as by term. -/
theorem latestOk_mono {E : CoPset} (hE : ↑gprotN ⊆ E) (lat : SnapLatest) (m : SnapshotMeta) (b : List w8) :
    Inv γ ∗ latestOk γ rc (some (m, b)) ∗ latestOk γ rc lat ⊢ |={E}=>
      latestOk γ rc (some (m, b)) ∗ latestOk γ rc lat ∗ ⌜snapMono lat m⌝ := by
  iintro ⟨#HI, Hn, Ho⟩
  rcases lat with _ | ⟨m0, b0⟩
  · iframe; imodintro; ipureintro; intro _ _ h; cases h
  · simp only [latestOk]
    icases Hn with ⟨⟨%e, #HC, %He⟩, HnP, HnC, %Hnp⟩
    icases Ho with ⟨⟨%e0, #HC0, %He0⟩, HoP, HoC, %Hop⟩
    imod snapProof.CIdx_term_mono_imp γ E hE _ _ e e0 $$ [$HI $HC $HC0] with %H1
    imod snapProof.CIdx_term_mono_imp γ E hE _ _ e0 e $$ [$HI $HC0 $HC] with %H2
    imodintro
    isplitl [HnP HnC]
    · isplitl []; · iexists e; iframe HC; ipureintro; exact He
      isplitl [HnP]; · iexact HnP
      isplitl [HnC]; · iexact HnC
      ipureintro; exact Hnp
    isplitl [HoP HoC]
    · isplitl []; · iexists e0; iframe HC0; ipureintro; exact He0
      isplitl [HoP]; · iexact HoP
      isplitl [HoC]; · iexact HoC
      ipureintro; exact Hop
    ipureintro
    intro m1 b1 h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := H1 h; omega
    · have := H2 h; omega

/-- `newerSnap` keeps the latest, or takes the closed snapshot at an index at least the latest's, of a term at
least its (the same at the same index). -/
theorem newerSnap_cases (lat : SnapLatest) (m : SnapshotMeta) (b : List w8) (h : snapMono lat m) :
    newerSnap lat m b = lat ∨ (newerSnap lat m b = some (m, b) ∧ latIdxD lat ≤ uint.nat m.Index' ∧
      ∀ m0 b0, lat = some (m0, b0) → uint.nat m0.Term' ≤ uint.nat m.Term' ∧
        (uint.nat m0.Index' = uint.nat m.Index' → uint.nat m0.Term' = uint.nat m.Term')) := by
  rcases lat with _ | ⟨m0, b0⟩
  · right; exact ⟨rfl, by simp [latIdxD], fun _ _ h => by cases h⟩
  · obtain ⟨h1, h2⟩ := h m0 b0 rfl
    by_cases hc : uint.nat m0.Term' < uint.nat m.Term' ∨
        (uint.nat m0.Term' = uint.nat m.Term' ∧ uint.nat m0.Index' ≤ uint.nat m.Index')
    · simp only [newerSnap]; rw [if_pos hc]
      right
      have hi : uint.nat m0.Index' ≤ uint.nat m.Index' := by
        rcases Nat.lt_or_ge (uint.nat m.Index') (uint.nat m0.Index') with hl | hl
        · have := h1 (by omega); omega
        · exact hl
      refine ⟨rfl, by simp only [latIdxD]; exact hi, fun m1 b1 he => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨by omega, fun he => ?_⟩
      have := h1 (by omega); have := h2 (by omega); omega
    · simp only [newerSnap]; rw [if_neg hc]; left; rfl

/-- (hraft_robust, sw) **Firing a surviving snapshot `Close`** (see the file header): the dead crash state `X`
with the authorities of `raft_crash_snap` and the close obligation of a `Close` whose new file survived give
the crash state `X'` at the new latest `newerSnap X.lat m b`, with the authorities back at `X'` (for a
surviving compaction, `dead_compact`, fired after). The snapshot goroutine's Close leaves the main goroutine's
views as they were (`srvDead`, for its surviving write's `dead_fire`); an install's records its discard (the
views are then not the dead generation's, `deadCore`), and gives back the pending-write record's half the
install lent (none: no write of the main goroutine survives with it but a no-op `SetUint64`, `stWin`'s third
disjunct, or the vote's `LastVoteCand`, `stWin`'s second) and `durBody`'s stable-store view half (for that no-op
window's `stVq`, tied to `X'.D`), its state view half (at the install's view, no discard pending: for
`dead_voteCandV`) and the `lo` authority (for a surviving compaction, `dead_compact_lo`). -/
theorem dead_snapfire {E : CoPset} (hE : ↑gprotN ⊆ E) (X : SrvDur) (m : SnapshotMeta) (b : List w8)
    (hb : b.length < 2 ^ 63) :
    Inv γ ∗ srvDead γ rc i X ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗
      monoNatAuthOwn rc.dur.lat 1 (latIdxD X.lat) ∗ ghostVar rc.dur.pend (1 : Qp).half X.pend ∗
      snapWin γ rc i m b ⊢ |={E}=> ∃ X' : SrvDur,
      ((srvDead γ rc i X' ∗ ⌜X'.dp = X.dp⌝) ∨
        (deadCore γ rc i X' ∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
          ghostVar rc.dur.st (1 : Qp).half (X'.D, X'.A.staged) ∗
          ghostVar rc.dur.sv (1 : Qp).half (X'.s, X'.tp, (none : Option DiscPend)) ∗
          monoNatAuthOwn rc.dur.lo 1 X'.lo)) ∗
      monoNatAuthOwn rc.dur.comp (1 : Qp).half X'.c ∗ monoNatAuthOwn rc.dur.lat 1 (latIdxD X'.lat) ∗
      ghostVar rc.dur.pend (1 : Qp).half X'.pend ∗
      ⌜X'.lat = newerSnap X.lat m b ∧ X'.s = X.s ∧ X'.A = X.A ∧ X'.D = X.D ∧ X'.tp = X.tp ∧
        X'.lo = X.lo ∧ X'.c = X.c ∧ X'.pend = X.pend⌝ := by
  iintro ⟨#HI, Hd, Hcomp, Hlat, Hpd, Hw⟩
  unfold srvDead
  icases Hd with ⟨Hc, Hsv, Hst, Hloa⟩
  iunfold snapWin at Hw
  ihave ⟨Hnew, Hbr⟩ := Hw $$ %hb
  iunfold deadCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hld, Htp, Hdp, Him⟩
  unfold latestDur
  icases Hld with ⟨Hlok, Hcase⟩
  imod latestOk_mono γ rc hE X.lat m b $$ [$HI $Hnew $Hlok] with ⟨Hnew, Hlok, %Hmono⟩
  obtain ⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  ihave ⟨⟨%en, #HCn, %Hen⟩, Hnew⟩ : (∃ e : Entry, CIdx γ (uint.nat m.Index') e ∗
      ⌜e.term = uint.nat m.Term' ∧ 1 ≤ uint.nat m.Index'⌝) ∗ latestOk γ rc (some (m, b)) $$ [Hnew]
  · simp only [latestOk]
    icases Hnew with ⟨⟨%e, #HC, %He⟩, HP, Hcf, %Hpp⟩
    isplitl []; · iexists e; iframe HC; ipureintro; exact He
    isplitl []; · iexists e; iframe HC; ipureintro; exact He
    isplitl [HP]; · iexact HP
    isplitl [Hcf]; · iexact Hcf
    ipureintro; exact Hpp
  rcases newerSnap_cases X.lat m b Hmono with hkeep | ⟨hnew, hidx, hterm⟩
  · -- the latest is kept: the dead state as it was
    iexists X
    rw [hkeep]
    iframe Hcomp Hlat Hpd
    isplitl [Ho Hdv Hlc Htc Hcc Hlok Hcase Htp Hdp Hsv Hst Hloa Him]
    · ileft
      unfold deadCore latestDur
      iframe
      ipureintro; exact ⟨⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩, rfl⟩
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- the closed snapshot becomes the latest
  imod mono_nat_own_update (latIdxD (some (m, b))) (by simp only [latIdxD]; exact hidx) $$ Hlat
    with ⟨Hlat, -⟩
  unfold snapOwnW snapInstW
  icases Hbr with (⟨#Hdl, #Hal, -⟩ | ⟨%s, %a, %c, %dp, Hq, Happ, Hcq, Hpn, Hpw, #Hfol, #Hdpr, %Hw⟩)
  · -- the snapshot goroutine's Close: no install pending
    rcases hpe : X.pend with _ | ⟨s0, st0, id0⟩
    rotate_left
    · try rw [hpe]
      icases Hcase with ⟨%m1, %b1, %a1, %Hm1, -, Ha1⟩
      obtain ⟨hl1, -, hi1, -, ha1⟩ := Hm1
      ihave %Hxa := snapProof.applLb_le rc _ _ _ $$ Ha1 Hal
      rw [hl1] at hidx; simp only [latIdxD] at hidx
      exfalso; omega
    try rw [hpe]
    -- the latest's case, at the new latest (a pending discard's snapshot at the closed one's index and term)
    ihave ⟨Hcase', %Hdx⟩ : iprop(⌜(some (m, b) : SnapLatest) = none⌝ ∨ ∃ (m' : SnapshotMeta) (b' : List w8),
        ⌜(some (m, b) : SnapLatest) = some (m', b')⌝ ∗
        (durLb γ i (uint.nat m'.Index') ∗ ⌜X.dp = none⌝ ∨
          snapFollow γ i (uint.nat m'.Index') (uint.nat m'.Term') ∗
          ⌜∃ ℓ, X.dp = some ⟨uint.nat m'.Index', uint.nat m'.Term', ℓ⟩⌝ ∗
          ∃ a : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ uint.nat m'.Index'⌝)) ∗
        ⌜∀ d, X.dp = some d → d.x = uint.nat m.Index' ∧ d.st = uint.nat m.Term'⌝ $$ [Hcase]
    · icases Hcase with (%Hn | ⟨%m0, %b0, %Hl0, Hcs⟩)
      · have hdn : X.dp = none := by
          cases hd : X.dp with
          | none => rfl
          | some d => obtain ⟨_, _, h, _⟩ := hq5b d hd; rw [Hn] at h; cases h
        isplitl []
        · iright; iexists m, b; isplitl []; · ipureintro; rfl
          ileft; iframe Hdl; ipureintro; exact hdn
        ipureintro; intro d hd; rw [hdn] at hd; cases hd
      · icases Hcs with (⟨-, %Hdn⟩ | ⟨#Hf0, %Hdp0, %a0, Ha0, %Ha0⟩)
        · isplitl []
          · iright; iexists m, b; isplitl []; · ipureintro; rfl
            ileft; iframe Hdl; ipureintro; exact Hdn
          ipureintro; intro d hd; rw [Hdn] at hd; cases hd
        · ihave %Hxa := snapProof.applLb_le rc _ _ _ $$ Ha0 Hal
          have hidx' := hidx
          rw [Hl0] at hidx'; simp only [latIdxD] at hidx'
          have hxe : uint.nat m0.Index' = uint.nat m.Index' := by omega
          have hte := (hterm m0 b0 Hl0).2 hxe
          isplitl [Ha0]
          · iright; iexists m, b; isplitl []; · ipureintro; rfl
            iright
            rw [← hxe, ← hte]
            iframe Hf0
            isplitl []; · ipureintro; exact Hdp0
            iexists a0; iframe Ha0; ipureintro; exact Ha0
          ipureintro; intro d hd
          obtain ⟨ℓ, h⟩ := Hdp0
          rw [h] at hd; cases hd; exact ⟨hxe, hte⟩
    iexists { X with lat := some (m, b) }
    rw [hnew]
    iframe Hcomp Hlat
    isplitl [Ho Hdv Hlc Htc Hcc Hnew Hcase' Htp Hdp Hsv Hst Hloa Him]
    · ileft
      unfold deadCore latestDur
      dsimp only
      try rw [hpe]
      iframe
      ipureintro
      refine ⟨⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, (fun _ _ _ h => by cases h), ?_⟩, hcd, hq5a, fun d hd => ?_⟩⟩, rfl⟩
      · simp only [latIdxD]; omega
      · obtain ⟨h1, h2⟩ := Hdx d hd
        exact ⟨m, b, rfl, h1.symm, h2.symm⟩
    isplitl [Hpd]; · dsimp only; try rw [hpe]; iexact Hpd
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpe⟩
  · -- an install's Close: the dead state's views are the install's
    unfold srvVPq
    icombine Hsv Hq gives %Hsa0
    have Hsa := Hsa0.2
    simp only [Prod.mk.injEq] at Hsa
    obtain ⟨hs0, htp0, hdp0⟩ := Hsa
    ihave %Hca := monoNatAuthOwn_agree _ _ _ _ _ $$ Hcomp Hcq
    obtain ⟨-, hca⟩ := Hca
    ihave %Hpa := ghostVar_agree _ _ _ _ _ $$ Hpd Hpn
    obtain ⟨hax, hca', hdpc⟩ := Hw
    ihave Hcase' : iprop(|={E}=> (⌜(some (m, b) : SnapLatest) = none⌝ ∨ ∃ (m' : SnapshotMeta) (b' : List w8),
        ⌜(some (m, b) : SnapLatest) = some (m', b')⌝ ∗
        (durLb γ i (uint.nat m'.Index') ∗ ⌜dp = none⌝ ∨
          snapFollow γ i (uint.nat m'.Index') (uint.nat m'.Term') ∗
          ⌜∃ ℓ, dp = some ⟨uint.nat m'.Index', uint.nat m'.Term', ℓ⟩⌝ ∗
          ∃ a : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ uint.nat m'.Index'⌝)) ∗
        srvOwn γ i X.s) $$ [Ho Happ]
    · rcases hdpc with ⟨hdn, -, hxd⟩ | ⟨ℓ, hds, -, -⟩
      · imod srvOwn_durLb γ E hE i X.s $$ [$HI $Ho] with ⟨Ho, #Hdd⟩
        iframe Ho
        iright; iexists m, b; isplitl []; · ipureintro; rfl
        ileft
        isplitl []
        · iapply durLb_mono γ i _ _ (by rw [hs0]; exact hxd) $$ Hdd
        ipureintro; exact hdn
      · imodintro
        iframe Ho
        iright; iexists m, b; isplitl []; · ipureintro; rfl
        iright; iframe Hfol
        isplitl []; · ipureintro; exact ⟨ℓ, hds⟩
        iexists a; iframe Happ; ipureintro; omega
    imod Hcase' with ⟨Hcase', Ho⟩
    iexists { X with lat := some (m, b), dp := dp }
    rw [hnew]
    iframe Hcomp Hlat Hpd
    ihave Hsv : ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, (none : Option DiscPend)) $$ [Hsv]
    · rw [← hdp0]; iexact Hsv
    isplitl [Ho Hdv Hlc Htc Hcc Hnew Hcase' Htp Hpw Hst Hsv Hloa Him]
    · iright
      iframe Hpw Hst Hsv Hloa
      unfold deadCore latestDur
      dsimp only
      rw [Hpa]
      iframe
      isplitl []
      · ipureintro
        have hcl : X.c ≤ a := by omega
        refine ⟨hlo, hlc, hvm, htd, hci, ⟨⟨fun d hd => ?_, (fun _ _ _ h => by cases h), ?_⟩,
          fun d hd => ?_, Or.inl htp0, fun d hd => ?_⟩⟩
        · rcases hdpc with ⟨hdn, -⟩ | ⟨ℓ, hds, -⟩
          · rw [hdn] at hd; cases hd
          · rw [hds] at hd; cases hd; dsimp only; omega
        · simp only [latIdxD]; omega
        · rcases hdpc with ⟨hdn, -⟩ | ⟨ℓ, hds, -⟩
          · rw [hdn] at hd; cases hd
          · rw [hds] at hd; cases hd; dsimp only; omega
        · rcases hdpc with ⟨hdn, -⟩ | ⟨ℓ, hds, -⟩
          · rw [hdn] at hd; cases hd
          · rw [hds] at hd; cases hd; exact ⟨m, b, rfl, rfl, rfl⟩
      rw [hs0]; iexact Hdpr
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ## The install's side of its close obligation -/

/-- (hraft_robust, sw) **Lending an install's close obligation** (`snapInstW`): a quarter of the main
goroutine's view and of the compaction frontier's authority, its `lastApplied` half, its pending-install
record's half and half of its pending-write record go in the window; it keeps the other quarters (the commit's
`Qx`, `snapInst_commit`) and the other half of the pending-write record. -/
theorem snapInst_lend (m : SnapshotMeta) (s : SState) (a c : Nat) (dp : Option DiscPend)
    (h : a < uint.nat m.Index' ∧ c ≤ a ∧
      ((dp = none ∧ prevMatch s.log (uint.nat m.Index') (uint.nat m.Term') ∧ uint.nat m.Index' ≤ s.dur.1) ∨
        (∃ ℓ, dp = some ⟨uint.nat m.Index', uint.nat m.Term', ℓ⟩ ∧ ℓ ≠ i ∧
          ¬ prevMatch s.log (uint.nat m.Index') (uint.nat m.Term')))) :
    srvV rc s ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
      monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
      ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
      snapFollow γ i (uint.nat m.Index') (uint.nat m.Term') ∗ dpRes γ i s dp ⊢
      snapInstW γ rc i m ∗ (srvVPq rc s none none ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half.half c) ∗
        ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) := by
  iintro ⟨Hv, Hc, Hpw, Ha, Hpn, #Hf, #Hd⟩
  unfold srvV
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).1 $$ Hv
  ihave ⟨Hpw1, Hpw2⟩ := (ghostVar_split_half rc.dur.pw 1 (none : Option Pend)).1 $$ Hpw
  ihave ⟨Hc1, Hc2⟩ := ((monoNatAuthOwn_fractional (GF := GF) rc.dur.comp c).fractional
    (1 : Qp).half.half (1 : Qp).half.half).1 $$ [Hc]
  · rw [Qp.half_add_half]; iexact Hc
  unfold snapInstW srvVPq
  isplitl [Hv1 Hc1 Ha Hpn Hpw1]
  · iexists s, a, c, dp
    iframe
    iframe #
    ipureintro; exact h
  iframe

/-- (hraft_robust, sw) **The install's commit** (its sink's `Close`), from its close obligation (`snapWin`,
`Qc`) and the quarters it kept (`Qx`): the snapshot goroutine's obligation is excluded (its `compLb x` is above
the kept frontier `c < x`); the window's witnesses are the install's (its view's and frontier's quarters
agree, the discard's leader by `leaderIs_agree`), and `snapProof.install_commit` runs with them; the
pending-write record's half comes back with its result. -/
theorem snapInst_commit (s : SState) (x st c : Nat) (id : GoString) (ver idx term cfgIdx : w64)
    (cfg : Configuration) (b : List w8) (dp : Option DiscPend) (hb : b.length < 2 ^ 63)
    (hs : uint.nat idx = x) (ht : uint.nat term = st) (hcx : c < x)
    (hdp : (dp = none ∧ prevMatch s.log x st ∧ x ≤ s.dur.1) ∨
      (∃ ℓ, dp = some ⟨x, st, ℓ⟩ ∧ ℓ ≠ i ∧ ¬ prevMatch s.log x st)) :
    Inv γ ∗ srvDurInv γ rc i ∗ snapWin γ rc i (sinkMeta ver idx term cfgIdx cfg id b) b ∗
      srvVPq rc s none none ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half.half c ∗ dpRes γ i s dp ⊢
    |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ old, rc.ownSS old ∗
      (rc.ownSS (newerSnap old (sinkMeta ver idx term cfgIdx cfg id b) b) ={∅, ⊤ \ ↑storeN}=∗
        srvVP rc s none dp ∗ ghostVar rc.dur.pend (1 : Qp).half (some (x, st, id)) ∗
        monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ latLb rc x ∗
        ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend)) := by
  iintro ⟨#HI, #Hd, Hw, Hq, Hc, #Hdp⟩
  iunfold snapWin at Hw
  ihave ⟨Hlok, Hbr⟩ := Hw $$ %hb
  unfold snapOwnW snapInstW
  icases Hbr with (⟨-, -, #Hcl⟩ | ⟨%s', %a', %c', %dp', Hq', Ha', Hc', Hpn, Hpw, #Hf, #Hdp', %Hw⟩)
  · ihave %Hle := snapProof.compLb_le rc _ c _ $$ Hc Hcl
    simp only [sinkMeta] at Hle
    exfalso; omega
  unfold srvVPq
  ihave %Hsa := ghostVar_agree _ _ _ _ _ $$ Hq' Hq
  simp only [Prod.mk.injEq] at Hsa
  obtain ⟨hss, -, -⟩ := Hsa
  subst s'
  ihave %Hca := monoNatAuthOwn_agree _ _ _ _ _ $$ Hc' Hc
  obtain ⟨-, hcc⟩ := Hca
  subst c'
  simp only [sinkMeta] at Hw
  rw [hs, ht] at Hw
  obtain ⟨hax, hca, hdp'⟩ := Hw
  -- the window's discard is the install's
  ihave %Hdeq : ⌜dp' = dp⌝ $$ []
  · rcases hdp with ⟨h1, h2, -⟩ | ⟨ℓ, h1, -, h2⟩ <;> rcases hdp' with ⟨h1', h2', -⟩ | ⟨ℓ', h1', -, h2'⟩
    · ipureintro; rw [h1, h1']
    · exact absurd h2 h2'
    · exact absurd h2' h2
    · subst h1 h1'
      unfold dpRes
      icases Hdp with ⟨-, #Hl, -⟩
      icases Hdp' with ⟨-, #Hl', -⟩
      ihave %He := leaderIs_agree γ _ ℓ' ℓ $$ [$Hl' $Hl]
      ipureintro; rw [He]
  subst dp'
  ihave Hv := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).2 $$ [Hq' Hq]
  · iframe
  ihave Hcm := ((monoNatAuthOwn_fractional (GF := GF) rc.dur.comp c).fractional
    (1 : Qp).half.half (1 : Qp).half.half).2 $$ [Hc' Hc]
  · iframe
  rw [Qp.half_add_half] at *
  ihave ⟨Hlok, %e, #HC, %He⟩ := latestOk_CIdx γ rc _ b $$ Hlok
  simp only [sinkMeta] at He
  rw [hs, ht] at He
  ihave #HC' : CIdx γ x e $$ []
  · rw [← hs]; simp only [sinkMeta]; iexact HC
  ihave #Hf' : snapFollow γ i x st $$ []
  · rw [← hs, ← ht]; simp only [sinkMeta]; iexact Hf
  ihave Hv : srvV rc s $$ [Hv]
  · unfold srvV; iexact Hv
  iintro Hnc
  ihave H := snapProof.install_commit γ rc i s x st a' c id ver idx term cfgIdx cfg b e dp hs ht hax hca He.2 He.1
    hdp' $$ [$HI $Hd $HC' $Hf' $Hlok $Hv $Hpn $Ha' $Hcm $Hdp]
  imod H $$ Hnc with ⟨Hnc, H⟩
  imodintro
  iframe Hnc
  inext
  icases H with ⟨%old, Hown, Hcl⟩
  iexists old
  iframe Hown
  iintro Hown
  imod Hcl $$ Hown with ⟨HR1, HR2, HR3, HR4⟩
  imodintro
  iframe

end snapfire

end github_com.hashicorp.raft

end Perennial
