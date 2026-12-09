/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; walarm, 2026-12-09).** `wal.Create`'s store step: the WAL store's fresh arm
(`walFreshK`) serves `wal.Create.specSrv`'s two client updates, the pieces staying in the store and lent around `Create`
(H7's ruling, 2026-12-09, with P-C6 point 1: the area's crash token stays in the fresh arm until `Create`'s end):

- `walBootFC`: a first start's store, at the **checked** phase (`walRWF … .none (some (i, true, ic))`): the WAL directory
  at an incarnation `i` with no WAL or `Exist`'s `false` view (`wal.ExistFalseOk`). Code's quarter of `γk` is its
  `ExistFalseOk` evidence (option (2), H7's ruling: code cannot name the store's view, so the evidence is a pin).
- `walStoreF_rename`: from the checked phase, the rename's update `walCreateX` (served from the store at the `os` step),
  committing the **renamed** phase (`walRWF … (.made md [] 0) (some (i, false, (id, cid)))`, the fresh WAL `walDurFresh`
  at `i` in the store) and the client's payload update `Q .none ==∗ Q (.made md [] 0)`.
- `walStoreF_createEnd`: from the renamed phase, the end update's `AU` (lent the fresh WAL's disk fragment, given the
  opened WAL's history `walHistH h [] true` at the commit), which moves the store from the fresh arm to the open arm at
  `h` with its history lent (`walLentAt h md 0`), shoots the one-shot at `h` with code's half and the store's, lends the
  area's crash token to the run's `srvWalKeep h`, and hands out B3's lent history (`walCreatedF`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateU

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section create
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem walRWF_some (γw γk γhw : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) :
    walRWF (GF := GF) γw γk γhw w (some (i, b, ic)) ⊣⊢
      ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ⌜∃ k : WalFresh, w.fresh? = some k⌝ ∗
        ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), b, ic) := by
  unfold walRWF; exact .rfl

theorem walFreshPin_true (a : WalA GF) (i : Nat) (ic : w64 × w64) (w : WalAbs) :
    walFreshPin a i true ic w ⊣⊢
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗
        ⌜walCheckedW w o ∧ wal.ExistFalseOk o ∧ ∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i))) := by
  unfold walFreshPin; exact .rfl

theorem walFreshPin_false (a : WalA GF) (i : Nat) (ic : w64 × w64) (w : WalAbs) :
    walFreshPin a i false ic w ⊣⊢
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(⌜w = .made (walMetaEnc ic.1 ic.2) [] 0⌝ ∗
        WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc ic.1 ic.2)) ∗ WalFs.walCleanI a.dir i)) := by
  unfold walFreshPin; exact .rfl

theorem walClosedK_none (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) :
    walClosedK a iw Hs dr ic .none ⊢ False := by
  simp only [walClosedK]; exact .rfl

theorem walClosedK_nil (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (md : WalMeta) (m : Nat) :
    walClosedK a iw Hs dr ic (.made md [] m) ⊢ False := by
  simp only [walClosedK]; exact .rfl

/-- The closed arm is not at a fresh phase. -/
theorem walClosedK_fresh (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs)
    (k : WalFresh) (hk : w.fresh? = some k) :
    walClosedK a iw Hs dr ic w ⊢ False := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · exact walClosedK_none a iw Hs dr ic
  · exact walClosedK_nil a iw Hs dr ic md m
  · cases m with
    | succ n => simp [WalAbs.fresh?] at hk
    | zero =>
      simp only [walClosedK]
      iintro ⟨%d, %σ, -, -, -, -, %hp⟩
      exfalso
      obtain ⟨-, -, -, -, hm, hH⟩ := hp
      have h0 : Hs = [] := List.eq_nil_of_length_eq_zero hm.symm
      subst h0
      have hl := congrArg List.length hH
      cases dr <;> simp [walRestartHist, walNeedsDrop, walNeedsDropFrom] at hl

/-- **A first start's store at the checked phase** (any mask): the WAL directory's fragment at an incarnation `i` with no
WAL or `Exist`'s `false` view (nothing saved, clean if any; a first start's `walAbsent` is `o = none`), the area's crash
token and the store's payload at `none` give the store in its fresh arm, pinned at `(i, true, ic)` (`ic` any), and
code's witness `walRWF … .none (some (i, true, ic))`. -/
theorem walBootFC (a : WalA GF) (Q : WalAbs → IProp GF) (tok : IProp GF) (E : CoPset) (i : Nat) (o : Option WalDur)
    (ic : w64 × w64) (ho : wal.ExistFalseOk o ∧ ∀ d, o = some d → walNoSaveD d) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walDirIsI a.dir i o ∗ (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i))) ∗
      WalFs.walCrashTok (W := a.W) ∗ Q .none ⊢ |={E}=> ∃ (γw γk γhw : GName),
      walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ Q w)) tok ∗
      walRWF γw γk γhw .none (some (i, true, ic)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨⟨Hd, Hcl⟩, Ht, HQ⟩
  imod ghostVar_alloc (GF := GF) WalAbs.none with ⟨%γw, Hw⟩
  imod ghostVar_alloc (GF := GF) ((i, [], true, ic) : Nat × WalHist × Bool × (w64 × w64)) with ⟨%γk, Hk⟩
  imod walHdl_alloc (GF := GF) with ⟨%γhw, Hp1, Hp2⟩
  icases (ghostVar_split_half γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
  icases (ghostVar_split_half γk 1 _).1 $$ Hk with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod inv_alloc walStoreN E iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗
      iprop(walRepR a γk γhw w ∗ Q w)) ∨ crashed ∗ tok) $$ [Hw1 Hk2 Hk4 Hd Hcl Hp1 HQ Ht] with Hinv
  · inext; ileft; iexists WalAbs.none
    iframe Hw1 HQ
    unfold walRepR
    iright; iright
    unfold walFreshK
    iexists WalFresh.none
    iframe Hp1 Ht
    isplitr
    · ipureintro; rfl
    iright; ileft
    iexists i, true, ic
    iframe Hk2 Hk4
    iapply (walFreshPin_true a i ic .none).2
    iexists o
    iframe Hd Hcl
    ipureintro; exact ⟨Or.inl rfl, ho⟩
  imodintro
  iexists γw, γk, γhw
  unfold walStore
  iframe Hinv
  iapply (walRWF_some γw γk γhw .none i true ic).2
  iframe Hw2 Hp2 Hkc
  ipureintro; exact ⟨.none, rfl⟩

/-- **`wal.Create`'s rename, served from the store** (`walCreateX`, the `osAUncX` `wal.Create.specSrv` takes): from code's
checked witness and the client's payload update, the rename commits the renamed phase: the store's fresh arm at the
fresh WAL `walDurFresh md` at the store's incarnation `i'` (`walFreshPin … false`), the abstract state at
`made md [] 0`, the payload updated, and code's witness renamed at `i'` (`Q1 i'`). An abort leaves everything as it
was. -/
theorem walStoreF_rename (a : WalA GF) (Q : WalAbs → IProp GF) [hQt : ∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw : GName) {w0 : WalAbs} (i : Nat) (ic : w64 × w64) (id cid : w64) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    (⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ Q w)) tok -∗
      walRWF γw γk γhw w0 (some (i, true, ic)) -∗
      (Q w0 ==∗ Q (.made (walMetaEnc id cid) [] 0)) -∗
      walCreateX a.dir (walMetaEnc id cid) wal.ExistFalseOk
        (fun i' => walRWF γw γk γhw (.made (walMetaEnc id cid) [] 0) (some (i', false, (id, cid)))))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hinv Hw Hu
  ihave HP : iprop(walRWF γw γk γhw w0 (some (i, true, ic)) ∗
      (Q w0 ==∗ Q (.made (walMetaEnc id cid) [] 0))) $$ [Hw Hu]
  · iframe Hw Hu
  unfold walCreateX
  iapply osAUncX_coiter (L := hG.goose_localGS) _ _ _
    iprop(walRWF γw γk γhw w0 (some (i, true, ic)) ∗ (Q w0 ==∗ Q (.made (walMetaEnc id cid) [] 0)))
    WalFs.walAuMask $$ [] HP
  iintro !> ⟨Hw, Hu⟩
  unfold osAUncXPre
  iintro Hnc
  unfold walStore
  imod inv_acc walStoreN_sub_walAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HQ⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases (walRWF_some γw γk γhw w0 i true ic).1 $$ Hw with ⟨Hg, Hp, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w0 k0 hk0 $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk1, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hpin⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk1 with %he
    simp [walUnpinV] at he
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
  cases he
  icases (walFreshPin_true a i ic w0).1 $$ Hpin with ⟨%o, Hd, %ho, Hcl⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  iexists (i, o)
  iframe Hnc
  isplitl [Hd]
  · isplitl [Hd]
    · iexact Hd
    · ipureintro; exact ho.2.1
  isplit
  · -- abort: everything as it was
    iintro ⟨Hd, -⟩
    imod Hmc with -
    imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hd Hcl] with -
    · inext; ileft; iexists w0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; iright
      unfold walFreshK
      iexists k
      iframe Hp' Ht
      isplitr
      · ipureintro; exact hk
      iright; ileft
      iexists i, true, ic
      iframe Hk2 Hk4
      iapply (walFreshPin_true a i ic w0).2
      iexists o
      isplitl [Hd]
      · iexact Hd
      isplitr
      · ipureintro; exact ho
      iexact Hcl
    imodintro
    simp only []
    iframe Hu
    iapply (walRWF_some γw γk γhw w0 i true ic).2
    iframe Hg Hp Hk
    ipureintro; exact ⟨k0, hk0⟩
  · -- commit: the renamed phase
    iintro %u ⟨Hd, #Hcl2⟩
    imod Hu $$ HQ with HQ
    imod ghostVar_update_halves (WalAbs.made (walMetaEnc id cid) [] 0) γw _ _ $$ Hg Hw' with ⟨Hg, Hw'⟩
    ihave Hk24 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
    · isplitl [Hk4]
      · iexact Hk4
      · iexact Hk
    imod ghostVar_update_halves ((i, ([] : WalHist), false, (id, cid)) : Nat × WalHist × Bool × (w64 × w64))
      γk _ _ $$ Hk2 Hk24 with ⟨Hk2, Hk24⟩
    icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk24 with ⟨Hk4, Hk⟩
    imod Hmc with -
    imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hd Hcl2] with -
    · inext; ileft; iexists WalAbs.made (walMetaEnc id cid) [] 0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; iright
      unfold walFreshK
      iexists WalFresh.unsaved (walMetaEnc id cid)
      iframe Hp' Ht
      isplitr
      · ipureintro; rfl
      iright; ileft
      iexists i, false, (id, cid)
      iframe Hk2 Hk4
      iapply (walFreshPin_false a i (id, cid) _).2
      isplitr
      · ipureintro; rfl
      isplitl [Hd]
      · iexact Hd
      iexact Hcl2
    imodintro
    iapply (walRWF_some γw γk γhw _ i false (id, cid)).2
    iframe Hg Hp Hk
    ipureintro; exact ⟨WalFresh.unsaved (walMetaEnc id cid), rfl⟩

/-- **What `Create`'s end gives code** (B3's lent history, compSrvCrash.law arm (ii)-open, with `Create`'s history): the
one-shot shot at `h`, code's half of the abstract state at `made md [] 0`, the run's WAL keep (the area's crash token
lent by the store), and the opened WAL's history, synced from `0`, at the empty history. -/
def walCreatedF (γw γhw : GName) (h : WalH GF) (md : WalMeta) : IProp GF :=
  iprop(walHdlS γhw h ∗ ghostVar γw (1 : Qp).half (WalAbs.made md [] 0) ∗ srvWalKeep h ∗
    ∃ (Hs : WalHist) (m0 : Nat), walHistH h Hs true ∗
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m0) ∗
      ⌜walOkFrom m0 Hs⌝)

theorem walOkFrom_nil : walOkFrom 0 [] := by
  intro j _ hj
  have : j = 0 := Nat.le_zero.mp hj
  subst this
  exact ⟨by simp [walRead_nil],
    show walCommitLe [] by rw [walCommitLe_eq_at]; exact (histReads_fresh _ (Nat.le_refl _)).2,
    walCommitMono_nil, walIdxLe_nil _⟩

/-- **`wal.Create`'s end, served from the store** (the end update's `AU` of `wal.Create.specSrv` at code's `i` and `h`,
with `Q2 h := walCreatedF γw γhw h md`): from code's renamed witness, the store's fresh arm lends the fresh WAL's disk
fragment; at the commit, given the opened WAL's history `walHistH h [] true`, the store moves to the open arm at `h`
with the history lent (`walLentAt h md 0`), the one-shot is shot at `h` (code's half and the store's), the store's crash
token goes to `srvWalKeep h`, and code gets `walCreatedF`. An abort leaves everything as it was. -/
theorem walStoreF_createEnd (a : WalA GF) (Q : WalAbs → IProp GF) [hQt : ∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw : GName) (id cid : w64) (i : Nat) (h : WalH GF)
    (hh : h.toWalA = a ∧ h.γ.inc = i ∧ h.md = walMetaEnc id cid) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    (⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ Q w)) tok -∗
      walAreaInv a -∗
      walRWF γw γk γhw (.made (walMetaEnc id cid) [] 0) (some (i, false, (id, cid))) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ WalFs.walAuMask, ∅
        <{ walHistH h [] true,
          COMM (notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walCreatedF γw γhw h (walMetaEnc id cid)) }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨ha, hinc, hmd⟩ := hh
  iintro #Hinv #Hai Hw Hnc
  icases (walRWF_some γw γk γhw _ i false (id, cid)).1 $$ Hw with ⟨Hg, Hp, %hfr, Hk⟩
  iauintro
  unfold atomic_acc
  unfold walStore
  imod inv_acc walStoreN_sub_walAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HQ⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h', #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_nil $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk1, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hpin⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk1 with %he
    simp [walUnpinV] at he
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
  cases he
  icases (walFreshPin_false a i (id, cid) _).1 $$ Hpin with ⟨-, Hd, #Hcl⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  isplitl [Hd]
  · iexact Hd
  isplit
  · -- abort: everything as it was
    iintro Hd
    imod Hmc with -
    imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hd Hcl] with -
    · inext; ileft; iexists WalAbs.made (walMetaEnc id cid) [] 0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; iright
      unfold walFreshK
      iexists k
      iframe Hp' Ht
      isplitr
      · ipureintro; exact hk
      iright; ileft
      iexists i, false, (id, cid)
      iframe Hk2 Hk4
      iapply (walFreshPin_false a i (id, cid) _).2
      isplitr
      · ipureintro; rfl
      isplitl [Hd]
      · iexact Hd
      iexact Hcl
    imodintro
    iframe Hg Hp Hk Hnc
  · -- commit: the open arm at `h`, the history lent
    iintro HH
    icases walHistH_synced0 h [] true $$ HH with ⟨HH, #Hsy⟩
    imod walHdl_shoot γhw h $$ [Hp Hp'] with #HS
    · iframe Hp Hp'
    ihave Hkeep := srvWalKeep_of_area h a ha $$ [Hai Ht]
    · iframe Hai Ht
    imod Hmc with -
    imod Hclose $$ [Hw' HQ] with -
    · inext; ileft; iexists WalAbs.made (walMetaEnc id cid) [] 0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; ileft
      iexists h
      iframe HS
      isplitr
      · ipureintro; exact ha
      simp only [walRep]
      isplitr
      · ipureintro; trivial
      iright; iright
      unfold walLentAt
      iframe Hsy
      ipureintro; exact ⟨hmd, id, cid, rfl⟩
    imodintro
    iframe Hnc
    unfold walCreatedF
    iframe HS Hg Hkeep
    iexists [], 0
    iframe HH Hsy
    ipureintro; exact walOkFrom_nil

end create

end Robust
end EtcdGrove
end Perennial
