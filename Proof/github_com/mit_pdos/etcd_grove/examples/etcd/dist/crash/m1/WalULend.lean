/- Lean-first (no Rocq counterpart).

**The created WAL's history lent to raft at `StartNode`** (milestone 1, row 3 of the WAL group; d4 hSC, 2026-12-11):
`walHistLendS.law` (the facade's `m1/FacadeRaft.lean`) at the unborn store's realization (`WalU.lean`): the lend
`walHistLendU`, the unlent evidence `walUnlentU` (the lend token `γk`, the hSC lead's decision (c'')), and the lent token
`walLentR` (indexed by the lent WAL). Go: `newRaftNode` (`bootstrap.go:670-694` at the fork pin) hands raft's
durability the WAL `bootstrapNewWAL` created (`bootstrap.go:677-681`); nothing was saved to it (I-F), so its history is
empty (`walHistH h [] true`, the store's open representation, I-W).

The law text is copied verbatim (as `walHistLendW.law`) until the facade's revision lands here; the linking module
passes this proof for the facade's hypothesis.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalHistIntro
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsCrash)

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (copy of the facade's `walHistLendS.law`, with the hSC lead's revisions of 2026-12-11: the unlent evidence `U`,
`lentR` indexed by the lent WAL; option (b), ledger W45 Addendum 11: the close takes the durability's exclusive kit,
the deposit, which the store keeps, and `lentR` names its durability `νk`) **The created WAL's empty history, lent at
the durability's allocation**. (WAL lead 17, 2026-12-13; ledger "W02's `hWh`: P1 fails …", A) The give also
returns the store's persistent records `Bk γw γf νk` at the data store's floor `γf` the lend names (the realization's:
`freshRecU`, W33's slots set once). -/
abbrev walHistLendW.law (lend : GName → WalH GF → IProp GF) (U : GName → IProp GF)
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (γ : SrvRaft) (id : w64) (Nw : Namespace) : Prop :=
  ∀ (γw : GName) (h : WalH GF) (γf : GName) (E : CoPset), ↑Nw ⊆ E →
    letI := srvStor (GF := GF) γ;
    ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ U γw -∗ lend γw h ={E, E \ ↑Nw}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ▷ walHistH h [] true ∗
      -- (ruling (C), WAL lead 6) the store's half of the abstract state, for raft's handed allocation
      walAbsU (GF := GF) γw (1 : Qp).half (.made h.md [] 0) ∗
      ∀ νk : WalNamesK GF, token (GF := GF) νk.tk -∗ token (GF := GF) νk.ν.stop -∗ rnWalViewKF νk rnViewK0 true
        ={E \ ↑Nw, E}=∗ lentR γw h νk ∗ □ Bk γw γf νk

/-- **The lend** (`bootstrap.go:677-681`; I-R, I-W): the store's invariant at the lent WAL's area, open (its crashed arm
refuted by `notCrashed`, its lent arm by the unlent evidence `γk`), is at the open representation of a WAL with the
lend's incarnation, history authority and metadata (the handed bit's agreement with `handQ`), so its history is the
lend's (`walHistH_congr`); at the close the store moves to its lent state (`storeLent`) with the deposit
(`storeKitU`: the durability's exclusive kit, ledger W45 Addendum 11), the lend record discarded at the kit's names,
and its not-lent token `γn` goes out with the closing, in `walLentR` with a copy of the record. -/
theorem walU_histLend (ℓ : WalLoc) (γ : SrvRaft) (id : w64) (γsd : GName) :
    walHistLendW.law (walHistLendU (GF := GF) ℓ) (walUnlentU (GF := GF)) (walLentR (GF := GF) ℓ)
      (fun γw γf νk => freshRecU (GF := GF) γw γsd γf νk) γ id walStoreUN := by
  intro γw h γf E hE
  letI := srvStor (GF := GF) γ
  iintro Hnc Hun Hl
  iunfold walHistLendU at Hl
  icases Hl with ⟨Hq, #Hsi, %hok, #Hkp, Hp⟩
  ihave #Hsi' := Hsi
  iunfold storeInv at Hsi'
  imod inv_acc hE $$ Hsi' with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with (⟨Hb, Hn⟩ | ⟨-, Hk⟩)
  rotate_left
  · iexfalso; iapply storeKitU_unlent $$ Hk Hun
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i, %p, %c, %x, Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  iunfold handQ at Hq
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhs Hq with %he
  obtain ⟨md, rfl⟩ := hc _ he
  simp only [walRunRep]
  icases Hrep with ⟨%hm, (⟨%hcn, -⟩ | ⟨%h0, %hc0, HH, #Hcl, #Hz, %hh0⟩)⟩
  · rw [hcn] at he; cases he
  obtain ⟨-, rfl⟩ := hm
  obtain ⟨ha, hi, hmd, idm, cidm, hid⟩ := hh0
  subst hmd hc0 hi
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨hinc, hgh, hmd'⟩ := he
  ihave HH := walHistH_congr h0 h [] true ha.symm hinc.symm hgh.symm hmd'.symm $$ HH
  -- (ledger W45 Addendum 12) the lent marker at mark 0, for the lent residue `walLentImgK0`
  icases walHistH_lb h [] true $$ HH with ⟨HH, #Hhl⟩
  icases walHistH_synced0 h [] true $$ HH with ⟨HH, #Hs0⟩
  ihave #Hla : Perennial.EtcdGrove.Robust.walLentAt h h.md 0 $$ []
  · iunfold Perennial.EtcdGrove.Robust.walLentAt
    isplitl
    · iexists 0, ([] : WalHist)
      iframe Hs0 Hhl
      ipureintro; exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    · ipureintro
      refine ⟨rfl, idm, cidm, ?_⟩
      first
        | exact hmd'.symm.trans hid
        | exact hmd'.trans hid
        | (rw [← hmd']; exact hid)
        | (rw [hmd']; exact hid)
  -- (ruling (C)) the handle's pin half joins the lent store (`storeLent`), at the store's pin
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hp Hs with %hpe
  ihave Hp : ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (h0.γ.inc, true, true, x) $$ [Hp]
  · simp only [walIsMade] at hpe
    rw [← hpe]; iexact Hp
  imodintro
  iframe Hnc
  isplitl [HH]
  · inext; iexact HH
  isplitl [Hw]
  · first
      | (rw [hmd']; iexact Hw)
      | (rw [← hmd']; iexact Hw)
  iintro %νk Htk Hst Hvw
  iunfold walUnlentU at Hun
  icases Hun with ⟨%v, Hun⟩
  imod dghostVar_update (depNamesU νk) (auxUOf γw).2.1 v $$ Hun with Hun
  imod dghostVar_persist (auxUOf γw).2.1 1 _ $$ Hun with #Hrec
  -- (WAL lead 17) W33's slots, filled once at the deposit and the floor `γf`; the lent store keeps the crash token
  icases Hct with ⟨Hct, Hslots⟩
  imod (w33SlotsU_fresh γw γsd γf νk) $$ Hslots with #Hfr
  imod Hclose $$ [Hp Hcl Hct Hs Hhs Htk Hst Hvw] with -
  · inext; ileft; iunfold storeBody; iright
    isplitr [Htk Hst Hvw]
    · iunfold storeLent
      iexists h0.γ.inc, x, h0
      iframe Hp Hcl Hz Hct Hhs
      isplitl [Hs]
      · irevert Hs; simp only [walIsMade]; iintro Hs; iexact Hs
      ipureintro
      exact ⟨ha, rfl, idm, cidm, hid⟩
    · iunfold storeKitU
      iunfold rnWalViewKF at Hvw
      icases Hvw with ⟨Hv, Hok⟩
      iexists νk.tk, νk.ν.stop, νk.ν.view, νk.ν.ok, νk.ν.cm
      iframe Htk Hst Hrec
      ileft; iframe Hv Hok
  imodintro
  iframe Hfr
  iunfold walLentR
  iframe Hn Hsi Hkp Hrec Hla
  iunfold handQ
  iexact Hq

end lend

section lentCore
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The lent WAL's crash** (the WAL lent core; I-R, I-W, I-F; the hSC lead's crashRS contract of 2026-12-11): a crash
after `StartNode`'s lend (`bootstrap.go:677-681`) and before `EtcdServer.Start` (`server.go:531`; nothing is saved before
it, I-F). From the lent token `walLentR` (the store's not-lent token refutes its unlent arm; its area's persistent part),
the store's crash token `PreW`, and raft's lender's arm `B` output (the durability invariant at `h`, closed crashed by
`rnDurK_crash_freshS`; the lent token pins the store's deposit to its names, ledger W45 Addendum 11: from the store, the
stop's token, which refutes its taken arm, the loop's half of the view at the fresh flag, which pins its history empty,
and the durability's crash token `tk`, which refutes the body's crashed side), one credit (the durability's later): the store closes crashed, the area crashes (`walU_crashAreaP`), and in the one
open of the durability (the hSC lead's credit decision (ii), 2026-12-11: it does `rnDurK_crash_freshS`'s work too) the
history read from the body crashes blank (`walHistH_crash_blank_clean`, which gives it back to the body), raft's
initial state comes out (the view at `rnViewK0`: nothing was saved, I-F, `raft.go:276`), and the body closes at its
crashed side with `tk`. The WAL is at rest at `made md [] 0`; raft is at its initial state. -/
theorem walU_lentCore (L L' : GooseLocalGS GF) (ℓ : WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (Rd : Fs.Roots) (γw : GName)
    (γ : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γ;
    ⊢ preW γw -∗ walLentR ℓ γw h νk -∗ rnDurInvK γ id νk h -∗ £ 1 -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗ Fs.osInv (L := atCtx L') -∗
      Fs.osSharedInv (L := atCtx L) Rd -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      raftState γ.cl id RaftState.init ∗
      ∃ md, walRestW (hG := ⟨G, atCtx L'⟩) ℓ (.made md [] 0) ∗ dataIn L L' Q Rd ℓ.dd V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γ
  iintro Hpre Hlr #Hd Hlc #Hcr #Hos #Hshd Hrest
  iunfold walLentR at Hlr
  icases Hlr with ⟨Hn, Hq, #Hsi, #Hkp, #Hrec, -⟩
  ihave #Hsi' := Hsi
  iunfold storeInv at Hsi'
  imod inv_acc (show (↑walStoreUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hsi' with ⟨Hi, Hclose⟩
  iunfold preW at Hpre
  icases Hpre with ⟨Hpre, Hrel⟩
  imod Hi with (Hb | ⟨-, Ht2⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hpre Ht2
  iunfold storeBody at Hb
  icases Hb with (⟨-, Hn2⟩ | ⟨Hl, Hkit⟩)
  · iexfalso; iunfold lendArm at Hn Hn2; iapply token_exclusive $$ Hn Hn2
  -- (ledger W45 Addendum 11) the deposit, at the lent token's names
  iunfold storeKitU at Hkit
  icases Hkit with ⟨%tk, %st, %vw, %ok, %cm, #Hr2, Htk, Hst, (⟨Hv, -⟩ | Hrel2)⟩
  rotate_left
  · -- (WAL lead 26) not released: `preW`'s release token
    iexfalso; iunfold relArm at Hrel Hrel2; iapply token_exclusive $$ Hrel Hrel2
  ihave %hnm := dghostVar_agree (auxUOf γw).2.1 _ DFrac.discard _ DFrac.discard $$ Hrec Hr2
  simp only [depNamesU, Prod.mk.injEq] at hnm
  obtain ⟨htk, hst, hvw, -⟩ := hnm
  subst htk hst hvw
  iunfold storeLent at Hl
  icases Hl with ⟨%i, %x, %h0, -, #Hcl, -, Hct, -, Hhs, %hl⟩
  iunfold handQ at Hq
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhs Hq with %he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨hinc, -, hmd⟩ := he
  obtain ⟨-, hi, idm, cidm, hid⟩ := hl
  subst hi
  imod Hclose $$ [Hpre] with -
  · inext; iright; iframe Hcr Hpre
  irevert Hcl
  rw [hinc]
  iintro #Hcl
  imod walU_crashAreaP L L' ℓ Q hQ V' Rd h.toWalA (.made h.md [] 0) (raftState γ.cl id RaftState.init)
      $$ Hkp Hct [Htk Hst Hv Hlc] Hcr Hos Hshd Hrest
    with ⟨%w', %hwc, Hr, Hin, Hrs⟩
  · iintro %W' Hcw
    iunfold rnDurInvK at Hd
    icases Hd with ⟨-, #Hinv, #Hacc⟩
    iunfold walHistAccK at Hacc
    icases Hacc with ⟨-, -, #Hcrash, -⟩
    imod inv_acc (show (↑rnDurKN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
    imod lc_fupd_elim_later $$ Hlc Hi with Hi
    icases Hi with (Hb | ⟨Hst', -, -, -⟩)
    rotate_left
    · iexfalso; iapply token_exclusive $$ Hst Hst'
    iunfold rnDurBodyK at Hb
    icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv0, Hcm, Htn, HH, %Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft, Hslot⟩
    icombine Hv Hv0 gives %Hag
    have hvk : rnViewK0 = vk := (Prod.mk.inj Hag.2).1
    have hfv : true = fv := (Prod.mk.inj Hag.2).2
    subst hfv
    obtain ⟨hHs, -⟩ := Hhh rfl
    subst hHs hvk
    icases Hraft with (⟨HrS, -⟩ | ⟨-, Htk'⟩)
    rotate_left
    · iexfalso; iapply token_exclusive $$ Htk Htk'
    -- (ledger 2026-12-12 "the WAL's generic owner") the empty history read in place at the owner (its crash clause)
    imod Hcrash $$ %(⊤ \ ↑rnDurKN) %([] : WalHist)
        %(iprop(∃ d' : WalDur, WalFs.walDiskAtI (W := W') h.dir 0 d' ∗
          ⌜d'.H = [] ∧ d'.cut = 0 ∧ d'.metadata = h.md ∧ d'.sized = true ∧ d'.pur = 0⌝ ∗
          WalFs.walNamed (W := W') h.dir 0 ∗ WalFs.walCleanI (W := W') h.dir 0)) [] HH [Hcw]
      with ⟨HH, %d', Hd', %hd', #Hn', #Hcl'⟩
    · ipureintro; exact walHistKN_sub_top_rnDurKN
    · iintro Hr
      imodintro
      iapply walHistH_crash_blank_clean h W'
      iframe Hcw Hr Hcl
    imod Hclose $$ [Hv0 Hcm Htn HH Htk Hslot] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists rnViewK0, σ, [], n, true
      iframe Hv0 Hcm Htn HH Hsc Hsy Hhc Hlb Hbr Hslot
      isplitr
      · ipureintro; exact Hhh
      isplitr
      · ipureintro; exact Hp
      iright; iframe Hcr Htk
    imodintro
    have e : durOf rnViewK0 = RaftState.init := rfl
    irevert HrS
    rw [e]
    iintro HrS
    iexists .made h.md [] 0
    isplitr
    · ipureintro; exact ⟨0, Nat.le_refl _, Nat.le_refl _, rfl⟩
    isplitr [HrS]
    rotate_left
    · iexact HrS
    simp only [walRestRep]
    isplitr
    · ipureintro; trivial
    ileft
    obtain ⟨hH, hcut, hm', hs, hp⟩ := hd'
    iexists 0, d'
    iframe Hd' Hcl' Hn'
    ipureintro
    exact ⟨⟨hH, hcut, ⟨idm, cidm, hm'.trans (hmd.symm.trans hid)⟩, hs, hp⟩, hm'⟩
  have e := walAbsCrash_unsaved (.inr ⟨h.md, rfl⟩) hwc
  subst e
  imodintro
  iframe Hrs
  iexists h.md
  iframe Hr Hin

end lentCore

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
