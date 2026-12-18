module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvNodeStart

@[expose] public section

/-! # A first start's keep slot lends raft's state to `newRaftNode` (hNS H4 (4b), 2026-12-08)

The flip of the keep slot (`srvKeepAt`) from `.first false false true` (after `bootstrap`: the WAL created, `γc`
shot) to `.first true true true` (raft's durability `rnDurInvK` in place, the first image pending, `srvFirstPend`),
as the lend `rnFreshLendK` that `bootstrappedRaft.newRaftNode.spec` takes at a lent first start: `StartNode`'s read of
raft's state through the slot, and, after it, raft's state and the WAL's empty history out to the durability's
allocation, its names in. The row's crash token is at the arm `x` the key pins (G7, option (A): ledger 2026-12-08
"hNS H4 (4b)"), and at `e ∧ blank` the row holds the opened WAL (`walNoSaveF1`, Q-D). -/

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section flip
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H4 (4b)) **The backend's keep does not read raft's WAL durability names** (`Kb k` holds of the witness with
other names `νk`): the flip changes only the witness's `νk`. -/
def srvRenodeKbLaw (Kb : SrvKN GF → IProp GF) : Prop :=
  ∀ (k : SrvKN GF) (νk : WalNamesK GF), Kb k ⊢ Kb { k with νk := νk }

/-- (hNS H4 (4b), 2026-12-08; G7 (A), Q-D) **The flip `n`, as a lend** (`rnFreshLendK`): from the slot at the key
`srvKeyF ρ γ γc γi γo γoq a sd x`, code's half of its phase at `.first false false true`, `γc` shot at the open key of the
caller's witness `k` (`bootstrapContractK`'s post) over the key's WAL area, and half of `γi` pending: `StartNode`'s
read of raft's state in the row (the lend's first part, which hands the phase and `γi`'s half on as `Qr`), and the
allocation's update (the second part): raft's state and the WAL's empty history (`walNoSaveF1`) out; given the
durability's names `νk` at the arm `x` and the hook `sd`, the row at `.first true true true` with the witness
`{k with νk}` (its crash token the row's, at `x`: the key's pin), the first image pending (`srvFirstPend`: `γi`'s half,
the loop's view half at `rnViewK0`, the empty snapshot map, the data row, the WAL area's persistent pieces); code gets
its phase half back at `.first true true true`. -/
theorem srvKeepFirst_lendN (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (γd γc γi γo γoq : GName)
    (a : WalA GF) (sd : w64 → IProp GF) (x : CrashNames) (γw γk γdr : GName) (Kb Kbc : SrvKN GF → IProp GF) (γph γt : GName)
    (k : SrvKN GF) (hka : k.h.toWalA = a) (hKb : srvRenodeKbLaw Kb) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc
        (srvKeyF ρ γ γc γi γo γoq a sd x γw γk γd γdr) γph γt hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false true) -∗
      dghostVar γc DFrac.discard (some (srvOpenKey k)) -∗
      dghostVar γi (DFrac.own (1 : Qp).half) false -∗
      -- (ruling (C), WAL lead 6, 2026-12-13) the two halves of the WAL's abstract state the handed allocation takes
      (∃ (γwa : GName) (md : Robust.WalMeta), ghostVar γwa (1 : Qp).half (Robust.WalAbs.made md [] 0) ∗
        ghostVar γwa (1 : Qp).half (Robust.WalAbs.made md [] 0)) -∗
      rnFreshLendK γ id k.h x sd
        iprop(srvKeepPh γph (1 : Qp).half (.first false false true) ∗ dghostVar γi (DFrac.own (1 : Qp).half) false)
        (fun _ => srvKeepPh γph (1 : Qp).half (.first true true true)) := by
  have hN : (↑srvKeepN : CoPset) ⊆ ⊤ \ ↑srvClusterN := by
    intro p hp
    have h1 := mask_ndot_ne' nroot "srvKeep" "raft_commit" (by decide) p hp
    rw [Iris.Std.LawfulSet.mem_diff] at h1 ⊢
    exact ⟨h1.1, fun h' => h1.2 (srvClusterN_sub p h')⟩
  iintro #Hinv Hph #Hγc Hγi Hab
  iunfold rnFreshLendK
  isplitl [Hph Hγi]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    imod srvKeepInv_acc γ id dd γd RaftState.init Kb Kbc (srvKeyF ρ γ γc γi γo γoq a sd x γw γk γd γdr) γph γt hG.goose_localGS
      (⊤ \ ↑srvClusterN) hN $$ Hinv Hnc with ⟨Hnc, Hb, Hcl⟩
    iunfold srvKeepBody at Hb
    icases Hb with ⟨Hlc, Hb⟩
    unfold srvKeepPh
    imod later_exists_except0 $$ Hb with ⟨%ph, >Hph', Hat⟩
    icases ghostVar_agree _ _ _ _ _ $$ Hph Hph' with %Heq
    subst Heq
    simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte]
    icases Hat with ⟨Hpu, Hat⟩
    imod later_exists_except0 $$ Hat with ⟨%h, Hat⟩
    imod later_exists_except0 $$ Hat with ⟨%blank, Hp, Hwk, Hrow, Htie, Hdk, Hrs, Hrest⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑srvClusterN) \ ↑srvKeepN from
      Iris.Std.LawfulSet.empty_subset)
    iintro Hclm
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists RaftState.init
    iframe Hrs
    isplitr
    · ipureintro; rfl
    isplit
    · iintro ⟨Hrs, -⟩
      imod Hclm with -
      imod Hcl $$ [Hlc Hph' Hpu Hp Hwk Hrow Htie Hdk Hrs Hrest] with -
      · inext
        iunfold srvKeepBody
        unfold srvKeepPh
        iframe Hlc
        iexists SrvKeepPh.first false false true
        iframe Hph'
        simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte]
        iframe Hpu
        iexists h, blank
        iframe Hp Hwk Hrow Htie Hdk Hrs Hrest
      imodintro
      iframe Hph Hγi Hnc
    · iintro Hrs
      imod Hclm with -
      imod Hcl $$ [Hlc Hph' Hpu Hp Hwk Hrow Htie Hdk Hrs Hrest] with -
      · inext
        iunfold srvKeepBody
        unfold srvKeepPh
        iframe Hlc
        iexists SrvKeepPh.first false false true
        iframe Hph'
        simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte]
        iframe Hpu
        iexists h, blank
        iframe Hp Hwk Hrow Htie Hdk Hrs Hrest
      imodintro
      iframe Hph Hγi Hnc
  · iintro ⟨Hph, Hγi⟩ Hnc
    imod srvKeepInv_acc γ id dd γd RaftState.init Kb Kbc (srvKeyF ρ γ γc γi γo γoq a sd x γw γk γd γdr) γph γt hG.goose_localGS
      ⊤ (fun _ _ => CoPset.mem_full) $$ Hinv Hnc with ⟨Hnc, Hb, Hcl⟩
    iunfold srvKeepBody at Hb
    icases Hb with ⟨Hlc, Hb⟩
    unfold srvKeepPh
    imod later_exists_except0 $$ Hb with ⟨%ph, >Hph', Hat⟩
    icases ghostVar_agree _ _ _ _ _ $$ Hph Hph' with %Heq
    subst Heq
    simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte]
    icases Hat with ⟨-, Hat⟩
    imod later_exists_except0 $$ Hat with ⟨%h, Hat⟩
    imod later_exists_except0 $$ Hat with ⟨%blank, >%Hp, Hwk, Hrow, -, Hdk, Hrs, Hrest⟩
    imod later_exists_except0 $$ Hdk with ⟨%γc', Hdk⟩
    imod later_exists_except0 $$ Hdk with ⟨%γo', Hdk⟩
    imod later_exists_except0 $$ Hdk with ⟨%γoq', Hdk⟩
    imod later_exists_except0 $$ Hdk with ⟨%γk', Hdk⟩
    imod later_exists_except0 $$ Hdk with ⟨%γdr', >%Hpin, Hdk⟩
    icases Hrest with ⟨Htok, Hγd, Hk0⟩
    imod later_exists_except0 $$ Htok with ⟨%x', Htok, >%Hx'⟩
    imod later_exists_except0 $$ Hk0 with ⟨%k0, >%Hk0, Hsp, HKb, -, Htie⟩
    obtain ⟨hok0, hkey0, hk0h, -⟩ := Hk0
    have hx0 : k0.νk.x = x' := Hx' k0 _ hkey0
    obtain ⟨hpc, hpo, hpoq, hpk, hpdr⟩ := Hpin k0 _ hkey0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hkey0
    subst hk0h
    icases Htie with (⟨>%Hbl, >Hpend⟩ | ⟨>%Hbl, >#Hshot⟩)
    · iexfalso
      ihave Hpend' : dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) $$ [Hpend]
      · rw [← h3]; iexact Hpend
      iapply srvOpenPending_shot γc (srvOpenKey k) $$ [Hpend' Hγc]
      iframe Hpend' Hγc
    subst Hbl
    ihave #Hshot' : dghostVar γc DFrac.discard (some (srvOpenKey k0)) $$ [Hshot]
    · rw [← h3]; iexact Hshot
    ihave %Hkey := srvOpenShot_agree γc (srvOpenKey k) (srvOpenKey k0) $$ [Hγc Hshot']
    · iframe Hγc Hshot'
    have hkh : k.h = k0.h := (srvKN_eq_of_openKey Hkey (hka.trans h6.symm)).1
    imod later_exists_except0 $$ Hrow with ⟨%γw', Hrow⟩
    icases Hrow with ⟨-, Hrow⟩
    iunfold walNoSaveR at Hrow
    simp only [Bool.and_self, ↓reduceIte]
    icases Hrow with ⟨#Hdd, Hf1⟩
    iunfold walNoSaveF1 at Hf1
    icases Hf1 with ⟨Hwh, Hcln, -⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑srvKeepN from Iris.Std.LawfulSet.empty_subset)
    iintro Hclm
    rw [hkh]
    iframe Hnc Hrs Hwh
    icases Hab with ⟨%γwa, %mda, Hab1, Hab2⟩
    iexists γwa, mda
    iframe Hab1 Hab2
    iintro %νk %Hνk %- - #Hdur Hwv Htk Hstop
    imod Hclm with -
    imod ghostVar_update_halves (SrvKeepPh.first true true true) γph _ _ $$ Hph Hph' with ⟨Hph, Hph'⟩
    imod Hcl $$ [Hlc Hph' Hwk Hdk Htok Hγd Hsp HKb Hcln Hγi Hwv Htk Hstop] with -
    · inext
      iunfold srvKeepBody
      unfold srvKeepPh
      iframe Hlc
      iexists SrvKeepPh.first true true true
      iframe Hph'
      simp only [srvKeepAt, ↓reduceIte]
      isplitr
      · ipureintro; simp
      iexists { k0 with νk := νk }
      isplitr
      · ipureintro
        exact ⟨hok0, h1, h2, h3, h4, h5, h6, Hνk.2.1, Hνk.1, h9, h10, h11, h12⟩
      isplitl [Hwk Htok Htk Hstop]
      · iunfold srvDurKeep
        simp only
        rw [h2]
        rw [← hkh]
        iframe Hdur Htk Hstop Hwk
        rw [Hνk.1, ← h8, hx0]
        iexact Htok
      iframe Hsp
      isplitl [HKb]
      · iapply (hKb k0 νk); iexact HKb
      iright
      iunfold srvFirstPend
      simp only
      rw [h4, hpc, hpo, hpoq, hpk, hpdr]
      iframe Hγi Hwv Hγd Hdk Hdd Hcln
      ipureintro
      exact ⟨Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.1⟩
    imodintro
    iexact Hph

end flip

end EtcdGrove
end Perennial
