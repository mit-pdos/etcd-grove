/- Lean-first (no Rocq counterpart).

**The fresh WAL keep's crash after the handover, from raft's lender** (WAL lead 4, `ImgR.walHandover.spec` over WalU;
the consumer half of codex-1's rule-1 test; I-W, I-R). After `Start`'s handover the WAL store keeps the deposit's
crash tokens (`tk`, the stop) in its kit (`WalU.storeKitU`) until the crash. The keep holds:
* the lend's persistent record at the deposit `νk` and the lent WAL `h` (`lendRecP`: the store's invariant, the area's
  persistent part, the lend record discarded at `νk`'s deposit names, the lent marker at mark 0), what `Qa νk` carries
  out of raft's lend (`codeR_lendR`'s give);
* raft's lender `raftLendInv` and its crash token `γK`, with the store's crash token `preWT γw` (the handover spent
  `preW`'s release token, WAL lead 26).

At the crash the lender's arm `A` is refuted by the record (against `walUnlentU`), arm `C` by `γK`; arm `B`'s lent token
gives the not-lent token `lendArm`, and the lender is closed crashed with `γK`. The store's lent arm then gives the kit's
tokens and the residue at mark 0 (`walU_lentImgK0_of_lentP`, `walU_lentImgK0_of_lent`'s proof over `lendArm ∗ lendRecP`):
exactly what `walKeep_crashK_img0`'s `tokW` takes.

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULentProd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeRaft

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section lrec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The lend's persistent record** (I-W, I-R): `WalU.walLentR`'s persistent part at the lent WAL `h` and the deposit
`νk` (all of it but the not-lent token and the handed quarter): the store's invariant, the area's persistent part, the
lend record discarded at `νk`'s deposit names, the lent marker at mark 0. -/
def lendRecP (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) : IProp GF :=
  iprop(WalU.storeInv h.toWalA γw ∗ WalU.walAreaKeepU ℓ h.toWalA ∗
    dghostVar (GF := GF) (WalU.auxUOf γw).2.1 DFrac.discard (WalU.depNamesU νk) ∗
    Perennial.EtcdGrove.Robust.walLentAt h h.md 0)

instance lendRecP_persistent (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) :
    Persistent (lendRecP ℓ γw h νk) := by
  unfold lendRecP; infer_instance

/-- The lent token is the not-lent token, the handed quarter and the persistent record. -/
theorem walLentR_split (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) :
    WalU.walLentR ℓ γw h νk ⊢ WalU.lendArm γw ∗ lendRecP ℓ γw h νk := by
  iintro H
  iunfold WalU.walLentR at H
  icases H with ⟨Hn, -, #Hsi, #Hkp, #Hrec, #Hla⟩
  iframe Hn
  iunfold lendRecP
  iframe Hsi Hkp Hrec Hla

/-- The lent token keeps its persistent record (WAL lead 11: the fresh handover reads it, and puts the token back). -/
theorem walLentR_dup (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) :
    WalU.walLentR ℓ γw h νk ⊢ WalU.walLentR ℓ γw h νk ∗ lendRecP ℓ γw h νk := by
  iintro H
  iunfold WalU.walLentR at H
  icases H with ⟨Hn, Hq, #Hsi, #Hkp, #Hrec, #Hla⟩
  isplitl [Hn Hq]
  · iunfold WalU.walLentR; iframe Hn Hq Hsi Hkp Hrec Hla
  · iunfold lendRecP; iframe Hsi Hkp Hrec Hla

/-- The record refutes the WAL's unlent evidence (the lend record whole against discarded). -/
theorem lendRecP_unlent (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) :
    ⊢ lendRecP ℓ γw h νk -∗ WalU.walUnlentU γw -∗ False := by
  iintro #Hr Hu
  iunfold lendRecP at Hr
  icases Hr with ⟨-, -, #Hrec, -⟩
  iunfold WalU.walUnlentU at Hu
  icases Hu with ⟨%v, Hu⟩
  ihave %Hv := dghostVar_valid_2 (WalU.auxUOf γw).2.1 v (DFrac.own 1) _ DFrac.discard $$ Hu Hrec
  exfalso
  have h := (DFrac.valid_own_op_discard (q := 1)).1 Hv.1
  exact absurd h (by simp)

/-- (I-W, I-R; WAL lead 11) **The lent token refutes the unlent evidence, persistently** (`codeR_lendR`'s `hSp`, its
`Qa`). -/
theorem walLentR_unlentSplit (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) :
    WalU.walLentR ℓ γw h νk ⊢ WalU.walLentR ℓ γw h νk ∗ □ (WalU.walUnlentU (GF := GF) γw -∗ False) := by
  iintro H
  icases walLentR_dup ℓ γw h νk $$ H with ⟨H, #Hr⟩
  iframe H
  imodintro
  iintro Hu
  iapply lendRecP_unlent ℓ γw h νk $$ Hr Hu

end lrec

section ho
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The fresh keep's crash tokens from raft's lender** (I-W, I-R; see the module's docstring): the lender, its crash
token `γK`, the lend's record at `(h, νk)`, the store's crash token and `crashed` give the deposit's crash and stop
tokens and the store's lent residue at mark 0; the lender and the store are closed crashed. -/
theorem walU_freshKeepCrash (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (γn : SrvRaft) (id : w64) (γB γK γw : GName)
    (x : CrashNames) (h : WalH GF) (νk : WalNamesK GF) {Bk : GName → GName → WalNamesK GF → IProp GF}
    {SdF : GName → w64 → IProp GF} :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ raftLendInv γn id γB γK (WalU.walUnlentU (GF := GF)) (WalU.walLentR ℓ) Bk SdF γw x -∗ lendRecP ℓ γw h νk -∗
      token (GF := GF) γK -∗ WalU.preWT γw -∗ crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      token νk.tk ∗ token νk.ν.stop ∗ walLentImgK0 L ℓ h 0 := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro #Hinv #Hrp HK Hpre #Hcr
  iunfold raftLendInv at Hinv
  imod inv_acc (show (↑raftLendN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
  ihave Hx : ▷ (WalU.lendArm (GF := GF) γw ∗ token (GF := GF) γK) $$ [Hi HK]
  · inext
    icases Hi with (⟨-, HU⟩ | ⟨%νk', %h', -, -, HL, -⟩ | ⟨-, HK2⟩)
    · iexfalso; iapply lendRecP_unlent ℓ γw h νk $$ Hrp HU
    · ihave ⟨Hn, -⟩ := walLentR_split ℓ γw h' νk' $$ HL
      iframe Hn HK
    · iexfalso; iapply token_exclusive $$ HK HK2
  haveI : Timeless (WalU.lendArm (GF := GF) γw) := by unfold WalU.lendArm; infer_instance
  imod Hx with ⟨Hn, HK⟩
  imod Hclose $$ [HK] with -
  · inext; iright; iright; iframe Hcr HK
  -- the store's lent arm (`walU_lentImgK0_of_lent`'s proof over `lendArm ∗ lendRecP`)
  iunfold lendRecP at Hrp
  icases Hrp with ⟨#Hsi, #Hkp, #Hrec, #Hla⟩
  ihave #Hsi' := Hsi
  iunfold WalU.storeInv at Hsi'
  imod inv_acc (show (↑WalU.walStoreUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hsi' with ⟨Hi, Hclose⟩
  iunfold WalU.preWT at Hpre
  imod Hi with (Hb | ⟨-, Ht2⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hpre Ht2
  iunfold WalU.storeBody at Hb
  icases Hb with (⟨-, Hn2⟩ | ⟨Hl, Hkit⟩)
  · iexfalso; iunfold WalU.lendArm at Hn Hn2; iapply token_exclusive $$ Hn Hn2
  iunfold WalU.storeKitU at Hkit
  icases Hkit with ⟨%tk, %st, %vw, %ok, %cm, Hr, Htk, Hst, -⟩
  icases dghostVar_agree _ _ _ _ _ $$ Hrec Hr with %hrec
  simp only [WalU.depNamesU, Prod.mk.injEq] at hrec
  obtain ⟨rfl, rfl, -, -⟩ := hrec
  iunfold WalU.storeLent at Hl
  icases Hl with ⟨%i, %x, %h0, -, -, #Hz, Hct, -, -, -⟩
  imod Hclose $$ [Hpre] with -
  · inext; iright; iframe Hcr Hpre
  ihave #Hsh : Fs.osSharedInv (L := atCtx L) h.R $$ []
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.walAreaInv_shared L h.toWalA
      (h.toWalA.has.sem_eq.symm.trans Hf.sem_eq)
    iunfold WalU.walAreaKeepU at Hkp
    icases Hkp with ⟨-, #Hai⟩
    iexact Hai
  imodintro
  iframe Htk Hst
  iunfold walLentImgK0
  isplitr
  · iexact Hkp
  isplitl [Hct]
  · iexact Hct
  isplitr
  · iexact Hla
  iframe Hsh
  iexact Hz

/-- (I-W, I-R; WAL lead 11's `hoExtractX`, ported by WAL lead 13) **The fresh handover's read of the lender** (one
credit): with the crash's token `γK` (refuting arm `C`) and the persistent refutation of the WAL's unlent evidence
(refuting arm `A`), arm `B` gives the deposit `νk` and the lent WAL `h` the keep is built from, its handed facts and the
lend's persistent record; the lender is closed at arm `B` unchanged. (WAL lead 17) With arm `B`'s records at the
lend's floor (`Bk`, the hook `SdF γf`) and the lent WAL's metadata at the member's id. (WAL lead 26, ledger "W02's
`hView`", codex-1's ruling 7677097155) **The release**: while it holds the lend, the store's pre-handover part `preW`
releases the loop's half of the WAL view from the lent store's kit: arm `B`'s lent token's `lendArm` refutes the store's
core arm, `preW`'s crash token its crashed arm, its release token the kit's released arm; the kit is closed released
(`relArm`), and the store's crash token alone (`preWT`) goes back. One way: the pre-handover crash (`walU_lentCore`)
holds `preW`, the keep's crash `preWT`. -/
theorem hoExtract (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (γ : SrvRaft) (id : w64) (γB γK γw : GName)
    (x : CrashNames) (E : CoPset) (hE : (↑raftLendN : CoPset) ⊆ E)
    (hE2 : (↑WalU.walStoreUN : CoPset) ⊆ E \ ↑raftLendN) {Bk : GName → GName → WalNamesK GF → IProp GF}
    {SdF : GName → w64 → IProp GF} :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γ;
    ⊢ raftLendInv γ id γB γK (WalU.walUnlentU (GF := GF)) (WalU.walLentR ℓ) Bk SdF γw x -∗ token (GF := GF) γK -∗
      □ (WalU.walUnlentU (GF := GF) γw -∗ False) -∗ WalU.preW γw -∗ £ 1 ={E}=∗
      token (GF := GF) γK ∗ WalU.preWT γw ∗ ∃ (νk : WalNamesK GF) (h : WalH GF), rnDurInvK γ id νk h ∗
        isCluster (GF := GF) γ.cl srvClusterN ∗ walHandedK νk γw h.md ∗ ⌜νk.rk = 0 ∧ νk.x = x⌝ ∗
        (∃ γf, □ Bk γw γf νk ∗ ⌜νk.sd = SdF γf⌝) ∗ ⌜∃ cid, h.md = walMetaEnc id cid⌝ ∗
        lendRecP ℓ γw h νk ∗ rnWalViewKF νk rnViewK0 true := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γ
  iintro #Hinv HK #HnU Hpre Hlc
  iunfold raftLendInv at Hinv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (⟨-, HU⟩ | ⟨%νk, %h, #Hd, HB, HL, #Hcl, #Hhd, %hf, #Hbk, %hmd⟩ | ⟨-, HK2⟩)
  · iexfalso; iapply HnU $$ HU
  rotate_left
  · iexfalso; iapply token_exclusive $$ HK HK2
  icases walLentR_dup ℓ γw h νk $$ HL with ⟨HL, #Hrp⟩
  iunfold WalU.walLentR at HL
  icases HL with ⟨Hn, Hq, #Hsi, #Hkp, #Hrec, #Hla⟩
  -- (WAL lead 26) the release: the store's invariant, nested in the lender's
  ihave #Hsi' := Hsi
  iunfold WalU.storeInv at Hsi'
  imod inv_acc hE2 $$ Hsi' with ⟨Hs, Hclose2⟩
  iunfold WalU.preW at Hpre
  icases Hpre with ⟨Ht, Hrel⟩
  imod Hs with (Hb | ⟨-, Ht2⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Ht Ht2
  iunfold WalU.storeBody at Hb
  icases Hb with (⟨-, Hn2⟩ | ⟨Hl, Hkit⟩)
  · iexfalso; iunfold WalU.lendArm at Hn Hn2; iapply token_exclusive $$ Hn Hn2
  iunfold WalU.storeKitU at Hkit
  icases Hkit with ⟨%tk, %st, %vw, %ok, %cm, #Hr2, Htk, Hst, (⟨Hv, Hok⟩ | Hrel2)⟩
  rotate_left
  · iexfalso; iunfold WalU.relArm at Hrel Hrel2; iapply token_exclusive $$ Hrel Hrel2
  icases dghostVar_agree _ _ _ _ _ $$ Hrec Hr2 with %hrec
  simp only [WalU.depNamesU, Prod.mk.injEq, List.cons.injEq, and_true] at hrec
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrec
  imod Hclose2 $$ [Hl Htk Hst Hrel] with -
  · inext; ileft; iunfold WalU.storeBody; iright; iframe Hl
    iunfold WalU.storeKitU
    iexists νk.tk, νk.ν.stop, νk.ν.view, νk.ν.ok
    iframe Hrec Htk Hst
    iright; iexact Hrel
  imod Hclose $$ [HB Hn Hq] with -
  · inext; iright; ileft; iexists νk, h
    iframe Hd HB Hcl Hhd Hbk
    isplitl [Hn Hq]
    · iunfold WalU.walLentR; iframe Hn Hq Hsi Hkp Hrec Hla
    ipureintro; exact ⟨hf, hmd⟩
  imodintro
  iframe HK
  isplitl [Ht]
  · iunfold WalU.preWT; iexact Ht
  iexists νk, h
  iframe Hd Hcl Hhd Hrp Hbk
  isplitr
  · ipureintro; exact hf
  isplitr
  · ipureintro; exact hmd
  iunfold rnWalViewKF
  iframe Hv Hok

/-- (I-W, I-R; WAL lead 26, ledger "W02's `hView`") **The started node's deposit**: a record of the lend at the deposit
`νk'`'s names (the node's: `memberRn` carries it) agrees with the handover's `lendRecP` at `νk`, so the released view is
the node's. -/
theorem lendRecP_view (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF) (νk νk' : WalNamesK GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ lendRecP ℓ γw h νk -∗ dghostVar (GF := GF) (WalU.auxUOf γw).2.1 DFrac.discard (WalU.depNamesU νk') -∗
      rnWalViewKF νk rnViewK0 true -∗ rnWalViewKF νk' rnViewK0 true := by
  iintro #Hrp #Hr' Hv
  iunfold lendRecP at Hrp
  icases Hrp with ⟨-, -, #Hrec, -⟩
  icases dghostVar_agree _ _ _ _ _ $$ Hrec Hr' with %hrec
  simp only [WalU.depNamesU, Prod.mk.injEq, List.cons.injEq, and_true] at hrec
  obtain ⟨-, -, hv, hok⟩ := hrec
  iunfold rnWalViewKF at Hv
  iunfold rnWalViewKF
  rw [← hv, ← hok.1]
  iexact Hv


end ho

end Skel
end etcd_dist
end EtcdGrove
end Perennial
