/- Lean-first (no Rocq counterpart).

**The producer of the first boot's lent residue** (T1 P1.c′ lead 2; W45 P1.d′, the gate's `crash` at the WAL side;
ledger W45 Addendum 12; I-W, I-F): `walLentImgK0 L ℓ h 0` (`m1/WalULentImg0.lean`, T1 lead 18) from the first boot's
WAL store once raft's `StartNode` has lent the created WAL (`bootstrap.go:677-681`): the lent token `walLentR ℓ γw h νk`
(the store's not-lent token, refuting its unlent arm; the area's persistent part; the lent marker at mark 0 taken at the
lend) and the store's crash token `preW γw`, which closes the store crashed. At the crash the store's lent arm gives
the area's crash token; the roots' shared invariant is the area invariant's copy (`walAreaInv_shared`).

Mark 0: nothing is synced when the history is lent (`Create` wrote no record of raft's, `wal.go:279-283`); a later
`Save`'s synced prefix only raises what the crash keeps, and `walU_lentImg_rest0` reads the cut from raft's history.

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULentImg0
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRestCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section prod
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The first boot's lent residue at mark 0, with the deposit's crash tokens** (I-W, I-F; see the module's
docstring): the lent token and the store's crash token give, at a crash, the residue `walLentImgK0 L ℓ h 0` that
`walU_lentImg_rest0`/`walKeep_crashK_img0` take, and the deposit's crash token `νk.tk` and stop token `νk.ν.stop` out of
the store's kit (`storeKitU`: the lent token's discarded lend record names them, ledger W45 Addendum 13); the store's
invariant is closed crashed. -/
theorem walU_lentImgK0_of_lent (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (γw : GName) (h : WalH GF)
    (νk : WalNamesK GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ WalU.walLentR ℓ γw h νk -∗ WalU.preW γw -∗ crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      token νk.tk ∗ token νk.ν.stop ∗ walLentImgK0 L ℓ h 0 := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hlr Hpre #Hcr
  iunfold WalU.walLentR at Hlr
  icases Hlr with ⟨Hn, -, #Hsi, #Hkp, #Hrec, #Hla⟩
  ihave #Hsi' := Hsi
  iunfold WalU.storeInv at Hsi'
  imod inv_acc (show (↑WalU.walStoreUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hsi' with ⟨Hi, Hclose⟩
  iunfold WalU.preW at Hpre
  icases Hpre with ⟨Hpre, -⟩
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

end prod

end Skel
end etcd_dist
end EtcdGrove
end Perennial
