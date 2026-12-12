/- Lean-first (no Rocq counterpart).

**The server's rows of the created WAL** (milestone 1, row 3 of the WAL group; d4 hSC, 2026-12-11): G2's
`walU.serverRows.law` (`skel/Specs/NewServerFresh.lean` on `d4-m1-newserver`) at the unborn store's realization
(`WalU.lean`). Go: `bootstrapNewWAL` (`bootstrap.go:715-733` at the fork pin) creates the WAL at `cfg.WALDir()`
(`wal.Create`, `wal.go:102-283`) with the metadata `pbutil.MustMarshal(&etcdserverpb.Metadata{NodeID, ClusterID})`
and hands the open WAL to the server (`bootstrappedWAL`, I-W). The handle's metadata is the store's (the store's
invariant ties the handed bit to `walAbsU`'s state), which pins it to the code's half.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.etcd.server.v3.etcdserver

/-- A WAL directory of the area `r` is under `r` (`WalAreaLeftParts.lean`'s `isUnder_of_inArea`, copied: that module
declares `walArea_callKey_dir`, as `RestartWalProbe.lean` does, so the two cannot both be in a linking module's cone). -/
theorem isUnder_of_inAreaU {r dir nm : GoString} (h : WalFs.InArea r dir nm) : IsUnder r dir := by
  obtain ⟨-, rfl⟩ := h
  right
  exact ⟨nm, by rw [show go!"/" = [slashB] from rfl]⟩

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The open representation's handed bit names its metadata (I-W). -/
theorem walRunRep_some_md (a : WalA GF) (i : Nat) (p : Bool) (v : Nat × GName × List w8) (x : Option (List w8))
    (md : List w8) :
    walRunRep a i p (some v) x (.made md [] 0) ⊢ ⌜v.2.2 = md⌝ ∗ walRunRep a i p (some v) x (.made md [] 0) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRunRep]
  iintro ⟨%hm, (⟨%hcn, -⟩ | ⟨%h0, %hc0, HH, #Hcl, %hh0⟩)⟩
  · cases hcn
  have hv : v.2.2 = md := by rw [Option.some.inj hc0]; exact hh0.2.2.1
  isplitr
  · ipureintro; exact hv
  isplitr
  · ipureintro; exact hm
  iright
  iexists h0
  iframe HH Hcl
  ipureintro; exact ⟨hc0, hh0⟩

/-- **The handle's metadata is the code's** (I-W; `wal.go:279-283`): the store's invariant, open (its crashed arm
refuted by `notCrashed`), has the handed bit at the handle's record (`handQ`) and the store's half of `walAbsU` at
`made md [] 0`, in either lend state; the code's half pins `md`. -/
theorem walU_handle_md (a : WalA GF) (γw : GName) (h : WalH GF) (md : List w8) :
    ⊢ storeInv a γw -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ handQ γw h -∗
      walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) ={⊤}=∗
      ⌜h.md = md⌝ ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ handQ γw h ∗
      walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi Hnc Hq Hw
  iunfold storeInv at Hsi
  imod inv_acc (show (↑walStoreUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with (⟨Hb, Hn⟩ | ⟨Hl, Hk⟩)
  · iunfold storeCore at Hb
    icases Hb with ⟨%w0, %i, %p, %c, %x, Hw0, Hrep, Hct, Hs, Hhs, %hc⟩
    ihave %e := walAbsU_agree γw _ _ _ _ $$ Hw Hw0
    subst e
    iunfold handQ at Hq
    icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhs Hq with %he
    subst he
    icases walRunRep_some_md a i p _ x md $$ Hrep with ⟨%hmd, Hrep⟩
    imod Hclose $$ [Hw0 Hrep Hct Hs Hhs Hn] with -
    · inext; ileft; iunfold storeBody; ileft
      iframe Hn
      iunfold storeCore
      iexists (.made md [] 0), i, p, (some (h.γ.inc, h.γh, h.md)), x
      iframe Hw0 Hrep Hct Hs Hhs
      ipureintro; exact hc
    imodintro
    iframe Hnc Hw
    isplitr
    · ipureintro; exact hmd
    iunfold handQ; iexact Hq
  · iunfold storeLent at Hl
    icases Hl with ⟨%i, %x, %h0, Hw0, #Hcl, Hct, Hs, Hhs, %hl⟩
    ihave %e := walAbsU_agree γw _ _ _ _ $$ Hw Hw0
    iunfold handQ at Hq
    icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhs Hq with %he
    imod Hclose $$ [Hw0 Hct Hs Hhs Hk] with -
    · inext; ileft; iunfold storeBody; iright
      iframe Hk
      iunfold storeLent
      iexists i, x, h0
      iframe Hw0 Hcl Hct Hs Hhs
      ipureintro; exact hl
    imodintro
    iframe Hnc Hw
    isplitr
    · ipureintro
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      simp only [Perennial.EtcdGrove.Robust.WalAbs.made.injEq] at e
      exact he.2.2.symm.trans e.1.symm
    iunfold handQ; iexact Hq

/-- **The server's rows of the created WAL** (G2's `walU.serverRows.law` at the realization, its configuration premise
`R.cfgOk cfg` unfolded to the store's directories: `cfg.DataDir'` the data directory, `cfg.DedicatedWALDir'` the WAL
directory, `srvWalDirOf` of the former, `config.go:300-352`): the handle's open WAL is `wal.bootOkL`'s (its metadata
the code's, `walU_handle_md`), its area rows `walAreaHeld`, and it is lent once (`walHistLendU`); the handover part is
the persistent residue. -/
theorem walU_serverRows (ℓ : WalLoc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (γw : GName) (w : Loc) (hdd : cfg.DataDir' = ℓ.dd) (hwd : cfg.DedicatedWALDir' = ℓ.dir)
    (hsw : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') :
    ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ walHandleU ℓ γw w -∗
      walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ h : WalH GF, wal.bootOkL cfg id cid w h ∗
        walAreaHeld h.toWalA 1 ∗ walHistLendU ℓ γw h ∗ walHandleHoU ℓ γw w ∗
        walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) := by
  iintro Hnc Hh Hw
  iunfold walHandleU at Hh
  icases Hh with ⟨%h, %hh, Hop, Hpu, Hrows, #Hsi, #Hkp, Hq⟩
  obtain ⟨hw, hok, hia, hca⟩ := hh
  imod walU_handle_md h.toWalA γw h _ $$ Hsi Hnc Hq Hw with ⟨%hmd, Hnc, Hq, Hw⟩
  ihave #Hao : (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
      WalFs.walAreaOk walCodec walSrvMr h.R h.jr h.r) $$ [Hop]
  · iunfold storage.walOpen at Hop
    icases Hop with ⟨-, #Hao, -⟩
    iexact Hao
  imodintro
  iframe Hnc Hw
  iexists h
  have hok' := hok
  obtain ⟨hdir, -, jd, hjd⟩ := hok'
  isplitl [Hop Hpu]
  · iapply wal.bootOkL_intro
    iframe Hop Hpu
    isplitr
    · ipureintro; exact hw
    isplitr
    · ipureintro; rfl
    isplitr
    · iunfold walMetaIs; ipureintro; exact hmd
    isplitr
    · ipureintro; exact hdir.trans hwd.symm
    ipureintro
    refine ⟨⟨jd, hdd ▸ hjd⟩, ?_, isUnder_of_inAreaU hia, hsw⟩
    rw [hdd]
    exact (ℓ.dd_ne h.r (hdir ▸ hia))
  isplitl [Hrows]
  · iapply walAreaHeld_intro h.toWalA 1 hia hca
    iframe Hao Hrows
  isplitl [Hq]
  · iunfold walHistLendU
    iframe Hq Hsi Hkp
    ipureintro; exact hok
  · iunfold walHandleHoU
    iexists h
    iframe Hsi
    ipureintro; exact ⟨hw, hok⟩

end rows

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
