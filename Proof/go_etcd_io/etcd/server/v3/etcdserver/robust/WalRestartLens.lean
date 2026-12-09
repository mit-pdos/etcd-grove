/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt's WAL helper; branch `robust-m4-bt-wal2/2026-12-09`, not for landing).** The restart
store's instance of CORE's generic WAL lens (`bootRestartG.lens`, `BootRestartG.lean`): `Wt := walRW γw γk γhw`,
`RowsT := walClosedRows a`, `RowsP := True`, `Sl :=` the store with the area's invariants `walAreaInv a` and a persistent extra `Sx` (the caller's: e.g. the not-torn fact `walNotTorn a o.iw`, WAL3 round 2), phases `o0 = o` (undropped) and `o1 = o.drop`, the
member and cluster ids the pinned `o.ic`.

- `walClosed_newestPair`: the files' newest valid snapshot pair, at cut `0`, is `σ`'s base (`hnp`; the pure core of
  `wal.ValidSnapshotEntries.specFilesR_of_spec`).
- `walRestartPostH`: what the handle step leaves of the store for the caller (`PostH`): the handle chosen, the store at
  `walRep h`, the caller's half at the dropped abstract state, the reopened WAL's history `walHistH`.
- `bootRestartG.lens_storeR`: the lens, from `walStoreR_lent`, `walClosedRows_at`, `walClosedRows_unlF`,
  `walClosedRows_drop` and `walStoreR_openStep`, at `PostW := bootWalPostG … (walRestartPostH …)`.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartProbes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The files' newest valid snapshot pair is `σ`'s base** (`bootRestartG.lens`'s `hnp`), at cut `0`. -/
theorem walClosed_newestPair {id cid : w64} {σ : StorContents} {Hs : WalHist} {d : WalDur}
    (h : walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) :
    some (basePair σ) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) := by
  obtain ⟨hfc, hcut, -⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfc
  cases hsn : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
  | none =>
    exfalso
    rw [walNewestPair_none, hcut] at hsn
    simp [walValidSnaps] at hsn
  | some s =>
    have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsn.symm⟩ hcut
    unfold basePair; rw [hb]

end pure

section lens
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- **What the handle step leaves of the restart's store for the caller** (`bootWalPostG`'s `PostH`): the handle `h`
chosen (`walHdlS`) at the pinned incarnation and metadata, the store at `walRep h`, the caller's half at the dropped
abstract state, the reopened WAL's history (walarm step 2: the caller hands it to raft), and the run's `srvWalKeep h`
(P-C3: the area's crash token, handed over from the closed rows, with the area's invariants). -/
def walRestartPostH (X : WalAbs → IProp GF) (γw γhw : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta) (h : WalH GF) : IProp GF :=
  iprop(walHdlS γhw h ∗ ⌜h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗
    walHistH h (walRestartHist o.Hs) true ∗ srvWalKeep h)

/-- **The restart store's instance of `bootRestartG.lens`** at the undropped closed phase `o` (`o.w` a saved WAL,
`o.dr = false`), its history's read `σ` with a positive commit (`0 < σ.commit`, the restart contract's
`0 < bootLen ≤ σ.commit`) and `walReadFacts σ`. -/
theorem bootRestartG.lens_storeR (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (hX : walDropStable X) (γw γk γhw : GName) (tok : IProp GF)
    [Timeless tok] (Sx : IProp GF) [Persistent Sx]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) (hc : 0 < σ.commit)
    (hrf : walReadFacts σ) (hdir : a.dir = cfg.DedicatedWALDir') :
    bootRestartG.lens (GF := GF) (hG := hG) walStoreN (walRW γw γk γhw) (walClosedRowsX a X) (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) tok ∗
        walAreaInv a ∗ Sx) a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop
      (bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostH X γw γhw tok o md)) where
  hlent := by iintro ⟨#Hst, -⟩; iapply walStoreR_lent a X γw γk γhw tok $$ Hst
  hNk := walStoreN_sub_walAuMask
  hrowAt := walClosedRowsX_at a X o σ hσ hc
  hrow := walClosedRowsX_unlF a X o σ hdr hσ
  ho := trivial
  hdrop := walClosedRowsX_drop a X hX o hdr
  hPd := by iintro Hp; iexact Hp
  hnp := fun _ hd => walClosed_newestPair hd
  hstep := by
    intro w qp
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iintro ⟨⟨#Hst0, #Hai0, -⟩, Hpre⟩
    imod walStoreR_openStep hStep cfg a X γw γk γhw tok o σ md c H m ho hσ hrf hdir w qp $$ [Hpre]
      with ⟨Hnc, Hp, Hrest⟩
    · isplitr
      · iframe Hst0 Hai0
      iexact Hpre
    iunfold walOpenPost at Hp
    icases Hp with ⟨%h, %σ', #HS, %hh, Hst, Hg, HH, Hkeep, Hok⟩
    obtain ⟨ha, hinc, hmd, hmd', hσ'⟩ := hh
    have he : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
    subst he
    imodintro
    iframe Hnc Hrest
    unfold bootWalPostG walRestartPostH
    iexists h
    iframe Hok HS Hst Hg HH Hkeep
    ipureintro
    exact ⟨ha, hinc, hmd, hmd'⟩

end lens

end Robust
end EtcdGrove
end Perennial
