/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt's WAL helper; branch `robust-m4-bt-wal2/2026-12-09`, not for landing).** The restart
store's instance of CORE's generic WAL lens (`bootRestartG.lens`, `BootRestartG.lean`): `Wt := walRWQ γw γk γhw`,
`RowsT := walClosedRows a`, `RowsP := True`, `Sl :=` the store with the area's invariants `walAreaInv a`, phases `o0 = o` (undropped) and `o1 = o.drop`, the
member and cluster ids the pinned `o.ic`.

- `walClosed_newestPair`: the files' newest valid snapshot pair, at cut `0`, is `σ`'s base (`hnp`; the pure core of
  `wal.ValidSnapshotEntries.specFilesR_of_spec`).
- `walRestartPostH`: what the handle step leaves of the store for the caller (`PostH`): the handle chosen, the store at
  `walRep h`, the caller's half at the dropped abstract state, the reopened WAL's history `walHistH`.
- `bootRestartG.lens_storeR`: the lens, from `walStoreR_lentQ` (S0 reshape R3), `walClosedRows_at`, `walClosedRows_unlF`,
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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hfc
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

end lens

end Robust
end EtcdGrove
end Perennial
