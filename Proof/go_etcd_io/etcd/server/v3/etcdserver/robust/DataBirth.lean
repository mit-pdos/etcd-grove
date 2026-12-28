/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M5 first-start item; branch `robust-birth/2026-12-09`, not for landing).** The data store's
birth at a first start, `moved → run true` (ledger "#92 H7-birth: the first generation's take token in the pre-birth
arms"; SCAFFOLD's M5/first-start row "the first generation's take token").

The data side does nothing in Go at the birth: it is a ghost step of the member's birth, at the first synced non-blank
`Save` (raftNode.start's first `r.storage.Save`, the WAL's `sync`, where `walFresh_birth` fires; F12's birth point,
#92 7562627096). That step (unwritten) opens `memberInvR`'s not-born arm at `.pending md`, whose `phaseOk` gives the
member's `dataFresh` half at `.stage D` with `dbLive D`, and closes it at the born arm with `walSaved md ∗ dataBorn`;
`dataStore_birth` is its data part. Before it the backend is open since `NewServer`'s bootstrap (`.moved`).

The first generation's take token `γtk` ((β′)): the pre-birth arms hold it whole at `(none, 0, none)` (`dataTakeFree g
0`, both halves; the `.first` allocator allocates it, `dataTakeFirst_alloc`), with the empty live-take registry
(`dataLiveReg g 0 none`, liveinst T1); the birth puts one half and the registry in the born floor `dataFloorT c cl g 0`
(`dataFloorA_T`, `x = x0 = 0`) and hands the other to code: a first start takes no revival snapshot, but the half is
code's ceiling for a live take (liveinst T1, D-T1.4′).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section birth
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The first generation's take token** (the `.first` allocator's piece, `I_comp_boot_fresh`): a fresh `γtk` at
`(none, 0, none)` in two halves, i.e. `dataTakeFree g 0 ∗ dataTakeFree g 0` at any `g` with `g.γtk = γtk`. -/
theorem dataTakeFirst_alloc :
    ⊢ |==> ∃ γtk : GName,
      dghostVar (GF := GF) γtk (DFrac.own (1 : Qp).half) ((none, 0, none) : DataTk) ∗
      dghostVar γtk (DFrac.own (1 : Qp).half) ((none, 0, none) : DataTk) := by
  imod dghostVar_alloc (GF := GF) ((none, 0, none) : DataTk) with ⟨%γtk, Ht⟩
  imodintro
  iexists γtk
  iapply dghostVar_split γtk ((none, 0, none) : DataTk) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact Ht

end birth

end Robust
end EtcdGrove
end Perennial

end
