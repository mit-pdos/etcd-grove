/- Lean-first (no Rocq counterpart).

# The run's keep slot's accessor at a restart's WAL steps (#92 (C), route (ii); E OK #92 7615988469)

The restart's twin of `BtFCreateC.lean`'s `btfSlotAcc`. Between the first open (`bootstrap.go:108`,
`bootstrapWALFromSnapshot`, etcd fork `ffcd2bf6`) and `newRaftNode` (`:670-676`), the WAL's history lives in the
crash-stable `brHInv` (`BrHist.lean`), held by the slot's arm (ii) (`compArmII`'s opened arm), and code keeps the
history ghost's other half `brHView`. Code reaches the slot through `brSlotAcc`, at a stage `Br` of the
provider's choice (S0: its half of the phase and of `s0BrN`'s ghost). The slot's namespace `Ns` is a parameter, so
the server-level contract names no S0 namespace.

The four steps:
* **open**: at the first open's handle step (`walStoreR_handle`), the slot's quarter of the first one-shot. The slot
  takes back the shot, the run's WAL keep, the opened history `Hs0` (read as the boot's `Ho`), its synced mark at
  `|Hs0|` and its crash facts. The provider allocates `brHInv` at its raft state, tying the full history to its own
  crash image. Code gets the view at `(Hs0, |Hs0|)`.
* **settle**: when catch-up does not reopen (case (A), or nothing to catch up), the second one-shot is shot at the
  same handle (`walRestartPostR(A)_settle`), with the slot's quarter of it.
* **close**: case (B)'s `Close(.shared)` after its `Sync` (`bootstrap.go:812-817`). The history comes out of `brHN`
  (the arm's token takes its place), synced to its end (code's mark), and the arm moves to the Close-to-reopen
  window at `Hs` (`walClosedAt`, `walHistH_closedAt`). Code holds the history for `Close`.
* **reopen**: case (B)'s reopen shot (`walStoreR_reopenStep`), the slot's quarter of the second one-shot and the
  closed handle's keep; `brHInv` re-allocated at the reopened handle, with its keep.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BrHist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.raft.v3.DurableLogView
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The WAL `h`'s records synced up to `m` (`brHBody`'s mark, at the handle's own share). -/
abbrev brSyncedLb (h : WalH GF) (m : Nat) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m

/-- (#92 (C) K2, E OK #92 7616850091) **Raft's durable log view at `S`** (persistent): the part of
`raftState_logViewE`'s post code needs to extend the history's tie at catch-up's records (its `Pairwise` conjunct
dropped): raft's committed log through `S.commit` is a committed-log lower bound. -/
def brSView (cl : Cluster) (S : RaftState) : IProp GF :=
  iprop(∃ fp : List EntryM, ⌜FullOk S.base fp ∧ PlogWf S.base S.ents ∧ uint.nat S.commit ≤ (fp ++ S.ents).length⌝ ∗
    isCommittedLogLb cl (strip ((fp ++ S.ents).take (uint.nat S.commit))))

instance brSView_persistent (cl : Cluster) (S : RaftState) : Persistent (brSView (GF := GF) cl S) := by
  unfold brSView; infer_instance

instance brSView_timeless (cl : Cluster) (S : RaftState) : Timeless (brSView (GF := GF) cl S) := by
  unfold brSView; infer_instance

/-- (#92 (C), E OK #92 7616905037) **What catch-up's records need, beyond the restart contract's pre, to extend the
history's tie in `brHN`**: case (B)'s snapshot record (`bootstrap.go:801`, at the backend's index `i`, its term `t`, the
members' conf state `cs`) is valid. Its premise names case (B)'s branch (the backend ahead, `(i, t)` not in the WAL's
log). The rest of `bootFixOf_catchupA/B`'s premises come from the pre's `srvCIPair`, the kit's `□ srvRtCert` and
`brSlotAcc`'s (open) (`brSView`, the read's crash image). Open under (1′) (`bootLen ≤ c0`, hsc-laws Q3). -/
def brRecTie (cl : Cluster) (σ : StorContents) (i t : w64) (D : backend.Data) : IProp GF :=
  iprop(□ ∀ cs : ConfStateM, ⌜σ.commit < uint.nat i ∧ ¬ catchUpInLogσ σ (uint.nat i) t ∧ v3ConfStateIs D cs⌝ -∗
    snapshotValid cl (SnapshotM.mk [] (catchUpMeta cs i t)))

instance brRecTie_persistent (cl : Cluster) (σ : StorContents) (i t : w64) (D : backend.Data) :
    Persistent (brRecTie (GF := GF) cl σ i t D) := by
  unfold brRecTie; infer_instance

/-- (#92 (C), E OK 7615988469) **The run's keep slot's accessor at a restart's WAL steps** (the file header). The
contract its provider (S0's `s0SrvK` with the stage `s0Br`, `s0_brSlotAcc`) must meet, four persistent laws. Each
law opens the slot (`Ns`, inside any mask `E` holding it), given `notCrashed` (to refute the slot's crashed side)
and giving it back:
* (open) from the stage `.closed` (inside a mask holding raft's cluster namespace beside the slot's): the quarter `walHdlQ γhw`. Back: at a handle `h` of the area `a`, the shot, the
  keep, the history `Hs0` (read as `Ho`, the boot's read history), its synced mark at `|Hs0|` and its crash facts
  from it on, and a later credit (raft's state is under the slot's later). Out: the stage `.opened γH`, code's view
  `(Hs0, |Hs0|)` and (K2, E OK #92 7616850091) the history's invariant at the slot's raft state `S`, raft's durable log
  view `brSView cl S` and the read's crash image at `S` (what catch-up's record steps open and extend the tie from).
* (settle) from `.opened γH`, the first one-shot at `h` and code's half of the second (given back): the quarter
  `walHdlQ γhw2`. Back: its shot at the same `h`.
* (close) from `.opened γH`, code's view `(Hs, m0)`, the first one-shot at `h`, code's half of the second (given back),
  the history synced to its end and a later credit (to open `brHN` from under the slot's later), inside a mask holding
  `brHN` beside the slot: the history `walHistH h Hs true`, and the stage `.shut Hs`.
* (reopen) from `.shut Hs` and a later credit (the keep is under the slot's later): the quarter `walHdlQ γhw2` and the closed handle `h0`'s keep (the reopen step,
  `walStoreR_reopenStep`, takes it: the area's crash token moves into the reopened handle's keep). Back: at the reopened handle `h`, the second one-shot's shot,
  the keep, the reopened history `Hs0` (read as `Hs`), synced to its end, its crash facts. Out: `.opened γH`, code's
  view `(Hs0, |Hs0|)`, the invariant at `S` and `brSView cl S` (K2). -/
abbrev brSlotAcc (cl : Cluster) (Ns : Namespace) (a : WalA GF) (γhw γhw2 : GName) (Ho : WalHist) (Br : BrSt → IProp GF) :
    IProp GF :=
  iprop(
    -- (open) the first open's shot (`walStoreR_handle`)
    (□ ∀ E : CoPset, ⌜↑Ns ⊆ E ∧ ↑srvClusterN ⊆ E \ ↑Ns⌝ -∗ Br .closed -∗ £ 1 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={E, E \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw ∗
        ∀ (h : WalH GF) (Hs0 : WalHist),
          ⌜h.toWalA = a ∧ walRead Hs0 = walRead Ho ∧ walOkFrom Hs0.length Hs0⌝ -∗
          walHdlS γhw h -∗ srvWalKeep h -∗ walHistH h Hs0 true -∗ brSyncedLb h Hs0.length ={E \ ↑Ns, E}=∗
          ∃ γH : GName, Br (.opened γH) ∗ brHView γH Hs0 Hs0.length ∗
            ∃ (S : RaftState) (γtk : GName) (σ0 : StorContents), ⌜walRead Hs0 = some σ0⌝ ∗
              brHInv cl S h γH γtk ∗ brSView cl S ∗ wal.crashImageR cl S σ0) ∗
    -- (settle) the second one-shot at the same handle (`walRestartPostR(A)_settle`)
    (□ ∀ (E : CoPset) (h : WalH GF) (γH : GName), ⌜↑Ns ⊆ E ∧ h.toWalA = a⌝ -∗ Br (.opened γH) -∗
      walHdlS γhw h -∗ walHdlP γhw2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={E, E \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlP γhw2 ∗ walHdlQ γhw2 ∗
        (walHdlS γhw2 h ={E \ ↑Ns, E}=∗ Br (.opened γH))) ∗
    -- (close) case (B)'s `Close`, after its `Sync`
    (□ ∀ (E : CoPset) (h : WalH GF) (γH : GName) (Hs : WalHist) (m0 : Nat),
      ⌜↑Ns ⊆ E ∧ ↑brHN ⊆ E \ ↑Ns ∧ h.toWalA = a⌝ -∗ Br (.opened γH) -∗ brHView γH Hs m0 -∗ walHdlS γhw h -∗
      walHdlP γhw2 -∗ brSyncedLb h Hs.length -∗ £ 1 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlP γhw2 ∗ walHistH h Hs true ∗ Br (.shut Hs)) ∗
    -- (reopen) case (B)'s reopen shot (`walStoreR_reopenStep`)
    (□ ∀ (E : CoPset) (Hs : WalHist), ⌜↑Ns ⊆ E ∧ ↑srvClusterN ⊆ E \ ↑Ns⌝ -∗ Br (.shut Hs) -∗ £ 1 -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={E, E \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw2 ∗
        (∃ h0 : WalH GF, ⌜h0.toWalA = a⌝ ∗ walHdlS γhw h0 ∗ srvWalKeep h0) ∗
        ∀ (h : WalH GF) (Hs0 : WalHist),
          ⌜h.toWalA = a ∧ walRead Hs0 = walRead Hs ∧ walOkFrom Hs0.length Hs0⌝ -∗
          walHdlS γhw2 h -∗ srvWalKeep h -∗ walHistH h Hs0 true -∗ brSyncedLb h Hs0.length ={E \ ↑Ns, E}=∗
          ∃ γH : GName, Br (.opened γH) ∗ brHView γH Hs0 Hs0.length ∗
            ∃ (S : RaftState) (γtk : GName), brHInv cl S h γH γtk ∗ brSView cl S))

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial
