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

/-- (#92 (C), E OK 7615988469) **The run's keep slot's accessor at a restart's WAL steps** (the file header). The
contract its provider (S0's `s0SrvK` with the stage `s0Br`, `s0_brSlotAcc`) must meet, four persistent laws. Each
law opens the slot (`Ns`, inside any mask `E` holding it), given `notCrashed` (to refute the slot's crashed side)
and giving it back:
* (open) from the stage `.closed`: the quarter `walHdlQ γhw`. Back: at a handle `h` of the area `a`, the shot, the
  keep, the history `Hs0` (read as `Ho`, the boot's read history), its synced mark at `|Hs0|` and its crash facts
  from it on. Out: the stage `.opened γH` and code's view `(Hs0, |Hs0|)`.
* (settle) from `.opened γH`, the first one-shot at `h` and code's half of the second (given back): the quarter
  `walHdlQ γhw2`. Back: its shot at the same `h`.
* (close) from `.opened γH`, code's view `(Hs, m0)`, the first one-shot at `h`, code's half of the second (given back),
  the history synced to its end and a later credit (to open `brHN` from under the slot's later), inside a mask holding
  `brHN` beside the slot: the history `walHistH h Hs true`, and the stage `.shut Hs`.
* (reopen) from `.shut Hs` and a later credit (the keep is under the slot's later): the quarter `walHdlQ γhw2` and the closed handle `h0`'s keep (the reopen step,
  `walStoreR_reopenStep`, takes it: the area's crash token moves into the reopened handle's keep). Back: at the reopened handle `h`, the second one-shot's shot,
  the keep, the reopened history `Hs0` (read as `Hs`), synced to its end, its crash facts. Out: `.opened γH` and code's
  view `(Hs0, |Hs0|)`. -/
abbrev brSlotAcc (Ns : Namespace) (a : WalA GF) (γhw γhw2 : GName) (Ho : WalHist) (Br : BrSt → IProp GF) :
    IProp GF :=
  iprop(
    -- (open) the first open's shot (`walStoreR_handle`)
    (□ ∀ E : CoPset, ⌜↑Ns ⊆ E⌝ -∗ Br .closed -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={E, E \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw ∗
        ∀ (h : WalH GF) (Hs0 : WalHist),
          ⌜h.toWalA = a ∧ walRead Hs0 = walRead Ho ∧ walOkFrom Hs0.length Hs0⌝ -∗
          walHdlS γhw h -∗ srvWalKeep h -∗ walHistH h Hs0 true -∗ brSyncedLb h Hs0.length ={E \ ↑Ns, E}=∗
          ∃ γH : GName, Br (.opened γH) ∗ brHView γH Hs0 Hs0.length) ∗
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
    (□ ∀ (E : CoPset) (Hs : WalHist), ⌜↑Ns ⊆ E⌝ -∗ Br (.shut Hs) -∗ £ 1 -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={E, E \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw2 ∗
        (∃ h0 : WalH GF, ⌜h0.toWalA = a⌝ ∗ walHdlS γhw h0 ∗ srvWalKeep h0) ∗
        ∀ (h : WalH GF) (Hs0 : WalHist),
          ⌜h.toWalA = a ∧ walRead Hs0 = walRead Hs ∧ walOkFrom Hs0.length Hs0⌝ -∗
          walHdlS γhw2 h -∗ srvWalKeep h -∗ walHistH h Hs0 true -∗ brSyncedLb h Hs0.length ={E \ ↑Ns, E}=∗
          ∃ γH : GName, Br (.opened γH) ∗ brHView γH Hs0 Hs0.length))

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial
