/- Lean-first (no Rocq counterpart).

**The restart's WAL store** (raftcrash piece 4, v3; ledger 2de0ebc413a and its amendment dc289cfaa8d; I-W). This is the
sibling of m1's fresh-path store (`m1/WalU.lean`, which is unchanged). It holds the WAL of a member booted at an image
from `walOpen` (the WAL found at rest with a `Save`) until raft's `RestartNode` (`bootstrap.go:675`) takes the history.
It shares m1's definitions where they mean the same thing:
- the auxiliary names: the `Aux` layout of `γw`, so the store's handed bit is the facade's `WH = walHandedU γw`;
- the at-rest WAL: `walRestRep`'s saved arm is the closed arm, and `walRestW` is the crash's output;
- the lent marker `walLentAt` (`walLentImgK`, piece 3).

Its representation (`walRepRS`) is one of:
- **closed**: `walRestRep`'s saved arm, the files at rest, before `wal.Open` (`bootstrap.go:848`);
- **open at restart**: the WAL open as `h` from `openWALFromSnapshot` (`walReopened`, as a history) until `RestartNode`:
  its history authority `walHistH h Hs true`, synced to `m0`, with the abstract state recomputed from the history
  (`walAbsOfHist h.md Hs m0`; crash-dev v2: no second copy). C12's catch-up writes are the store's steps
  (ledger 2de0ebc413a, item 4).

After `RestartNode` the store is **lent** (`storeLentR`): raft's durable invariant `rnDurInvK` holds the history and the
abstract state's ghost variable whole (`rnDurK_allocH.law`). The store keeps the lent marker `walLentAt` and the
area's crash token, which is what the lent crash `walKeep_crashK_img` needs (`walLentImgK`).

Defs tier: definitions only.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepImg

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walLentAt walOkFrom)
open WalU (auxOf HandV walRestRep)

section reps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **Whether the WAL has a `Save` that wrote something** (an image's WAL: `walOpen`'s premise `¬ allBlank`): the
abstract state is made, with a non-empty history. -/
def walSavedAbs : WalAbs → Prop
  | .made _ (_ :: _) _ => True
  | _ => False

/-- **The restart store's representation** (I-W; see the module's docstring), at the handed bit `c`:
- closed (`c = none`): `walRestRep a w`, the files at rest, at a saved `w`;
- open at restart (`c` names the open WAL `h`): the history authority `walHistH h Hs true`, synced to `m0 ≥ 1`, each
  prefix from `m0` on a crash may keep well formed (`walOkFrom`), and `w` the state recomputed from it. -/
def walRepRS (a : WalA GF) (c : HandV) (w : WalAbs) : IProp GF :=
  iprop((⌜c = none ∧ walSavedAbs w⌝ ∗ walRestRep a w) ∨
    (∃ (h : WalH GF) (Hs : WalHist) (m0 : Nat),
      ⌜c = some (h.γ.inc, h.γh, h.md) ∧ h.toWalA = a ∧ 1 ≤ m0 ∧ m0 ≤ Hs.length ∧ walOkFrom m0 Hs ∧
        w = walAbsOfHist h.md Hs m0⌝ ∗
      walHistH h Hs true ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc m0)))

/-- **The restart store's core** (I-W): the store's half of the abstract state `w`, its representation, the area's
crash token, and the handed bit's half (the facade's `WH` is a quarter of the other half, `walHandedU`). -/
def storeCoreR (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (w : WalAbs) (c : HandV), walAbsU (GF := GF) γw (1 : Qp).half w ∗ walRepRS a c w ∗ WalFs.walCrashTok ∗
    ghostVar (auxOf γw).2.2.1 (1 : Qp).half c)

/-- **The restart store lent to raft** (I-W, I-R; `RestartNode`, `bootstrap.go:675`): raft's durable invariant holds
the open WAL `h`'s history and the abstract state's ghost variable whole. The store keeps the lent marker at the
synced mark `m ≥ 1` (`walLentAt`, as `walLentImgK`), the area's crash token, and the handed bit's half at `h`. -/
def storeLentR (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (m : Nat), walLentAt h h.md m ∗ WalFs.walCrashTok ∗
    ghostVar (auxOf γw).2.2.1 (1 : Qp).half (some (h.γ.inc, h.γh, h.md) : HandV) ∗ ⌜h.toWalA = a ∧ 1 ≤ m⌝)

/-- The restart store's namespace (disjoint from m1's `walStoreUN`, `memberUN`, `freshCellN`). -/
abbrev walStoreRN : Namespace := nroot .@ "etcdWalStoreR"

/-- **I-W at a restart: the restart store's invariant** (see the module's docstring). Its body is the core (closed or
open at restart) or lent; after a crash, the crash token `(auxOf γw).1` (the keep's `tokW`). -/
def storeInvR (a : WalA GF) (γw : GName) : IProp GF :=
  inv walStoreRN iprop(storeCoreR a γw ∨ storeLentR a γw ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1)

instance storeInvR_persistent (a : WalA GF) (γw : GName) : Persistent (storeInvR a γw) := by
  unfold storeInvR; infer_instance

end reps

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
