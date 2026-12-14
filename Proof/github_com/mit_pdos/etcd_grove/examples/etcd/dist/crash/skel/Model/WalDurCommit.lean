/- Lean-first (no Rocq counterpart).

**The WAL's durable commit is at least `j`** (I-W; raftcrash, 2026-12-11, for kveq's joint slice `WDOk`, ledger at
`kveq-data` 5e92a9c4df): every read-back state at or after the synced mark has commit at least `j`, so a crash, which
keeps a prefix at least the synced one (`walAbsCrashG`), reads back a hard state whose commit is at least `j`. Minted
from the live WAL's `walCommitLb` once the `Ready` carrying it is synced (`<-apply.notifyc`, before a received image's
rename), and at boot from the opened WAL; kept by the WAL's steps (raft's `Save` never lowers the commit) and by a
crash. Only meaningful at a synced mark `m ≥ 1` (at `m = 0` it constrains every read, a blank first one included).

Defs tier: one definition. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Base

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

section durCommit
variable {P : Params}

/-- **The WAL's durable commit is at least `j`** (see the module's docstring). -/
def walDurCommitGe (w : WalAbsG P.Md (RS P)) (j : Nat) : Prop :=
  ∀ md H m, w = .made md H m → ∀ i (h : i < H.length), m ≤ i + 1 → j ≤ (H[i]'h).commit

end durCommit

end Perennial.EtcdGrove.Skel.Model
