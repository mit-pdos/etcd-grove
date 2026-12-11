/- Lean-first (no Rocq counterpart).

# (1′) The definitions of `WalBootSaved.lean` (d4 hSC, boot1p, 2026-12-11), below `InvWalCrash.lean`, whose body keeps
`walBootSavedFrom` (the lemmas are `WalBootSaved.lean`'s).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalHist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **`H` holds a `Save` record** (of any hard state, any entries). -/
def walHasSave (H : WalHist) : Prop := ∃ (h : HardStateM) (es : List EntryM), WalOpG.save h es ∈ H

/-- **Every prefix of `H` holding a `Save` has its last saved hard state's commit at least `b`** (see the file
header). -/
def walBootSaved (b : Nat) (H : WalHist) : Prop :=
  ∀ j, j ≤ H.length → walHasSave (H.take j) → b ≤ uint.nat (walLastHS (H.take j)).Commit'

/-- **`walBootSaved` for the prefixes a crash may keep** (from the synced mark `n` on): what `rnDurInvK`'s body keeps
(a restart allocates it at `n = |Hs|` from the read alone, `walBootSavedFrom_restart`). -/
def walBootSavedFrom (b n : Nat) (H : WalHist) : Prop :=
  ∀ j, n ≤ j → j ≤ H.length → walHasSave (H.take j) → b ≤ uint.nat (walLastHS (H.take j)).Commit'

end pure

end EtcdGrove
end Perennial

end
