/-
**A log whose revisions have at most `n` changes each** (#81, the Watch reply bound, 2026-12-06; plan
`grpc/s14w/WATCH-PLAN.md` §3 (a)). Lean-first (no Rocq counterpart). Pure.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogIn

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace mvcc

/-- **Every revision of `L` has at most `n` changes.** -/
def LogRevsLe (n : Nat) (L : Log) : Prop := ∀ cs ∈ L, cs.length ≤ n

end mvcc
end EtcdGrove
end Perennial
