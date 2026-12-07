/-
**A log whose revisions have at most `n` changes each** (#81, the Watch reply bound, 2026-12-06; plan
`grpc/s14w/WATCH-PLAN.md` §3 (a)). Lean-first (no Rocq counterpart). Pure.

**A log whose revisions put at most `R` value bytes each** (`LogValsLe`; #81, option (B) of the Watch reply bound,
step B1, 2026-12-06; plan `grpc/s14p/B-PLAN.md` §3.7): the sum of a revision's put values (`Change.putLen`; a
delete's is `0`), the budget `processInternalRaftRequestOnce`'s `MaxRequestBytes` check gives a committed request.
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

/-- The bytes a change's value takes: a put's value, none for a delete. -/
def Change.putLen : Change → Nat
  | .put _ v _ => v.length
  | .del _ => 0

/-- **Every revision of `L` puts values of at most `R` bytes in total.** -/
def LogValsLe (R : Nat) (log : Log) : Prop := ∀ cs ∈ log, (cs.map Change.putLen).sum ≤ R

end mvcc
end EtcdGrove
end Perennial
