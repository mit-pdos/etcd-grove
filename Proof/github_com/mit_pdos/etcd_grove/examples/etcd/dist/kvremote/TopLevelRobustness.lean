/- Lean-first (no Rocq counterpart).

# `etcd/dist/kvremote`: M1, `etcd_kv_safe_nocrash` (`notes/etcd-dist-plan.md` §11.3 step 6, §21)

- `etcd_kv_safe_nocrash_of_full`: the full statement `etcd_robust_nocrash.direct` implies M1's
  `etcd_kv_safe_nocrash.spec`. This checks that M1 is the full statement with one premise added.
- `etcd_kv_safe_nocrash`: M1, from the crash proof (`KvSafeOfLinked.lean`). **A proposal, not approved** (2026-12-26): until then it had a proof with no crash,
  `etcdKvBootNC_holds`, whose members' boot covers no branch that runs etcd's own main.

**On this branch `etcd_kv_safe_nocrash` is not proved, and this file does not build.** Its proof is `etcd_kv_safe_nocrash_of`, at two laws that nobody has
proved: `distDefaultHost.law` and `Skel.distMainBranch.law`. The names below for their proofs do not exist.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DirectStatements
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.KvSafeOfLinked

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdNetExts_hasClock

/-- **M1 is the full statement with one more premise**: `etcd_safe_nocrash` implies
`etcd_kv_safe_nocrash`. The proof applies the full statement to M1's arguments and drops the scope, so it
fails to compile if the two statements differ in anything but `Hscope`. -/
theorem etcd_kv_safe_nocrash_of_full (H : etcd_robust_nocrash.direct) : etcd_kv_safe_nocrash.spec := by
  intro _ _ _ _ _ d _Hscope boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  exact H d boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux

/-- **M1: `etcd_kv_safe_nocrash`** (`notes/etcd-dist-plan.md` §11.3, §21). -/
theorem etcd_kv_safe_nocrash : etcd_kv_safe_nocrash.spec :=
  etcd_kv_safe_nocrash_of distDefaultHost_law_holds Skel.distMainBranch_law_holds

#print axioms etcd_kv_safe_nocrash

end etcd_dist
end EtcdGrove
end Perennial
