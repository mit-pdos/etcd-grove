/-
The multi-member lease example's results (`examples/etcd/leasecatchup/leasecatchup.go`; lease-mono3
step 1, 2026-11-06, `notes/lease-mono3-plan.md`), restated, with the trust base of each printed in
the build log (`#print axioms`). Lean-first (no Rocq counterpart).

* **`leasecatchup_Main`** (`MainLinked.lean`) starts three members in revocable mode and
  grants a lease through member 3. While member 3 is cut off, member 1 processes the fillers.
  If member 3 omits the first lease when it lists the last filler, member 1 grants a new
  lease before confirming that the first is absent there too. The proof rules out a panic
  given package initialization, the cluster start bundle, the main thread token and the
  cluster premises in `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/leasecatchup/Main.lean`.

**The closed theorem retired (2026-11-21, the user's decision D2 of `notes/etcd-unified-scope.md`).**
Its closed theorem `etcd_leasecatchup_safe` (with its `_adequate` and `_robust` forms, `Adequacy.lean`, `PkgTable.lean`, `TopLevelDefs.lean` and the
`TopLevelRobustness.lean` pair) is gone: the one closed etcd theorem `etcd_safe` (`examples/etcd/all`,
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/all/Results.lean`) subsumes it (`notes/etcd-unified-scope.md` §1.3, §4); the function triples here stay.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.MainLinked

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Assumptions]

/-- **`Main` does not panic** (`MainLinked.lean`'s `etcd_leasecatchup.wp_Main`). -/
theorem leasecatchup_Main [HasExt Net.netExt] [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    etcd_leasecatchup.Main.spec (GF := GF) (hG := hG) :=
  etcd_leasecatchup.wp_Main

end results

#print axioms leasecatchup_Main

end EtcdGrove
end Perennial
