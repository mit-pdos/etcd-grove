/- Lean-first (no Rocq counterpart).

**Milestone 1, the stores at rest across a crash** (rows C8/D8, `BootRest.restTransfer` at the facade's realization;
etcd-grove-d4 hSC, WAL r5, 2026-12-11; I-W, I-B, I-F). A member whose server is not running has its WAL closed and
at rest (`walRestRep`: none, created and unsaved, `wal.go:131-287`, or with `Save`s, synced) and its data directory idle
(`RestDU`). One crash of the file system is split between the two: the WAL area's (`WalU.walU_crashArea`, with the
closed WAL's representation crashing to itself, `walRestRep_crash` and `walAbsCrash_of_rest`), whose leftover `dataIn` is the data
directory's input to its rest crash (`restDU_crash`, row D8). No later credit.

The statement is `BootRest.restTransfer`'s with the three premises of the WAL r5 finding (accepted by the hSC lead
2026-12-11; our spec gaps, not etcd's): the old generation's `crashed` (the WAL area's invariant,
`WalFs.walInv`, `wal/Inv.lean:3589`, gives its contents up only against `crashed ∗ walCrashTok`, `walInv_crash`,
`wal/Crash.lean:301`), the crash premise W1 (`walInv_crash`'s `hQ`; `etcdCQ`'s second half), and the at-rest
generation `L0` being the crashing `L` in the deployment's Go context, `atCtx L` (the rest predicates hold `L0`'s
names), and the next generation `L'` in that context (the WAL area's crash gives its rest there).

Defs tier: lemmas over the stores' realizations; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayoutFits

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section rest

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]
  (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
  (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (p : BackendPU etcdDistGF) (lim : w64) (X : MemberExtra etcdDistGF)

/-- A well-formed deployment's member names fit (`typed.maxNameLen`; past the end the name is empty). -/
theorem memberNameD_len (hD : d.WellFormed) : (memberNameD d i).length ≤ 200 := by
  obtain ⟨-, -, -, -, hnames⟩ := hD.members
  unfold memberNameD
  rw [List.getD_eq_getElem?_getD]
  cases hm : d.members[i]? with
  | none => simp
  | some m =>
    have := hnames m (List.mem_of_getElem? hm)
    unfold typed.maxNameLen at this
    simpa using this

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
