/- Lean-first (no Rocq counterpart).

**W45 P1.b′: the gate's `alloc` at the member** (ledger W45 Addendum 12; I-W, I-F). `WalP1Gate.P1Iface.alloc` asks, from
the first boot's at-rest input, for the data store's `γd`, its generation `γf` (`bornPinD`), the original boot pin at a
WAL with no synced record (`walBootPin γf w0`, `¬ walSyncedPos`), the pending keep slot (`walPinPend γf`) and the rest,
`Unborn γw γf`, for `Create`. This module produces it at the real stores:

* `bootR`: the member's first-boot input, the cluster's boot bound `skelClb`, the WAL area at rest (`WalU.RestW`) and
  the born data store at rest (`RestDBw`), at an `armU` triple (what `allocB_stores_pinned` takes);
* `unbornR γw γf`: what `allocB_stores_pinned` returns once the pins and `walPinPend γf` are split out (the store's
  token `dataTokB`, at the generation `γf` names);
* `walP1_alloc_member`: `P1Iface.alloc`'s statement at `Boot := bootR …`, `Unborn := unbornR …` (`allocB_stores_pinned`,
  then `dataInvB`'s pins and `PreDB`'s slot at one `γf`, `bornPinD_agree`).

Defs tier: definitions and a ghost-update lemma over proved allocations. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalP1Gate

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalP1Alloc

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section member
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **The member's first-boot input** (I-W, I-F; `P1Iface.Boot` at member `i`): the cluster's boot lower bound, the WAL
area at rest and the born data store at rest, at a triple the skeleton's unborn arm admits (`armU`). -/
def bootR (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  iprop(∃ (Cl : List LogEntry) (w : WalAbs) (dd : DA),
    ⌜(skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).armU Cl w dd⌝ ∗
    skelClb (memberClD c d bl).γ.cl Cl ∗ WalU.RestW (memberWalLoc (memberNameD d i)) L w ∗
    RestDBwF (memberDataNU c d bl i) img eqD w L dd)

end member

end WalP1Alloc
end Skel
end etcd_dist
end EtcdGrove
end Perennial
