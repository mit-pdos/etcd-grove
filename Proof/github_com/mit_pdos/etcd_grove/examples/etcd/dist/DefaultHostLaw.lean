/- Lean-first (no Rocq counterpart).

**`netutil.GetDefaultHost()` at every boot of the deployment's server program** (proposal, 2026-12-25). The program imports etcd's `main`, so its initializer runs
`embed`'s `init()`, which calls it. Nobody has proved its spec (`Spec/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`), so each boot theorem of the program
takes this law as a named hypothesis `hhost`, those of malformed deployments too: the initializer runs before the program checks the deployment.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue etcdNetExtsC_hasReflect etcdNetExtsC_hasClock
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- `GetDefaultHost.spec` at every generation's heap. -/
abbrev distDefaultHost.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [_sem : go.Semantics] [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF),
    netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, { L with goose_go_local_context := lctx }⟩)

end etcd_dist
end EtcdGrove
end Perennial
