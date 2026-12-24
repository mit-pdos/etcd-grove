/-
`netutil.GetDefaultHost()` (`pkg/netutil/routes_linux.go:32-60`): the host address of the machine's default route.
Lean-first (real start-up, 2026-12-24, `notes/real-startup-plan.md`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`GetDefaultHost()` returns some string and some error.**

**Nobody has proved this.** The function is translated names-only: its body reads the kernel's routing table over a
netlink socket (`syscall.NetlinkRIB`), of which this repository has no model. It is not an axiom either: the
initialization theorems of `embed` (whose `init()` calls it) and of the packages that import `embed` take it as an
explicit hypothesis, `hhost`. -/
abbrev netutil.GetDefaultHost.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil }}
    (App (Val (@! netutil.GetDefaultHost)) (Val #()))
  {{ (h : GoString) (e : GoInterface), RET (PairV #h #e); True }}

end spec

end EtcdGrove
end Perennial
