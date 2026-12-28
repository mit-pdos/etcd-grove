/-
The trust boundary: `netutil.GetDefaultHost` (`pkg/netutil/routes_linux.go:38`; its body reads the kernel's routes over netlink, which nothing models;
`Code/go_etcd_io/etcd/pkg/v3/netutil.toml`). Lean-first.

The table entry is pinned by the package's `Assumptions` to an `opaque` body (`TrustedCode/`, goose `trusted`): the axiom is
`netutil.GetDefaultHost.implOk`, of that body, with the model witness `netutil.GetDefaultHost.implOk_witness`, and `netutil.GetDefaultHost.wp_proof` is a
theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `netutil.GetDefaultHost.spec` of a body `impl` in place of the table entry. -/
abbrev netutil.GetDefaultHost.implSpec (impl : val) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil }}
    (App (Val impl) (Val #()))
  {{ (h : GoString) (e : GoInterface), RET (PairV #h #e); True }}

include sem in
/-- **Trust boundary**: `GetDefaultHost()`, if it returns, returns some string and some error, and it does not panic. Nothing is said of the two values.

**Assumes** Linux (configuration C, `notes/axiom-review/fs-config/`), and that every datagram on the call's `NETLINK_ROUTE` socket is the kernel's. The Go code
slices the replies without checking them (`routes_linux.go:112`, `:147`, `:239`; `syscall.ParseNetlinkRouteAttr`): the kernel's messages always have a whole
header, padded attributes and a 4-byte `RTA_OIF`, but `syscall.NetlinkRIB` does not check the sender, and another process with `CAP_NET_ADMIN` in the same network
namespace can send a reply that makes the call panic (`nonissues/etcd-netutil-netlink-reply-unchecked.md`; review: `notes/axiom-review/getdefaulthost/README.md`). -/
axiom netutil.GetDefaultHost.implOk [_root_.Perennial.go_etcd_io.etcd.pkg.v3.netutil.Assumptions] :
    netutil.GetDefaultHost.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost.impl

/-- **A model of `GetDefaultHost.impl`**: the body that returns `""` and no error, in every semantics instance. -/
theorem netutil.GetDefaultHost.implOk_witness :
    netutil.GetDefaultHost.implSpec (GF := GF) (hG := hG) (λ: <>, (#(go!"" : GoString), #GoInterface.nil) : val) := by
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

/-- `netutil.GetDefaultHost.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem netutil.GetDefaultHost.wp_proof : netutil.GetDefaultHost.spec (GF := GF) (hG := hG) := by
  unfold netutil.GetDefaultHost.spec
  simp only [func_unfold]
  exact netutil.GetDefaultHost.implOk

end link

end EtcdGrove
end Perennial
