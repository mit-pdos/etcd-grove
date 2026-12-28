/-
**`netutil.GetDefaultHost.law` holds** (mainarm, 2026-12-28): from `netutil.GetDefaultHost.wp_proof`, the spec over the trust-boundary axiom
`netutil.GetDefaultHost.implOk` (approved, coordinator-E #102 8093172683; `GetDefaultHost.lean`, review `notes/axiom-review/getdefaulthost/`).
Linking tier: the top-level theorems over both of a member's arms take the law here.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLaw
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-- `netutil.GetDefaultHost.law`, by the package's `wp_proof`. -/
theorem netutil.GetDefaultHost.law_holds : netutil.GetDefaultHost.law :=
  fun {_ _ _ _ _ _ _ _ _} => netutil.GetDefaultHost.wp_proof

end EtcdGrove
end Perennial
