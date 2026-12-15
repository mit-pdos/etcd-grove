/- The implementation constant for the simple provider's random prefix. -/
module
public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial.go_etcd_io.etcd.server.v3.auth
noncomputable section

variable [GooseExts] [GoGlobalContext]

/-- Pinned by `tokenSimple.TypeAssumptions.ptr_genTokenPrefix_unfold`.
The model for the single assumption about this body is
`Perennial.EtcdGrove.auth.prefix.implOk_witness`. -/
opaque tokenSimple.genTokenPrefix.impl : val

end
end Perennial.go_etcd_io.etcd.server.v3.auth
