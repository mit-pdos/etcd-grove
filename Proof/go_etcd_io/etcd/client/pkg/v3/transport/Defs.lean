/-
The vocabulary of `transport`'s specs (`go.etcd.io/etcd/client/pkg/v3/transport`, names-only).
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.transport

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.client.pkg.v3

section defs
variable [GooseExts]

/-- **`info.Empty()`**: no TLS configuration provider, no certificate and no key file (`client/pkg/transport/listener.go`; `""` as the zero `GoString`), the TLS configuration of a plain-HTTP peer.
(2026-11-25, `notes/axiom-review/transport-emptycn.md`) The client configuration of such an `info`
(`ClientConfig`) loads no certificate: a `tls.Config` with its server name, its CA pool if
`TrustedCAFile` is set, and, with `EmptyCN`, the error of reading the file `""`. With a certificate it
calls `baseConfig`, which reads the files, logs through `info.Logger`, and installs the handshake
callbacks, and `EmptyCN` re-reads the certificate and dereferences `pem.Decode`'s block unchecked
(`issues/etcd-transport-emptycn-cert-reread-panic.md`): a trust-boundary spec covering that path
would have to state what each of these needs.
(pr-nocrash/etcd-22566, 2026-11-28) And no `ConfigProvider` (nil): etcd-io/etcd#22566 adds the field,
and with a provider `ClientConfig`/`ServerConfig` call its methods (the caller's code) instead
(`listener.go`, `if info.ConfigProvider != nil`), so a certificate-free `TLSInfo` no longer
determines the configuration; Go's `Empty()` now checks the provider too
(`info.ConfigProvider == nil && info.CertFile == "" && info.KeyFile == ""`). -/
def transport.tlsEmpty (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) : Prop :=
  info.ConfigProvider' = (zeroValDef : GoInterface) ∧
    info.CertFile' = (zeroValDef : GoString) ∧ info.KeyFile' = (zeroValDef : GoString)

end defs

end EtcdGrove
end Perennial
