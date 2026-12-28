/-
When `clientv3.New` cannot fail (discovery, 2026-12-28). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.v3
public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

namespace Perennial
namespace EtcdGrove

section defs
variable [GooseExts] [GoGlobalContext]

/-- **`clientv3.New(cfg)` cannot fail**, `cfg` a configuration it takes (`clientCfgOkN`: no TLS, plain endpoints): there is no
user name or no password, so no token is fetched and grpc gets no per-RPC credentials, and every byte of the endpoints
is one that `url.Parse` takes in a path (`passthroughByteOk`: an address `a.b.c.d:p` has only those). `New` does not wait for a
connection, so nothing else fails. With credentials it returns the error of `Authenticate`. -/
def clientNewTotal (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) : Prop :=
  (cfg.Username' = [] ∨ cfg.Password' = []) ∧ ∀ e ∈ eps, ∀ b ∈ e, passthroughByteOk b

end defs

end EtcdGrove
end Perennial
