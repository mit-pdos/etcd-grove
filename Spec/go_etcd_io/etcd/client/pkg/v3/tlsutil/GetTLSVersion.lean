/-
`tlsutil.GetTLSVersion(version)` (`client/pkg/tlsutil/versions.go:32`). (real start-up, 2026-12-24)
Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/tlsutil/GetTLSVersion.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.tlsutil.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The TLS versions etcd's flags name, as `crypto/tls`'s numbers: `""` is 0 (Go's choice), `"TLS1.2"` 0x0303,
`"TLS1.3"` 0x0304. -/
def tlsutil.versionOf (v : GoString) : Option w16 :=
  if v = go!"" then some (W16 0) else if v = go!"TLS1.2" then some (W16 771)
  else if v = go!"TLS1.3" then some (W16 772) else none

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`tlsutil.GetTLSVersion(v)`**: the version `v` names and no error, or an error. -/
abbrev tlsutil.GetTLSVersion.spec : Prop :=
  ∀ (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.tlsutil.GetTLSVersion)) (Val #v))
  {{ (n : w16) (err : GoInterface), RET (PairV #n #err);
      ⌜match tlsutil.versionOf v with
        | some m => n = m ∧ err = interface.nil
        | none => err ≠ interface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
