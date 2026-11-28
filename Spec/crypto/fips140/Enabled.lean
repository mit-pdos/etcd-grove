/-
`crypto/fips140.Enabled()` (names-only in Perennial's `crypto/fips140`, which translates only
`Enforced`), go1.27.3's `crypto/fips140/fips140.go`:

```go
func Enabled() bool {
	if fips140.Enabled && !check.Verified {
		panic("crypto/fips140: FIPS 140-3 mode enabled, but integrity check didn't pass")
	}
	return fips140.Enabled
}
```

`fips140.Enabled` is `crypto/internal/fips140`'s variable, which only its initializer writes:
`true` for the settings `on`, `only` and `debug` of `godebug.Value("#fips140")`, unchanged (`false`)
for `off` and `""`, a panic for any other. Under `GodebugFips140Off` (the run's `fips140` setting is
`""` or `off`; Perennial's `TrustedCode/crypto/fips140.lean`, which says why every read of the setting
then returns `""` or `off`), it stays `false`, so `Enabled()` takes no panic branch and returns
`false`. etcd's `membership.computeMemberID` and `RaftCluster.genID` call it to choose SHA-256 over
SHA-1 (etcd-io/etcd#21804). The trust boundary: an axiom, `Proof/crypto/fips140/Enabled.lean`.
-/
module

public import Perennial.Proof.crypto.fips140.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.crypto.fips140.Assumptions]

/-- **`fips140.Enabled()` is `false` when the run's `fips140` GODEBUG setting is unset or `off`**
(see the file header). -/
abbrev crypto.fips140.Enabled.spec : Prop :=
  _root_.Perennial.crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.fips140 }}
    (App (Val (@! _root_.Perennial.crypto.fips140.Enabled)) (Val #()))
  {{ RET #false; True }}

end spec

end EtcdGrove
end Perennial
