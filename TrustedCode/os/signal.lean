/-
Trusted code for `os/signal`, in namespace `os.signal` like the generated package
(`Code/os/signal.toml`, project dist-std): `Notify`, which the kits' trust-boundary axioms speak of,
as an `opaque` body (etcd-grove#94 N10, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace os.signal

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `signal.go:126` (go1.27.3) `func Notify(c chan<- os.Signal, sig ...os.Signal)`: panics on a nil
`c`; under `handlers`' lock records `c` for each signal of `sig` (every signal if `sig` is empty) and
enables it in the runtime (`watchSignalLoopOnce` starts the loop). Goose `trusted`: an `opaque`
body, the same in every semantics instance. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom `os.signal.Notify.implOkQuietSigs`/`implOkUsr1Sigs`
(`Proof/os/signal/Notify.lean`). -/
opaque Notify.impl [GooseExts] [GoGlobalContext] : val

end code
end

end os.signal

end Perennial
