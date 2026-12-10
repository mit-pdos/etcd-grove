/-
The trust boundary: `zap.Logger.Named` (names only in zap's translation, `Code/go_uber_org/zap.toml`). (#85 A11,
2026-12-10, coordinator-E #85 7589287168, option (ii)) Until then the server `Link`'s pending hypothesis
`h_zap_Logger__Named`, with the same statement (`Spec/go_uber_org/zap/Logger__Named.lean`). Why it holds of Go
(zap v1.28.0 `logger.go:154-165`, `:317-320`): `s == ""` returns the logger itself; otherwise `clone := *log`, a copy of
the whole `Logger` struct, whose `name` is set to `s` or `name + "." + s` (`strings.Join`) before it is returned, so the
clone keeps the core, the flags, the hooks and the clock that `zapLoggerOk` names. Not provable over the real code
today: `clone`'s whole-struct load needs all ten fields, and `zapLoggerOk` (`zap.nopLogger`) gives `↦□` of seven
(none for `errorOutput`, `addStack`, `callerSkip`). **Retirement path (i):** `zap.nopLogger` gains those three
fields' `↦□` (`NewNop` owns the whole struct), with the per-axiom polarity walk over the axioms that mention
`zapLoggerOk`; then `Named` is translated and proved. Review: `notes/axiom-review/zap-logger-named.md`.
-/
module

public import Spec.go_uber_org.zap.Logger__Named

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

axiom zap.Logger.Named.wp_proof : zap.Logger.Named.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
