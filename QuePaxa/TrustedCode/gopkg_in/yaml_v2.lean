/-
Trusted code for `gopkg.in/yaml.v2` (v2.4.0, names only otherwise), in namespace `gopkg_in.yaml_v2` like the generated package
(`QuePaxa/Code/gopkg_in/yaml_v2.toml`): its `init` functions, as `opaque` bodies (etcd-grove#94, the init-pin batch, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace gopkg_in.yaml_v2

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `resolve.go:20`'s `init` (the package's only one): stores into `resolveTable` (a 256-byte slice,
`make([]byte, 256)`) at constant indices below 128 (`'+'`, `'-'`, digits, `"yYnNtTfFoO~"`, `'.'`), then
fills `resolveMap` (a map made by its initializer) from a constant table. Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`QuePaxa/Proof/gopkg_in/yaml_v2/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_0_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«0»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end gopkg_in.yaml_v2

end Perennial
