/-
**go-redis's initializer** (`github_com.go_redis.redis.v8` v8.11.5, translated names only: no model here),
in two forms:

* **the trust-boundary axiom `wp_initialize'`** (mit-pdos/etcd-grove#76, the project lead's decision on
  notes/rabia-plain-plan.md §7 Q1, 2026-12-01): when the `fips140` GODEBUG setting is unset or `off`
  (Perennial's opaque `crypto.fips140.godebugFips140`, written out plainly, no intermediate definition),
  the initializer runs and establishes its package fact. Its Go: go-redis's own variable
  initializers (three error values and 47 `var _ I = (*T)(nil)` assertions) never panic, but its
  imports reach `crypto/tls` and with it `crypto/internal/fips140`, whose `init` panics on any
  setting other than `""`, `off`, `on`, `only` or `debug`, and turns on FIPS mode under the last
  three, which the models do not describe; the condition excludes both. Without it the axiom was
  refuted (`notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md`); with it, the author's notes
  for its review are `notes/axiom-review/go-redis-init-fips.md`. Used by rabia (`Rabia/`, whose
  statement takes the condition as its premise and whose generated `Init`s take it as the section
  hypothesis `hfips`: `etc/gen-init.py`'s `FIPS_INITS`).
* **the class `InitHyp`**, the same triple with no condition: quepaxa's premise (still a kit in
  `Dsverify/`, whose statement takes it, at every machine's heap, and whose generated `Init`s take it
  as an instance and call its field `InitHyp.wp_init`; `etc/gen-init.py`'s `DSV_PREMISE_INITS`), until
  quepaxa's statement is written in the axiom's form (#76: the same form as rabia's).
-/
module

public import Proof.github_com.go_redis.redis.v8.Base
public import Proof.runtime.PkgInitExt
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic

namespace github_com.go_redis.redis.v8

/-- **quepaxa's premise** (the file header): `github_com.go_redis.redis.v8`'s initializer establishes
its package fact, with no condition. Not rabia's: see `wp_initialize'`. -/
class InitHyp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  wp_init : ∀ (get_is_pkg_init : GoString → IProp GF),
    GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.go_redis.redis.v8 }}

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- **Trust-boundary axiom** (the file header): when the `fips140` GODEBUG setting is unset or `off`,
`github_com.go_redis.redis.v8`'s initializer, run from a table holding its imports' facts, returns,
never panicking, and establishes its package fact (`True`). Go reads the setting once, at
`crypto/internal/fips140`'s `init` (which runs before go-redis's own variables), and it cannot
change afterwards. Review: `notes/axiom-review/go-redis-init-fips.md`. -/
axiom wp_initialize' :
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    ∀ (get_is_pkg_init : GoString → IProp GF),
    GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.go_redis.redis.v8 }}

end init

end github_com.go_redis.redis.v8
end Perennial
