/-
**A hypothesis**: go-redis's `redis` initializer meets Perennial's initialization spec (notes/dsv-rabia.md,
"The hypotheses"). `github_com.go_redis.redis.v8` is translated names only in the part (the lab replaced it by its model (`harness/rpcmodel/goredis`); no model here), so its
`initialize'` cannot be proved here, and the rule is no new axiom: the spec is the class `InitHyp`
(a `Prop`), which every theorem whose proof initializes `github_com.go_redis.redis.v8` takes as an instance argument
(`etc/gen-init.py`'s `dsv_inits` adds the section variable, `dsv_hyp_fix`, as for dsv-vr), up to the
kit's closed statement. Replace by the model's proved `wp_initialize'` when it lands.

**Kept a premise** (dsv-fix3, 2026-11-25): unlike the nine other names-only initializers, which
became per-package trust-boundary axioms (#8 2026-11-25T02:20:53Z), this one stays the statement's
premise: its `axiom`-skill review refuted it as an axiom
(`notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md`): go-redis imports `crypto/tls`, whose
`crypto/internal/fips140` `init` panics under `GODEBUG=fips140=bogus`, which no premise here excludes.
The fix (a `GodebugFips140Off` premise, a registry ghost state, or a gate) is the project lead's decision.
-/
module

public import Dsverify.Proof.github_com.go_redis.redis.v8.Base
public import Proof.runtime.PkgInitExt

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic

namespace github_com.go_redis.redis.v8

/-- **Hypothesis** (the file header): `github_com.go_redis.redis.v8`'s initializer establishes its package fact. -/
class InitHyp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  wp_init : ∀ (get_is_pkg_init : GoString → IProp GF),
    GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.go_redis.redis.v8 }}

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- Perennial's form of `github_com.go_redis.redis.v8`'s initialization, from the hypothesis. -/
theorem wp_initialize' [h : InitHyp GF] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.go_redis.redis.v8 }} :=
  h.wp_init get_is_pkg_init Hinit

end init

end github_com.go_redis.redis.v8
end Perennial
