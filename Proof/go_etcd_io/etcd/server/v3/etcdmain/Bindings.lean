/-
Facts of the bindings of `etcdmain`'s flags (`etcdmain.mainBindings`, `Defs.lean`): their names, which the environment
can name too. Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris

namespace etcdmain

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
set_option linter.unusedSectionVars false

theorem mainBindings_names (p : Loc)
    (r : embed.CfgRefs) (l : embed.FlagLocs) (m : MainLocs) (hm : m.ignored.length = ignoredNames.length) :
    (mainBindings p r l m).map Prod.fst = mainNames := by
  unfold mainBindings mainNames
  rw [List.map_append, embed.flagBindings_names, List.map_append, List.map_zipWith]
  congr 2
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp

end

/-- Every flag's name has an environment variable. -/
theorem mainNames_env : ∀ n ∈ mainNames, flags.envNameOk n := by
  unfold flags.envNameOk
  decide +kernel

end etcdmain

end EtcdGrove
end Perennial
