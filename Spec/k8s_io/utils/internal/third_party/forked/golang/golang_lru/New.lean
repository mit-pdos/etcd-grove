module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

abbrev New.spec : Prop :=
  ∀ max : w64,
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.internal.third_party.forked.golang.golang_lru }}
    (App (Val (@! k8s_io.utils.internal.third_party.forked.golang.golang_lru.New)) (Val #max))
  {{ (c : Loc), RET #c; ∃ s : State, ⌜s.rows = []⌝ ∗ ownCache c max s 1 }}

end Perennial.EtcdGrove.innerLru
