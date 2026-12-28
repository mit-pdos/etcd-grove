module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Model

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

abbrev Cache.Remove.spec : Prop :=
  ∀ (c : Loc) (max : w64) (s : State) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.internal.third_party.forked.golang.golang_lru ∗ ownCache c max s 1 }}
    (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"Remove")) (Val #(sync.mapStrKey k)))
  {{ RET #(); ∃ t : State, ⌜t.items = removeItems k s.items⌝ ∗ ownCache c max t 1 }}

end Perennial.EtcdGrove.innerLru
