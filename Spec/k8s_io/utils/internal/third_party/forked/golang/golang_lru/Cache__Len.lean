module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

abbrev Cache.Len.spec : Prop :=
  ∀ (c : Loc) (max : w64) (s : State) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.internal.third_party.forked.golang.golang_lru ∗ ownCache c max s q }}
    (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"Len")) (Val #()))
  {{ RET #(W64 s.rows.length); ownCache c max s q }}

end Perennial.EtcdGrove.innerLru
