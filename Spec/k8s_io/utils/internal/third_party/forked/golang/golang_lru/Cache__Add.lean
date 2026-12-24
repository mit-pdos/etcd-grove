module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Model

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

abbrev Cache.Add.spec : Prop :=
  ∀ (c : Loc) (max : w64) (s : State) (k : GoString) (v : GoInterface), s.rows.length + 1 < 2^63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.internal.third_party.forked.golang.golang_lru ∗ ownCache c max s 1 }}
    (App (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"Add"))
      (Val #(sync.mapStrKey k))) (Val #v))
  {{ RET #(); ∃ t : State, ⌜t.items = addItems max k v s.items⌝ ∗ ownCache c max t 1 }}

end Perennial.EtcdGrove.innerLru
