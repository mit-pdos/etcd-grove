/- Lean-first (no Rocq counterpart).

`d.byte1()`: reads a byte; with none left, returns 0 and clears `ok`, reading nothing.
Exact.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev dec.byte1.spec : Prop :=
  ∀ (d : Loc) (dq : DFrac) (bs : List w8) (ok : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ decOwn d dq bs ok }}
    (App (Val (d @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec.ty @!! go!"byte1")) (Val #()))
  {{ (x : w8), RET #x; ∃ rest' ok', decOwn d dq rest' ok' ∗
      ⌜match bs with
        | b :: t => x = b ∧ rest' = t ∧ ok' = ok
        | [] => x = W8 0 ∧ rest' = [] ∧ ok' = false⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
