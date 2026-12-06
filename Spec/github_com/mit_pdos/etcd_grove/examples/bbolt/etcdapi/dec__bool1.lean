/- Lean-first (no Rocq counterpart).

`d.bool1()`: reads a byte, `true` iff it is not 0 (`dec.byte1`).
Exact; so it reads `encBool b` back as `b`.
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
abbrev dec.bool1.spec : Prop :=
  ∀ (d : Loc) (dq : DFrac) (bs : List w8) (ok : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ decOwn d dq bs ok }}
    (App (Val (d @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec.ty @!! go!"bool1")) (Val #()))
  {{ (x : Bool), RET #x; ∃ rest' ok', decOwn d dq rest' ok' ∗
      ⌜match bs with
        | b :: t => x = decide (b ≠ W8 0) ∧ rest' = t ∧ ok' = ok
        | [] => x = false ∧ rest' = [] ∧ ok' = false⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
