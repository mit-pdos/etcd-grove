/-
`math.Ceil(x)`: `x` rounded toward `+∞`, exactly (Perennial's spec, restated). Perennial translates the
real Go (`archCeil` on amd64, assembly with a trusted model) and proves it (`math.wp_Ceil`);
`Proof/math/Ceil.lean` is that proof. Lean-first (no
Rocq counterpart); the server-construction unit, stage N0 (2026-10-16, D13: `notes/decisions.md`),
for `NewServer`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Perennial.Golang.Theory.FloatInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `math.Ceil(x)`: `x` rounded toward `+∞` (`FloatValue.ceil`: `⌈x⌉` with the sign kept, `±∞` and
NaN unchanged), exactly Perennial's `math.Ceil.spec`. For a finite `x` of value `q`, the result's value
is `⌈q⌉` (`ieee754.signed_ceil`). -/
abbrev math.Ceil.spec : Prop :=
  ∀ (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
    (App (Val (@! math.Ceil)) (Val #x))
  {{ (y : w64), RET #y;
    ⌜ieee754.binary64.decode y = (ieee754.binary64.decode x).ceil⌝ }}

end spec

end EtcdGrove
end Perennial
