/-
`splitHostPort(hostPort)` (`net/url/url.go:1209`, go1.27.3): `splitHostPortF`, the text cut at its last `:` when a
numeric port follows it, the host without its brackets. Proved in `Proof/net/url/splitHostPort.lean`. Lean-first.
-/
module

public import Proof.net.url.ParseDefs
public import Perennial.Spec.internal.bytealg.LastIndexByteString

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net.url

/-- `host` without the brackets around it, if any. -/
def unbracketF (host : GoString) : GoString :=
  if go!"[" <+: host ∧ go!"]" <:+ host then (host.drop 1).take (host.length - 2) else host

/-- `splitHostPort`'s cut: at the last `:` when what follows it is numeric, else the whole text and `""`. -/
def splitPortF (hp : GoString) : GoString × GoString :=
  if internal.bytealg.lastIndexByte hp (W8 58) ≠ -1 ∧
      validOptionalPortF (hp.drop (internal.bytealg.lastIndexByte hp (W8 58)).toNat) = true then
    (hp.take (internal.bytealg.lastIndexByte hp (W8 58)).toNat,
      hp.drop ((internal.bytealg.lastIndexByte hp (W8 58)).toNat + 1))
  else (hp, [])

/-- `splitHostPort`'s host and port: `splitPortF`'s, the host without its brackets. -/
@[irreducible] def splitHostPortF (hp : GoString) : GoString × GoString := (unbracketF (splitPortF hp).1, (splitPortF hp).2)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

/-- See the file header. -/
abbrev splitHostPort.spec : Prop :=
  ∀ (hp : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (Val (@! net.url.splitHostPort)) (Val #hp))
  {{ RET (PairV #(splitHostPortF hp).1 #(splitHostPortF hp).2); True }}

end spec

end net.url
end Perennial
