/-
`logutil.ConvertToZapFormat(format)` (`log_format.go:31`): zap's encoding of a log format, or an error. Lean-first (real
start-up, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.PkgInit
public import Spec.fmt.ErrorfErrs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The encoding of the log format `format`, if it is one. -/
def logutil.zapFormat (format : GoString) : Option GoString :=
  if format = go!"console" then some go!"console"
  else if format = go!"json" ∨ format = go!"" then some go!"json"
  else none

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev logutil.ConvertToZapFormat.spec : Prop :=
  ∀ (format : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat)) (Val #format))
  {{ (r : GoString) (err : GoInterface), RET (PairV #r #err);
      match logutil.zapFormat format with
      | some f => ⌜r = f ∧ err = interface.nil⌝
      | none => ∃ e : GoInterfaceOk, ⌜r = go!"" ∧ err = interface.ok e⌝ ∗ errOk e }}

end spec

end EtcdGrove
end Perennial
