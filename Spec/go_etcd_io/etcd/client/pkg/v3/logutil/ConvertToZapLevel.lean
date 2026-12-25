/-
`logutil.ConvertToZapLevel(lvl)` (`log_level.go:24`), of a level's name in lower case. (Go also reads the names in upper
or mixed case, and panics on any other text: neither is in the spec.) Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- zap's level names in lower case, with the levels they stand for (zapcore's `Level.unmarshalText`). -/
def logutil.levelNames : List (GoString × w8) :=
  [(go!"debug", W8 (-1)), (go!"info", W8 0), (go!"", W8 0), (go!"warn", W8 1), (go!"warning", W8 1), (go!"error", W8 2),
   (go!"dpanic", W8 3), (go!"panic", W8 4), (go!"fatal", W8 5)]

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev logutil.ConvertToZapLevel.spec : Prop :=
  ∀ (name : GoString) (l : w8), (name, l) ∈ logutil.levelNames →
  {{ (True : IProp GF) }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapLevel)) (Val #name))
  {{ RET #l; True }}

end spec

end EtcdGrove
end Perennial
