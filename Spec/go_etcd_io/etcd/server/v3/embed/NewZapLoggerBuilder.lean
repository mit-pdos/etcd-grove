/-
`embed.NewZapLoggerBuilder(lg)` (`server/embed/config_logging.go:216`): a function that makes `lg` a configuration's
logger, under `loggerMu`. (real start-up, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`b` is a logger builder that sets `lg`** (persistent): `b(cfg)` returns no error and changes only `cfg`'s logger,
which is `lg`. The caller supplies `loggerMu`'s guard, whatever the mutex protects. -/
def embed.setsLogger (b : GoFunc) (lg : Loc) : IProp GF :=
  iprop(∀ (p : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (R : Qp → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ _root_.Perennial.sync.isRWMutexGuard c.loggerMu' R ∗ p ↦ c }}
      (App (Val #b) (Val #p))
    {{ RET #interface.nil; p ↦ ({ c with logger' := lg } : go_etcd_io.etcd.server.v3.embed.Config) }})

instance embed.setsLogger_persistent (b : GoFunc) (lg : Loc) : Persistent (embed.setsLogger (GF := GF) (hG := hG) b lg) := by
  unfold embed.setsLogger; infer_instance

variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- See the file header. -/
abbrev embed.NewZapLoggerBuilder.spec : Prop :=
  ∀ (lg : Loc),
  {{ (True : IProp GF) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.NewZapLoggerBuilder)) (Val #lg))
  {{ (b : GoFunc), RET #b; embed.setsLogger b lg }}

end spec

end EtcdGrove
end Perennial
