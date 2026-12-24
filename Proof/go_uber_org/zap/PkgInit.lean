/-
The package-initialization instances of zap and `zapcore`, and zap's internal packages. One home, shared by the server's
`Base.lean` files and the WAL (until 2026-11-15 declared in the cache's `Base.lean` and the WAL's `DepsPkgInit.lean`; notes/wal-lean-integration.md).
-/
module

public import GeneratedProof.go_uber_org.zap
public import GeneratedProof.go_uber_org.zap.internal.pool
public import GeneratedProof.go_uber_org.zap.internal.color
public import GeneratedProof.go_uber_org.zap.internal
public import GeneratedProof.go_uber_org.zap.internal.stacktrace
public import GeneratedProof.go_uber_org.zap.internal.bufferpool
public import GeneratedProof.go_uber_org.zap.buffer
public import GeneratedProof.go_uber_org.zap.internal.exit
public import GeneratedProof.go_uber_org.multierr
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.io
public import Perennial.Proof.runtime.Base
public import Perennial.Proof.fmt
public import Perennial.Proof.time
public import Perennial.Proof.sync
public import Perennial.Proof.strings
public import Perennial.Proof.errors
public import Perennial.Proof.sort
public import Perennial.Proof.context
public import Perennial.Proof.bytes
public import Perennial.Proof.math
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.sync.atomic.Base
public import Proof.os.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.net.url.PkgInit
public import Spec.go_uber_org.zap.Defs
public import Spec.go_uber_org.zap.Registries
public import Spec.go_uber_org.zap.internal.pool.Defs
public import Spec.go_uber_org.zap.buffer.Defs
public import Spec.go_uber_org.zap.internal.stacktrace.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- zap's internal `pool` and `color` (prove-misc, 2026-11-20: zapcore's package variables call them)
namespace go_uber_org.zap.internal.pool

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.pool :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal.pool :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal.pool

namespace go_uber_org.zap.internal.color

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.color :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal.color :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal.color

-- `bufferpool` calls its `NewPool` (zap-z1, 2026-11-23); before `stacktrace`, which imports it (pinC zap, 2026-12-16)
namespace go_uber_org.zap.buffer

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.buffer :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.buffer :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.buffer

-- `Logger.check` names its stack capture (zap-z1, 2026-11-23); its package variable `_stackPool`, skipped until
-- pinC zap (2026-12-16), is translated
namespace go_uber_org.zap.internal.stacktrace

/-- `_stackPool` holds a fixed pool of stacks (p2-su-zap, 2026-12-24; until then `True`). -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace :=
  define_is_pkg_init iprop(∃ p : Loc, typedPointsto (globalAddr go_uber_org.zap.internal.stacktrace._stackPool) p DFrac.discard ∗
    EtcdGrove.zap.internal.pool.isPool (go.GoType.PointerType go_uber_org.zap.internal.stacktrace.Stack.ty) p
      EtcdGrove.zap.stacktrace.pooledStack)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal.stacktrace

-- `Logger.check` reads its `Get`; its variables hold a buffer pool and its `Get` method value (zap-z1, 2026-11-23)
namespace go_uber_org.zap.internal.bufferpool

/-- `Get` holds a fixed function that gives a buffer (p2-su-zap, 2026-12-24; until then `True`). -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.bufferpool :=
  define_is_pkg_init iprop(∃ f : GoFunc, typedPointsto (globalAddr go_uber_org.zap.internal.bufferpool.Get) f DFrac.discard ∗
    EtcdGrove.zap.internal.pool.fnSpec f EtcdGrove.zap.ownBuffer)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal.bufferpool :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal.bufferpool

-- zap's `internal/exit` (zap-z2, 2026-11-23: `zapcore.WriteThenFatal`'s hook calls its `With`)
namespace go_uber_org.zap.internal.exit

/-- `internal/exit`: `_exit` holds `os.Exit` for good (`var _exit = os.Exit`; only the test helpers
`Stub`/`WithStub`/`Unstub`, not translated, write it). -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.exit :=
  define_is_pkg_init iprop(typedPointsto (globalAddr go_uber_org.zap.internal.exit._exit)
    (functions _root_.Perennial.os.Exit []) DFrac.discard)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal.exit :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal.exit

-- `multierr` (zap-z2, 2026-11-23: zapcore's `CheckedEntry.Write` names its `Append`)
namespace go_uber_org.multierr

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.multierr :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.multierr :=
  build_get_is_pkg_init_wf

end go_uber_org.multierr

namespace go_uber_org.zap.zapcore

/-- `zapcore`: `DefaultClock` holds a fixed `systemClock` (prove-initleft, 2026-11-21: zap's
`NewNop`, which zap's initializer runs for `_globalL`, loads it; until then `True`), and `_cePool` a
fixed pool of owned entries (`EtcdGrove.zapcore.pooledEntry`; zap-z2, 2026-11-23: `CheckedEntry.Write`
returns its entry there, `After` takes a fresh one from it). -/
abbrev isInit : IProp GF :=
  iprop((∃ c : go_uber_org.zap.zapcore.systemClock,
    typedPointsto (globalAddr go_uber_org.zap.zapcore.DefaultClock) c DFrac.discard) ∗
    (∃ pce : Loc, typedPointsto (globalAddr go_uber_org.zap.zapcore._cePool) pce DFrac.discard ∗
      EtcdGrove.zap.internal.pool.isPool (V := Loc)
        (go.GoType.PointerType go_uber_org.zap.zapcore.CheckedEntry.ty) pce EtcdGrove.zapcore.pooledEntry))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.zapcore :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.zapcore :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore

end go_uber_org.zap.zapcore

-- zap's `internal` (types only: `LeveledEnabler`, which zap's `var _` asserts; prove-initleft, 2026-11-21)
namespace go_uber_org.zap.internal

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal

namespace go_uber_org.zap

/-- zap's fact: `_minTimeInt64` and `_maxTimeInt64` hold fixed times (`zap.Time` compares with them), and (p2-su-zap,
2026-12-24) the sink registry maps `"stderr"` to `os.Stderr` and the encoder registry has `"json"`. The encoder
registry's lock has a reader slot for every thread only if the program has at most `2^30`. -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap :=
  define_is_pkg_init iprop((∃ tmin tmax : _root_.Perennial.time.Time,
    typedPointsto (globalAddr go_uber_org.zap._minTimeInt64) tmin DFrac.discard ∗
    typedPointsto (globalAddr go_uber_org.zap._maxTimeInt64) tmax DFrac.discard) ∗
    EtcdGrove.zap.sinksOk ∗ (⌜threadBound GF ≤ 2 ^ 30⌝ → EtcdGrove.zap.encodersOk))
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap :=
  build_get_is_pkg_init_wf

/-- zap's fact, as stated. -/
theorem isInit_access : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ⊢
    (∃ tmin tmax : _root_.Perennial.time.Time,
      typedPointsto (globalAddr go_uber_org.zap._minTimeInt64) tmin DFrac.discard ∗
      typedPointsto (globalAddr go_uber_org.zap._maxTimeInt64) tmax DFrac.discard) ∗
      EtcdGrove.zap.sinksOk ∗ (⌜threadBound GF ≤ 2 ^ 30⌝ → EtcdGrove.zap.encodersOk) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_uber_org.zap

/-- The sink registry, from zap's initialization. -/
theorem _root_.Perennial.EtcdGrove.zap.sinksOk_access :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ⊢ EtcdGrove.zap.sinksOk := by
  iintro H
  ihave ⟨-, H, -⟩ := isInit_access $$ H
  iexact H

/-- The encoder registry, from zap's initialization, in a program whose lock readers fit. -/
theorem _root_.Perennial.EtcdGrove.zap.encodersOk_access (hb : threadBound GF ≤ 2 ^ 30) :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ⊢ EtcdGrove.zap.encodersOk := by
  iintro H
  ihave ⟨-, -, H⟩ := isInit_access $$ H
  iapply H
  ipureintro; exact hb

end go_uber_org.zap

end init

end Perennial
