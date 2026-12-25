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
public import Proof.net.url.PkgInit
public import Spec.go_uber_org.zap.Defs
public import Spec.go_uber_org.zap.internal.pool.Defs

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
-- pinC zap (2026-12-16), is translated: a pool no proof reads, so its fact is `True`
namespace go_uber_org.zap.internal.stacktrace

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.internal.stacktrace :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.internal.stacktrace

-- `Logger.check` reads its `Get`; its variables hold a buffer pool and its `Get` method value (zap-z1, 2026-11-23)
namespace go_uber_org.zap.internal.bufferpool

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.internal.bufferpool :=
  define_is_pkg_init iprop(True)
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

/-- **zap's global loggers, a share of them** (p2-su-cfg, 2026-12-24): `_globalL` holds a zap logger and `_globalS` a sugared one, what `zap.L()`
and `zap.S()` return. -/
def EtcdGrove.zap.globalLoggers (q : Qp) : IProp GF :=
  iprop(∃ l s : Loc, typedPointsto (globalAddr go_uber_org.zap._globalL) l (DFrac.own q) ∗
    typedPointsto (globalAddr go_uber_org.zap._globalS) s (DFrac.own q) ∗ EtcdGrove.zapLoggerOk l ∗ EtcdGrove.zap.sugarOk s)

instance EtcdGrove.zap.globalLoggers_fractional : Fractional (EtcdGrove.zap.globalLoggers (GF := GF)) where
  fractional q1 q2 := by
    have hpt : ∀ (a v : Loc), (typedPointsto a v (DFrac.own (q1 + q2)) : IProp GF) ⊣⊢
        typedPointsto a v (DFrac.own q1) ∗ typedPointsto a v (DFrac.own q2) :=
      fun a v => (typedPointsto_dfractional (GF := GF) a v).dfractional (DFrac.own q1) (DFrac.own q2)
    unfold EtcdGrove.zap.globalLoggers
    refine ⟨?_, ?_⟩
    · iintro ⟨%l, %s, HL, HS, #Hl, #Hs⟩
      icases (hpt _ l).1 $$ HL with ⟨HL1, HL2⟩
      icases (hpt _ s).1 $$ HS with ⟨HS1, HS2⟩
      isplitl [HL1 HS1]
      · iexists l, s; iframe HL1 HS1 Hl Hs
      · iexists l, s; iframe HL2 HS2 Hl Hs
    · iintro ⟨⟨%l, %s, HL1, HS1, #Hl, #Hs⟩, ⟨%l', %s', HL2, HS2, -, -⟩⟩
      icombine HL1 HL2 gives %hl
      icombine HS1 HS2 gives %hs
      subst hl hs
      iexists l, s
      iframe Hl Hs
      isplitl [HL1 HL2]
      · iapply (hpt _ l).2; iframe
      · iapply (hpt _ s).2; iframe

/-- **The mutex of zap's global loggers**, for any number of goroutines that replace them (persistent; p2-su-cfg, 2026-12-24): `_globalMu` guards
`_globalL` and `_globalS`. It gives the write lock (`ReplaceGlobals`); the read lock (`zap.L`, `zap.S`, not translated) would also need a pool of
the mutex's reader slots here. -/
def EtcdGrove.zap.globalsInv : IProp GF :=
  _root_.Perennial.sync.isRWMutexGuard (globalAddr go_uber_org.zap._globalMu) EtcdGrove.zap.globalLoggers

instance EtcdGrove.zap.globalsInv_persistent : Persistent (EtcdGrove.zap.globalsInv (GF := GF)) := by
  unfold EtcdGrove.zap.globalsInv; infer_instance

/-- The mutex's guard, from the fresh mutex and the two variables. -/
theorem EtcdGrove.zap.globalsInv_init [_root_.Perennial.sync.Assumptions] :
    typedPointsto (GF := GF) (globalAddr go_uber_org.zap._globalMu) (zero_val _root_.Perennial.sync.RWMutex) (DFrac.own 1) ∗
      EtcdGrove.zap.globalLoggers 1 ⊢ |={⊤}=> EtcdGrove.zap.globalsInv := by
  iintro ⟨Hmu, HP⟩
  imod (_root_.Perennial.sync.init_RWMutex EtcdGrove.zap.globalLoggers (E := ⊤) (globalAddr go_uber_org.zap._globalMu)) $$ [HP] Hmu with Hslots
  · inext; iexact HP
  obtain ⟨m, hm⟩ : ∃ m, Int.toNat _root_.Perennial.sync.rwmutex.actualMaxReaders = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Int.lt_toNat.2 (by simpa using _root_.Perennial.sync.actualMaxReaders_pos))).symm⟩
  rw [hm, List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ Hslots with ⟨H1, -⟩
  imodintro
  unfold EtcdGrove.zap.globalsInv
  icases _root_.Perennial.sync.ownRWMutex_guard _ _ $$ H1 with ⟨-, #Hg⟩
  iexact Hg

namespace go_uber_org.zap

/-- `zap`: `_minTimeInt64` and `_maxTimeInt64` hold fixed times (`zap.Time` compares with them), and `_globalMu` guards the global loggers
(`ReplaceGlobals`; p2-su-cfg, 2026-12-24). -/
abbrev isInit : IProp GF :=
  iprop((∃ tmin tmax : _root_.Perennial.time.Time,
    typedPointsto (globalAddr go_uber_org.zap._minTimeInt64) tmin DFrac.discard ∗
    typedPointsto (globalAddr go_uber_org.zap._maxTimeInt64) tmax DFrac.discard) ∗
    EtcdGrove.zap.globalsInv)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_uber_org.zap

end go_uber_org.zap

end init

end Perennial
