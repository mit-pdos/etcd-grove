/-
The mutex of an embedded etcd's logger (`embed.Config.loggerMu`) after `setupLogging`: what the callers of `GetLogger` need.
It is the only lock of `cfg.logger`, which nothing writes after `setupLogging`, so it guards nothing, and the configuration can be read, copied
(`StartEtcd`'s `e.cfg = *cfg`, which shares the mutex) and written by its owner meanwhile. (real start-up, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Perennial.Proof.sync.RWMutexGuard
public import Perennial.Proof.sync.RWMutexThreads
public import Perennial.Proof.ThreadPool

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section mu
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- What a call of `GetLogger` borrows: a reader slot of a mutex that guards nothing. -/
def embed.loggerSlot (mu : Loc) : IProp GF := _root_.Perennial.sync.ownRWMutex mu (fun _ => iprop(emp))

/-- **The logger's mutex, for all its readers**: a reader slot for the owner's own calls of `GetLogger`, one after another
(`ownLoggerMu_slot`), and the other slots, for calls by any number of goroutines: a pool of them, made once, that a thread token
borrows from (`ownLoggerMu_pool`), or a token of one level (`ownLoggerMu_poolL`). -/
def embed.ownLoggerMu (mu : Loc) : IProp GF :=
  iprop(embed.loggerSlot mu ∗ ∀ N : Namespace, ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ -∗
    ((|={⊤}=> ∃ γ : GName, threadPool.isThreadPool N γ (embed.loggerSlot mu)) ∧
      ∀ l : Nat, |={⊤}=> ∃ γ : GName, threadPool.isThreadPoolL N l γ (embed.loggerSlot mu)))

variable [package_sem : _root_.Perennial.sync.Assumptions]

/-- An unused mutex is one. -/
theorem embed.ownLoggerMu_init (mu : Loc) :
    mu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) ⊢ |={⊤}=> embed.ownLoggerMu (GF := GF) (hG := hG) mu := by
  iintro Hmu
  haveI : Fractional (fun _ : Qp => (iprop(emp) : IProp GF)) := ⟨fun _ _ => sep_emp.symm⟩
  imod (_root_.Perennial.sync.init_RWMutex (fun _ : Qp => (iprop(emp) : IProp GF)) (E := ⊤) mu) $$ [] Hmu with Hslots
  · inext; iempintro
  obtain ⟨m, hm⟩ : ∃ m, Int.toNat _root_.Perennial.sync.rwmutex.actualMaxReaders = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Int.lt_toNat.2 (by simpa using _root_.Perennial.sync.actualMaxReaders_pos))).symm⟩
  rw [hm, List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ Hslots with ⟨H1, Hslots⟩
  imodintro
  unfold embed.ownLoggerMu
  isplitl [H1]
  · unfold embed.loggerSlot; iexact H1
  iintro %N %Hb
  have hb : threadBound GF ≤ m + 1 := by
    rw [_root_.Perennial.sync.rwmutex.actualMaxReaders_unseal] at hm; omega
  isplit
  · iapply threadPool.init N (embed.loggerSlot mu) ⊤ m hb
    unfold embed.loggerSlot
    iexact Hslots
  · iintro %l
    iapply threadPool.initL N l (embed.loggerSlot mu) ⊤ m hb
    unfold embed.loggerSlot
    iexact Hslots

/-- The owner's slot, taken for a call and given back. -/
theorem embed.ownLoggerMu_slot (mu : Loc) :
    embed.ownLoggerMu (GF := GF) (hG := hG) mu ⊢ embed.loggerSlot mu ∗ (embed.loggerSlot mu -∗ embed.ownLoggerMu mu) := by
  unfold embed.ownLoggerMu
  iintro ⟨H1, H2⟩
  iframe H1
  iintro H1
  iframe H1 H2

/-- The persistent guard, with which `NewZapLoggerBuilder`'s function locks the mutex. -/
theorem embed.ownLoggerMu_guard (mu : Loc) :
    embed.ownLoggerMu (GF := GF) (hG := hG) mu ⊢
      embed.ownLoggerMu mu ∗ _root_.Perennial.sync.isRWMutexGuard mu (fun _ => iprop(emp)) := by
  unfold embed.ownLoggerMu embed.loggerSlot
  iintro ⟨H1, H2⟩
  icases _root_.Perennial.sync.ownRWMutex_guard mu _ $$ H1 with ⟨H1, #Hg⟩
  iframe H1 H2
  iexact Hg

/-- A pool of slots for concurrent callers, beside the owner's slot. -/
theorem embed.ownLoggerMu_pool (mu : Loc) (N : Namespace) (Hb : threadBound GF ≤ 2 ^ 30 - 1) :
    embed.ownLoggerMu (GF := GF) (hG := hG) mu ⊢
      |={⊤}=> embed.loggerSlot mu ∗ ∃ γ : GName, threadPool.isThreadPool N γ (embed.loggerSlot mu) := by
  unfold embed.ownLoggerMu
  iintro ⟨H1, H2⟩
  icases H2 $$ %N %Hb with ⟨H2, -⟩
  imod H2 with Hp
  imodintro
  iframe H1 Hp

/-- The same pool for tokens of level `l`: for goroutines that have given the other levels away. -/
theorem embed.ownLoggerMu_poolL (mu : Loc) (N : Namespace) (l : Nat) (Hb : threadBound GF ≤ 2 ^ 30 - 1) :
    embed.ownLoggerMu (GF := GF) (hG := hG) mu ⊢
      |={⊤}=> embed.loggerSlot mu ∗ ∃ γ : GName, threadPool.isThreadPoolL N l γ (embed.loggerSlot mu) := by
  unfold embed.ownLoggerMu
  iintro ⟨H1, H2⟩
  icases H2 $$ %N %Hb with ⟨-, H2⟩
  imod H2 $$ %l with Hp
  imodintro
  iframe H1 Hp

end mu

end EtcdGrove
end Perennial
