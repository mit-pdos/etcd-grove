/-
**The logging part of an `embed.Config`**, before and after `setupLogging` (p2-su-start, 2026-12-24; moved out of `Defs.lean`, Lean-first).
etcd calls `setupLogging` twice on the same configuration: `parse` validates it, and `StartEtcd` validates it again
(`server/embed/etcd.go:111`), when the logger's builder is already set and its mutex already in use. `embed.defaultLogging` is what either call
needs, and `embed.isLogged` what either leaves; with the logger and the mutex, the second gives the first (`embed.defaultLogging_of_isLogged`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.LoggerMu
public import Spec.go_etcd_io.etcd.server.v3.embed.NewZapLoggerBuilder
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **A deployment's logging**: zap, at level `error`, in JSON, with no rotation. -/
def embed.logText [GooseExts] (c : go_etcd_io.etcd.server.v3.embed.Config) : Prop :=
  c.Logger' = go!"zap" ∧ c.LogLevel' = go!"error" ∧ c.LogFormat' = go!"json" ∧ c.EnableLogRotation' = false

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What `setupLogging` needs of a deployment's configuration** (what its proof covers): the logging of `embed.logText`, to the default output (the
standard error); the logger's mutex, unused or in use; and no logger builder, or one that sets a good logger. -/
def embed.defaultLogging (c : go_etcd_io.etcd.server.v3.embed.Config) : IProp GF :=
  iprop(⌜embed.logText c⌝ ∗ (∃ dq : DFrac, c.LogOutputs' ↦*{dq} [go!"default"]) ∗ (c.loggerMu' ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) ∨ embed.ownLoggerMu c.loggerMu') ∗
    (⌜c.ZapLoggerBuilder' = func.nil⌝ ∨ ∃ lg : Loc, embed.setsLogger c.ZapLoggerBuilder' lg ∗ zapLoggerOk lg))

/-- **`c`'s logging is set up** (persistent): the builder sets the logger that `c` has. (That the logger is good and the mutex its owner's are
separate facts: `zapLoggerOk c.logger'`, `embed.ownLoggerMu c.loggerMu'`.) -/
def embed.isLogged (c : go_etcd_io.etcd.server.v3.embed.Config) : IProp GF :=
  iprop(⌜embed.logText c⌝ ∗ c.LogOutputs' ↦*□ [go!"default"] ∗ embed.setsLogger c.ZapLoggerBuilder' c.logger')

instance embed.isLogged_persistent (c : go_etcd_io.etcd.server.v3.embed.Config) : Persistent (embed.isLogged (GF := GF) (hG := hG) c) := by
  unfold embed.isLogged; infer_instance

/-- **A configuration already set up can be set up again**, by the holder of its mutex. -/
theorem embed.defaultLogging_of_isLogged (c : go_etcd_io.etcd.server.v3.embed.Config) :
    embed.isLogged c ∗ zapLoggerOk c.logger' ∗ embed.ownLoggerMu c.loggerMu' ⊢ embed.defaultLogging (GF := GF) (hG := hG) c := by
  unfold embed.isLogged embed.defaultLogging
  iintro ⟨⟨%ht, #Hout, #Hb⟩, #Hlg, Hmu⟩
  isplitr
  · ipureintro; exact ht
  isplitr
  · iexists DFrac.discard; iexact Hout
  isplitl [Hmu]
  · iright; iexact Hmu
  iright
  iexists c.logger'
  iframe #

/-- `UpdateDefaultClusterFromName` keeps it. -/
theorem embed.isLogged_defaultedCluster (c : go_etcd_io.etcd.server.v3.embed.Config) (dflt : GoString)
    (us : List _root_.Perennial.net.url.URL) :
    embed.isLogged (GF := GF) (hG := hG) (embed.defaultedCluster c dflt us) = embed.isLogged c := rfl

/-- **A configuration not yet set up**: no builder, and a mutex that nothing used. -/
theorem embed.defaultLogging_fresh (c : go_etcd_io.etcd.server.v3.embed.Config) (ht : embed.logText c) (hb : c.ZapLoggerBuilder' = func.nil) :
    c.LogOutputs' ↦* [go!"default"] ∗ c.loggerMu' ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) ⊢
      embed.defaultLogging (GF := GF) (hG := hG) c := by
  unfold embed.defaultLogging
  iintro ⟨Hout, Hmu⟩
  isplitr
  · ipureintro; exact ht
  isplitl [Hout]
  · iexists DFrac.own 1; iexact Hout
  isplitl [Hmu]
  · ileft; iexact Hmu
  ileft
  ipureintro; exact hb

end defs

end EtcdGrove
end Perennial
